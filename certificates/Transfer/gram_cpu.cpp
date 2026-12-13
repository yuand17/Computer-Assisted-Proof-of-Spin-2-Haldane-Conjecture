// CPU alternative to gram.cu. BLAS/LAPACK only choose a candidate factor.
// Compile with -O3 -std=c++20 -march=native -fopenmp -shared -fPIC.
// The BLAS and LAPACK use the LP64 Fortran ABI.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cmath>
#include <cstdio>
#include <vector>
#include <omp.h>
#include <cstdlib>
using i64=long long;
using u64=unsigned long long;
using I=__int128_t;
static constexpr int D=1<<26;
static constexpr i64 D2=i64(D)*D;
extern "C" {
void dsyrk_(const char*,const char*,const int*,const int*,const double*,const double*,
            const int*,const double*,double*,const int*);
void dpotrf_(const char*,const int*,double*,const int*,int*);
}

static void guard(int n,const int*A,bool lower){
    for(int i=0;i<n;i++){
        I sum=0;
        for(int j=0;j<n;j++){
            i64 v=A[i*n+j];
            if(lower && j>i)assert(v==0);
            sum+=v*v;
        }
        assert(sum<=4*D2);
    }
}
static void lower_factor(int n,const int*q,int sign,i64 target,int*h){
    size_t n2=size_t(n)*n;
    std::vector<double> a(n2);
    // A upper in column-major equals a[r*n+c], c<=r.
    if(sign){
        for(int r=0;r<n;r++)for(int c=0;c<=r;c++){
            assert(q[r*n+c]==q[c*n+r]);
            a[r*n+c]=double(sign)*q[r*n+c]/D;
        }
    }else{
        std::vector<double> x(n2);
        for(size_t p=0;p<n2;p++)x[p]=double(q[p])/D;
        double alpha=-1,beta=0;
        dsyrk_("U","T",&n,&n,&alpha,x.data(),&n,&beta,a.data(),&n);
    }
    for(int r=0;r<n;r++)a[r*n+r]+=double(target)/D2;
    int info=-1;
    dpotrf_("U",&n,a.data(),&n,&info);
    assert(info==0);
    for(int r=0;r<n;r++)for(int c=0;c<=r;c++){
        double val=a[r*n+c]*D;
        assert(std::isfinite(val) && std::abs(val)<=2*D);
        h[r*n+c]=int(std::round(val));
    }
}
constexpr int tile=48;
static inline void panel(int n,const int *src,int r0,int c0,int nrow,int ncol,int depth,
                         i64 (&sum)[tile][tile]){
    for(int p=0;p<depth;p+=960){
        const int width=std::min(960,depth-p);
        for(int i=0;i<nrow;i++){
            const int*a=src+(r0+i)*n+p;
            for(int j=0;j<ncol;j++){
                const int*b=src+(c0+j)*n+p;
                i64 z=0;
                #pragma omp simd reduction(+:z)
                for(int k=0;k<width;k++)z+=i64(a[k])*b[k];
                sum[i][j]+=z;
            }
        }
    }
}
extern "C" void gram(int n,const int*src,int sign,i64 target,u64*rows,int*return_factor,u64*space){
    assert(n>=1 && n<=17000 && std::abs(sign)<=1 && target>0 && target<2*D2);
    guard(n,src,false);
    std::vector<int> h(size_t(n)*n);
    lower_factor(n,src,sign,target,h.data());
    guard(n,h.data(),true);
    if(return_factor)std::copy(h.begin(),h.end(),return_factor);
    // guard proves |every partial sum| <= 4*D^2 per input. Verification
    // traverses lower-triangular tiles. Diagonals are counted only once.
    std::fill(rows,rows+n,0);
    space[0]=space[1]=0;
    const int blocks=(n+tile-1)/tile;
    #pragma omp parallel
    {
        std::vector<u64> local(n);
        #pragma omp for schedule(dynamic,2) collapse(2)
        for(int a=0;a<blocks;a++)for(int b=0;b<blocks;b++){
            if(b>a)continue;
            int r=a*tile,c=b*tile,nr=std::min(tile,n-r),nc=std::min(tile,n-c);
            alignas(64) i64 s[tile][tile]={};
            panel(n,h.data(),r,c,nr,nc,c+nc,s);
            if(!sign)panel(n,src,r,c,nr,nc,n,s);
            for(int i=0;i<nr;i++)for(int j=0;j<nc;j++){
                if(c+j>r+i)continue;
                i64 z=s[i][j]-(r+i==c+j?target:0)-i64(sign)*D*src[(r+i)*n+c+j];
                u64 scaled=(u64(std::abs(z))+16383)>>14;
                assert(scaled<(1ULL<<24));
                local[r+i]+=scaled*scaled;
                if(c+j!=r+i)local[c+j]+=scaled*scaled;
            }
        }
        #pragma omp critical
        for(int i=0;i<n;i++)rows[i]+=local[i];
    }
}

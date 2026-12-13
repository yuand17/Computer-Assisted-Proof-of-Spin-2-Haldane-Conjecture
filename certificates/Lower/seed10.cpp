// Direct nonnegative 10-site row test on all M=0 configurations.
// Build with g++ -O3 -fopenmp -std=c++17 seed10.cpp -o seed10
#include <array>
#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <cstdint>
#include <omp.h>
using Int = unsigned __int128;
using Word = std::array<int,10>;
void require(bool b){if(!b) std::abort();}
Word decode(int z){
    Word w{};
    for(auto& e : w){e=z%5; z/=5;}
    return w;
}
struct Row {
    int diagonal=0, used=0;
    std::array<int,20> col{};
    std::array<uint8_t,20> val{};
};
int main(){
    Word stride{1};
    for(int j=1;j<10;j++) stride[j]=5*stride[j-1];
    int W=5*stride[9];
    std::vector<int> idx(W,-1), code;
    for(int w=0;w<W;w++){
        int total=0;
        for(auto x:decode(w)) total+=x;
        if(total==20){
            idx[w]=code.size();
            code.push_back(w);
        }
    }
    const int n=code.size();
    std::vector<Row> rows(n);
    int nz=0, rowmax=0;
    for(int w:code){
        auto d=decode(w);
        auto& r=rows[idx[w]];
        r.diagonal=80;
        for(int j=0;j<10;j++){
            int k=(j+1)%10;
            r.diagonal-=2*(d[j]-2)*(d[k]-2);
            for(int a=0;a<2;a++){
                const int x=a?k:j, y=a?j:k;
                if(d[x]==4 || d[y]==0) continue;
                int t=w+stride[x]-stride[y];
                require(0<=t && t<W && idx[t]>=0);
                // Reciprocal binomial gauge, (C')_{row,col}=(4-a)b.
                int c=(4-d[x])*d[y];
                int inv=(d[x]+1)*(5-d[y]);
                require(c>0 && c<=16 && c*inv==(4-d[x])*(d[x]+1)*d[y]*(5-d[y]));
                r.col[r.used]=idx[t]; r.val[r.used++]=c;
            }
        }
        require(r.diagonal>=0 && r.diagonal<=160 && r.used<=20);
        int total=r.diagonal;
        for(int i=0;i<r.used;i++) total+=r.val[i];
        require(total<=320);
        nz+=1+r.used;
        rowmax=std::max(rowmax,total);
    }
    std::printf("M=0 full dimension=%d nonzeros=%d maximum_unweighted_row=%d threads=%d\n",
                n,nz,rowmax,omp_get_max_threads());
    std::fflush(stdout);
    // Only positivity of u and the last comparison enter the proof.
    std::vector<Int> u(n,Int{1}<<70), v(n);
    for(int it=1;it<=2000;it++){
        uint64_t worst=0;
        #pragma omp parallel for reduction(max:worst) schedule(static)
        for(int q=0;q<n;q++){
            const auto& r=rows[q];
            Int a=u[q]*r.diagonal;
            for(int j=0;j<r.used;j++) a+=u[r.col[j]]*r.val[j];
            // All u entries verified in [1,2^90) before the step, so
            // a < 320*2^90 and a*10^8 + u[q]-1 < 2^126.
            require(a>0 && a<(Int{320}<<90));
            v[q]=a/176;
            require(v[q]>0 && v[q]<(Int{1}<<90));
            if(it%10==0){
                auto r8=(a*100000000+u[q]-1)/u[q];
                require(r8<(Int{1}<<64));
                worst=std::max(worst,uint64_t(r8));
            }
        }
        if(it%100==0 || (it%10==0 && worst<=17589689197ULL)){
            std::printf("iteration=%d ceil(1e8*max_i((C'u)_i/u_i))=%llu\n",it,(unsigned long long)worst);
            std::fflush(stdout);
        }
        if(it%10==0 && worst<=17589689197ULL){
            std::puts("PASS rho(80I-2h_10) <= 175.89689197 < 175.9, E_0(10)/J > -47.950");
            return 0;
        }
        u.swap(v);
    }
    return 1;
}

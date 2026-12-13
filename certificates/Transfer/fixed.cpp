// Exact floors at 2^-110. Compile with g++ -std=c++20 -O3
// -fsanitize=signed-integer-overflow -fno-sanitize-recover=all -fPIC -shared.
// Every product is split into two words. Negative right shifts are floors.
#include <cassert>
#include <cstdint>
#include <vector>
#include <algorithm>
#include <array>
#include <bit>
#include <cstring>

using i64=std::int64_t;
using u64=std::uint64_t;
using I=__int128_t;
using U=__uint128_t;
constexpr int F=110;
constexpr I one=I(1)<<F;
static_assert(std::endian::native==std::endian::little && (-1>>1)==-1);
static inline U ab(I x) {return x<0 ? U(0)-U(x):U(x);}
static inline I prod(I x,I y){
    const auto x1=i64(x>>64),y1=i64(y>>64);
    const auto x0=u64(x),y0=u64(y);
    const auto h=u64((U(x0)*y0)>>64);
    const I m=I(x1)*y0+I(y1)*x0+I(h);
    return (I(x1)*y1)*(I(1)<<(128-F)) + (m>>(F-64));
}
extern "C" void testprod(int n,const I*x,const I*y,I*z){
    for(int i=0;i<n;i++) z[i]=prod(x[i],y[i]);
}
extern "C" void norm2(int n,const I*x,U*result) {
    assert(n>0 && n<(1<<27));
    U maxval=0;
    for(int i=0;i<n;i++) maxval=std::max(maxval,ab(x[i]));
    int shift=0;
    while ((maxval>>shift) >= (U(1)<<48)) shift++;
    U tot=0;
    for(int i=0;i<n;i++) {
        U f=(ab(x[i])+((U(1)<<shift)-1))>>shift;
        tot+=f*f;
    }
    result[0]=tot;result[1]=shift;result[2]=maxval;
}

extern "C" void axpy(int n, I*dst,const I*src,const I*factor){
    I c=factor[0];
    for(int i=0;i<n;i++)dst[i]+=prod(src[i],c);
}
extern "C" void colscale(int n,int width,const I*x,const I*c,I*out){
    for(int i=0;i<n;i++)out[i]=prod(x[i],c[i%width]);
}
extern "C" void pairings(int n,int a,int b,const I*x,const I*y,I*out,int diag){
    assert(!diag || a==b);
    for(int i=0;i<n;i++){
        for(int k=0;k<a;k++){
            if(diag)out[k]+=prod(x[a*i+k],y[b*i+k]);
            else for(int j=0;j<b;j++)out[k*b+j]+=prod(x[a*i+k],y[b*i+j]);
        }
    }
}
extern "C" void compact(int n,int w,I*out,const I*x,const int*i0,const int*i1,const int*sign,const I*factor,int expand){
    I c=*factor;
    for(int a=0;a<n;a++)for(int h=0;h<w;h++){
        int b=i0[a]*w+h, d=i1[a]*w+h;
        if(expand){
            I v=x[a*w+h];
            out[b]=sign[a]?prod(v,c):v;
            if(sign[a])out[d]=sign[a]*out[b];
        }else{
            out[a*w+h]=sign[a]?prod(x[b]+sign[a]*x[d],c):x[b];
        }
    }
}
extern "C" void mix(int n,int w,int q,const I*x,const I*a,I*out){
    for(int i=0;i<n;i++)for(int k=0;k<w;k++)for(int h=0;h<q;h++)
        out[i*q+h]+=prod(x[i*w+k],a[k*q+h]);
}

// Operate on ordered pairs of multiplicity indices, retaining all orientations.
// For (i,j) <- (l,h), compute W_il X_lh once for each (i,l,h).
// Sum with c_ijlh on l before multiplying by W_jh^T.
constexpr int M=11;
struct Leg {int n,m;std::vector<I> v;};
struct Table {
    int d[M]={};
    Leg w[M][M],wt[M][M];
};
extern "C" Table* new_tensor(int size,const int*d,const int*ij,int k,const I*ws){
    assert(size<=M);
    auto t=new Table;
    std::copy(d,d+size,t->d);
    for(int m=0;m<k;m++){
        int i=ij[2*m],j=ij[2*m+1],a=d[i],b=d[j];
        t->w[i][j]={a,b,std::vector<I>(ws,ws+a*b)};
        std::vector<I> x(a*b);
        for(int h=0;h<a;h++)for(int z=0;z<b;z++){
            x[z*a+h]=ws[h*b+z];assert(ab(x[z*a+h])<=2*one);
        }
        t->wt[j][i]={b,a,std::move(x)};ws+=a*b;
    }
    return t;
}
extern "C" void drop_tensor(Table*t){delete t;}
struct Edge {int j,l,off,base; I c;};
extern "C" void apply(Table*t, int k, const int*map,const I*coeff,
                       int adj,int w,const I*x,I*y){
    auto &W=adj?t->wt:t->w;
    std::vector<Edge> tasks[M][M];
    for(int a=0;a<k;a++){
        const int*r=map+6*a;
        int i=r[0],j=r[1],l=r[2],h=r[3],o=r[4],p=r[5];
        if(adj){std::swap(i,l);std::swap(j,h);std::swap(o,p);}
        assert(W[i][l].v.size() && W[j][h].v.size());
        tasks[i][h].push_back({j,l,o,p,coeff[a]});
    }
    for(int i=0;i<M;i++)for(int h=0;h<M;h++)if(!tasks[i][h].empty()){
        int ni=t->d[i],nh=t->d[h],len=ni*nh*w;
        std::vector<I> u[M],z[M];
        int out[M]={};
        for(const auto& e:tasks[i][h]){
            auto& P=u[e.l];
            if(P.empty()){
                const auto& a=W[i][e.l];
                P.resize(len);
                int width=nh*w;
                for(int r=0;r<ni;r++)for(int j=0;j<a.m;j++){
                    I v=a.v[r*a.m+j];
                    const I*b=x+e.base*w+j*width;
                    if(v)for(int p=0;p<width;p++)P[r*width+p]+=prod(v,b[p]);
                }
            }
            auto& Q=z[e.j];
            if(Q.empty()){Q.resize(len);out[e.j]=e.off;}
            assert(out[e.j]==e.off);
            if(e.c)for(int a=0;a<len;a++)Q[a]+=prod(e.c,P[a]);
        }
        for(int j=0;j<M;j++)if(!z[j].empty()){
            const auto& b=W[j][h];int nj=b.n;
            for(int r=0;r<ni;r++)for(int c=0;c<nj;c++){
                I* dst=y+(out[j]+r*nj+c)*w;
                for(int q=0;q<nh;q++){
                    I v=b.v[c*nh+q];
                    const I* src=z[j].data()+(r*nh+q)*w;
                    if(v)for(int p=0;p<w;p++)dst[p]+=prod(src[p],v);
                }
            }
        }
    }
}

// Contract on the first orientation at the output, since T commutes with
// signed exchange. The input has both orientations. Output is on grid 2^-50.
struct Entry {int i,j,a,b,sgn;};
extern "C" void dense(Table*t,int n,const Entry*idx,int k,const int*plan,
        const I*coef,const I*rt, i64*out){
    std::vector<I> tab(M*M*M*M);
    auto ref=[&](int i,int j,int l,int h)->I&{return tab[((i*M+j)*M+l)*M+h];};
    for(int a=0;a<k;a++){
        const int*r=plan+6*a;
        ref(r[0],r[1],r[2],r[3])=coef[a];
    }
    for(int r=0;r<n;r++){
        auto [i,j,a,b,orient]=idx[r];
        for(int c=0;c<n;c++){
            auto [l,h,u,v,sign]=idx[c];
            auto term=[&](int l0,int h0,int u0,int v0){
                I f=ref(i,j,l0,h0);
                if(!f)return I(0);
                const auto&A=t->w[i][l0]; const auto&B=t->w[j][h0];
                return prod(f,prod(A.v[a*A.m+u0],B.v[b*B.m+v0]));
            };
            I x=term(l,h,u,v);
            if(sign)x+=sign*term(h,l,v,u);
            if(orient && !sign)x=prod(x,rt[0]);
            if(!orient && sign)x=prod(x,rt[1]);
            assert(ab(x)<2*one);
            out[r*n+c]=i64((x+(I(1)<<(F-51)))>>(F-50));
        }
    }
}


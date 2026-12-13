// Portable x86-64 Linux version for the short-ring test.
// No AVX-512 instructions are required. Compile as C++20 for floor shifts.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <array>
using Z=std::int64_t;
using L=__int128_t;
constexpr int bits=24;
constexpr Z mask=(Z(1)<<bits)-1;

extern "C" void multiply(int n,const Z *a,const Z *b,Z*c){
    assert(0<n && n<=400);
    const int pitch=(n+7)/8*8,plane=pitch*n;
    #pragma omp parallel for schedule(static) if(n>=64)
    for(int r=0;r<n;r++)for(int col=0;col<pitch;col+=8){
        Z accum[9][8]={};
        for(int k=0;k<n;k++){
            const Z *block=b+((col/8)*n+k)*40;
            for(int i=0;i<5;i++) {
                Z x=a[i*plane+r*pitch+k];
                for(int j=0;j<5;j++){
                    #pragma omp simd
                    for(int t=0;t<8;t++)accum[i+j][t]+=x*block[8*j+t];
                }
            }
        }
        for(int t=0;t<8;t++){
            Z carry=0;
            for(int q=0;q<=8;q++){
                auto digit=accum[q][t]+carry;
                carry=digit>>bits;
                if(q>=4)c[(q-4)*plane+r*pitch+col+t]=q==8?digit:(digit&mask);
            }
        }
    }
}

extern "C" void pairing(int n,const Z *a,const Z *b,Z*z){
    assert(n>0 && n<=400);
    const int plane=n*((n+7)/8*8);
    L raw[12]={};
    for(int i=0;i<5;i++)for(int j=0;j<5;j++){
        for(int first=0;first<plane;first+=1024){
            int end=std::min(plane,first+1024);
            Z sum=0;
            #pragma omp simd reduction(+:sum)
            for(int k=first;k<end;k++)sum+=a[i*plane+k]*b[j*plane+k];
            raw[i+j]+=sum;
        }
    }
    for(int i=0;i<11;i++){
        z[i]=Z(raw[i]&mask);
        raw[i+1]+=raw[i]>>bits;
    }
    assert(-mask<=raw[11] && raw[11]<=mask);
    z[11]=Z(raw[11]);
}

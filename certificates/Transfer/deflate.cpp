// Form the rounded Gram targets and a Frobenius bound. Inputs T,J,V have
// respectively 50,25,25 bits after the point. Use both orientations.
#include <cstdint>
#include <cassert>
#include <cstdlib>
using I=__int128_t;
using u64=std::uint64_t;
using i64=std::int64_t;
extern "C" void subtract(int n,int k,int sym,const i64*T,
                          const i64*J,const i64*V,int*Q,u64*sq) {
    assert(n>0 && n<=17000 && k>=0 && k<=300);
    for(int i=0;i<n;i++){
        I sum=0;
        for(int j=0;j<n;j++){
            i64 f=T[i*n+j];
            assert(std::abs(f)<(i64(1)<<51));
            if(sym){
                assert(std::abs(f-T[j*n+i])<=2);
                if(i<j)f=T[j*n+i];
            }
            i64 x=(std::abs(f)+((i64(1)<<24)-1))>>24;
            sum+=I(x)*x;
            i64 z=2*f;
            for(int h=0;h<k;h++){
                if(sym)z-=J[i*k+h]*V[j*k+h]+V[i*k+h]*J[j*k+h];
                else z-=2*J[i*k+h]*V[j*k+h];
            }
            i64 t=(z+(i64(1)<<24))>>25;
            assert(std::abs(t)<(i64(1)<<27));
            Q[i*n+j]=int(t);
        }
        assert(sum<(I(1)<<63));
        sq[i]=u64(sum);
    }
}

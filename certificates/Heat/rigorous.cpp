// All acceptance tests below use integers. No numerical library is linked.
// Requires GCC or Clang __int128 and two's complement signed int32/64.
#include <algorithm>
#include <cstdint>
#include <vector>
using i32 = int32_t;
using i64 = int64_t;
using wide = __int128;
constexpr i64 D = 1LL << 50, B = 1LL << 23, T = 1LL << 51;
static_assert(D == 16 * B * B);
static wide magnitude(wide z) { return z < 0 ? -z : z; }
static i64 square(i32 x) { return i64(x) * x; }

// Proposal vectors z and lower triangular L use the grid 1/B. Before
// each dot product, certify the exact row norms. This bounds all partial
// sums of absolute products by Cauchy-Schwarz, independently of SIMD order.
static bool admissible(const i32 *x, const i32 *y, int n, int k, bool tri) {
    for (int i=0; i<n; ++i) {
        wide s = 0;
        for (int j=0; j<k; ++j) {
            int p = i*k+j;
            s += wide(square(x[p])) + square(y[p]);
            if (tri && j>i && (x[p] || y[p])) return false;
        }
        if (s > 128*B*B) return false;
    }
    return true;
}

struct Pair { i64 re, im; };

// dot of row i with conjugate of row j. Each component's sum
// of absolute scalar products is at most 128 B^2 = 2^53.
template<bool real>
static inline Pair dot(const i32 *r, const i32 *q, int width, int i, int j, int count) {
    const i32 *a = r+i*width, *b = r+j*width;
    const i32 *c = q+i*width, *d = q+j*width;
    i64 s = 0, t = 0;
    #pragma omp simd reduction(+:s,t)
    for (int l=0; l<count; ++l) {
        s += i64(a[l])*b[l];
        if (!real) {
            s += i64(c[l])*d[l];
            t += i64(c[l])*b[l] - i64(a[l])*d[l];
        }
    }
    return {s,t};
}

// Input A is Hermitian CSR. The Python caller checks CSR structure,
// Hermiticity, shapes, strides, integer widths and all sparse values.
template<bool real>
static i64 defect(int n, int k, const i32 *ptr, const i32 *idx,
                  const i64 *ar, const i64 *ai, i64 tau,
                  const i32 *zr, const i32 *zi, const i32 *lr, const i32 *li) {
    if (n<1 || n>5000 || k<0 || k>n ||
        !admissible(lr,li,n,n,true) || !admissible(zr,zi,n,k,false)) return -1;
    if (real) {
        for (int i=0; i<n*n; ++i) if (li[i]) return -1;
        for (int i=0; i<n*k; ++i) if (zi[i]) return -1;
    }
    std::vector<wide> err(n);
    std::vector<i64> a(n), b(n);
    for (int i=0; i<n; ++i) {
        for (int l=ptr[i]; l<ptr[i+1]; ++l) {
            a[idx[l]]=ar[l]; b[idx[l]]=ai[l];
        }
        for (int j=0; j<=i; ++j) {
            Pair g=dot<real>(lr,li,n,i,j,j+1), z=dot<real>(zr,zi,k,i,j,k);
            // D*(A-tau I+16 ZZ^*-L L^*); exact since D/B^2=16.
            wide x=wide(a[j])-(i==j?tau:0)+16*(16*wide(z.re)-g.re);
            wide y=wide(b[j])+16*(16*wide(z.im)-g.im);
            wide w=magnitude(x)+magnitude(y);
            err[i]+=w;
            if (j!=i) err[j]+=w;
        }
        for (int l=ptr[i]; l<ptr[i+1]; ++l) {
            a[idx[l]]=0; b[idx[l]]=0;
        }
    }
    wide worst=*std::max_element(err.begin(),err.end());
    return worst < D ? i64(worst) : -2;
}

extern "C" i64 certify_defect(int real, int n, int k, const i32 *ptr,
    const i32 *idx, const i64 *ar, const i64 *ai, i64 tau,
    const i32 *zr, const i32 *zi, const i32 *lr, const i32 *li) {
    return (real ? defect<true> : defect<false>)(n,k,ptr,idx,ar,ai,tau,zr,zi,lr,li);
}

// Each residual is formed exactly on the product grid 1/(D*T).
// For storage, round each absolute component *up* to a multiple of 1/T.
// Norms are bounded below by 1/2 after squaring. This avoids any use of
// approximate orthogonality of returned numerical eigenvectors.
extern "C" int certify_residual(int n, int k, const i32 *ptr, const i32 *idx,
    const i64 *ar, const i64 *ai, const i64 *yr, const i64 *yi,
    const i64 *lambda, i64 *out) {
    if (n<1 || n>5000 || k<0 || k>n) return -1;
    for (int i=0; i<n*k; ++i)
        if (magnitude(yr[i])>2*T || magnitude(yi[i])>2*T) return -2;
    for (int i=0; i<ptr[n]; ++i)
        if (magnitude(ar[i])>128*D || magnitude(ai[i])>128*D) return -2;
    for (int c=0; c<k; ++c) {
        if (magnitude(lambda[c])>128*D) return -2;
        wide norm=0, total=0;
        for (int i=0; i<n; ++i) {
            int p=i*k+c;
            wide x=-wide(lambda[c])*yr[p], y=-wide(lambda[c])*yi[p];
            norm+=wide(yr[p])*yr[p]+wide(yi[p])*yi[p];
            for (int t=ptr[i]; t<ptr[i+1]; ++t) {
                int r=idx[t]*k+c;
                x+=wide(ar[t])*yr[r]-wide(ai[t])*yi[r];
                y+=wide(ar[t])*yi[r]+wide(ai[t])*yr[r];
            }
            // 2*5001*2^57*2^52 < 2^123. The following cap
            // makes even a corrupted proposal safe when squaring.
            x=(magnitude(x)+D-1)/D;
            y=(magnitude(y)+D-1)/D;
            if (x>=i64(1)<<28 || y>=i64(1)<<28) return -3;
            total+=x*x+y*y;
        }
        if (2*norm < wide(T)*T || total>=wide(1)<<62) return -4;
        out[c]=i64(total);
    }
    return 0;
}

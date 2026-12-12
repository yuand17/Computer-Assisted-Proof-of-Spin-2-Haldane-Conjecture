// A single-threaded signed integer matrix product. No approximate arithmetic.
// The caller checks that m,k,n are valid and that every dot product
// has sum of absolute products < 2^63. C has stride 24*ceil(n/24).
#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <immintrin.h>

namespace {
using i32 = std::int32_t;
using i64 = std::int64_t;
using Size = std::ptrdiff_t;
constexpr int K = 128;
constexpr int W = 24;

template<int H>
inline void tile(const i32* a, const i64* packed, i64* c,
                 Size lda, Size ldc, Size depth, bool first) {
    __m512i acc[H][3];
    #pragma GCC unroll 8
    for (int i = 0; i < H; ++i) {
        #pragma GCC unroll 3
        for (int j = 0; j < 3; ++j) {
            acc[i][j] = first ? _mm512_setzero_si512()
                              : _mm512_loadu_si512(c+i*ldc+8*j);
        }
    }
    for (Size t = 0; t < depth; ++t) {
        const i64* b = packed + t*W;
        __m512i y0 = _mm512_load_si512(b);
        __m512i y1 = _mm512_load_si512(b+8);
        __m512i y2 = _mm512_load_si512(b+16);
        #pragma GCC unroll 8
        for (int i = 0; i < H; ++i) {
            // mul_epi32 uses the low SIGNED 32 bits of each 64-bit lane.
            __m512i x = _mm512_set1_epi32(a[i*lda+t]);
            acc[i][0] = _mm512_add_epi64(acc[i][0], _mm512_mul_epi32(x,y0));
            acc[i][1] = _mm512_add_epi64(acc[i][1], _mm512_mul_epi32(x,y1));
            acc[i][2] = _mm512_add_epi64(acc[i][2], _mm512_mul_epi32(x,y2));
        }
    }
    #pragma GCC unroll 8
    for (int i = 0; i < H; ++i)
        for (int j = 0; j < 3; ++j)
            _mm512_storeu_si512(c+i*ldc+8*j,acc[i][j]);
}
}

extern "C" void exact_dot(const i32* a, const i32* b, i64* c,
                          Size m, Size k, Size n) {
    const Size ldc = ((n+W-1)/W)*W;
    alignas(64) i64 buf[K*W];
    for (Size j = 0; j < n; j += W) {
        const Size width = std::min<Size>(n-j,W);
        for (Size t = 0; t < k; t += K) {
            const Size depth = std::min<Size>(K,k-t);
            for (Size u = 0; u < depth; ++u) {
                i64* row = buf+u*W;
                const i32* source = b+(t+u)*n+j;
                for (Size v = 0; v < width; ++v) row[v] = source[v];
                std::fill(row+width, row+W, 0);
            }
            Size i = 0;
            for (; i+8 <= m; i+=8)
                tile<8>(a+i*k+t,buf,c+i*ldc+j,k,ldc,depth,t==0);
            for (; i < m; ++i)
                tile<1>(a+i*k+t,buf,c+i*ldc+j,k,ldc,depth,t==0);
        }
    }
}

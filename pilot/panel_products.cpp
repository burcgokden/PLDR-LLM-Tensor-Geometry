// Dot products of two row families. Inputs use at most 56 magnitude bits.
// With at most 4096 terms, partial sums fit in 124 magnitude bits.
// Store low and high words of the two's-complement result independently.
#include <cstdint>
#include <cstddef>

extern "C" void panel_products(std::size_t m, std::size_t n, std::size_t width,
                               const std::int64_t* x, const std::int64_t* y,
                               std::uint64_t* words) {
    #pragma omp parallel for schedule(static)
    for (std::size_t row = 0; row < m; ++row) {
        for (std::size_t col = 0; col < n; ++col) {
            __int128 acc = 0;
            for (std::size_t k = 0; k < width; ++k)
                acc += static_cast<__int128>(x[row * width + k]) * y[col * width + k];
            const auto bits = static_cast<unsigned __int128>(acc);
            const std::size_t p = 2 * (row * n + col);
            words[p] = static_cast<std::uint64_t>(bits);
            words[p + 1] = static_cast<std::uint64_t>(bits >> 64);
        }
    }
}

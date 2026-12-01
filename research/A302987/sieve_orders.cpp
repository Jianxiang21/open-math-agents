#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>

using Word = std::uint64_t;

Word power(Word base, int exponent, int modulus) {
    Word result = 1;
    while (exponent) {
        if (exponent & 1) result = result * base % modulus;
        base = base * base % modulus;
        exponent >>= 1;
    }
    return result;
}

int main(int argc, char** argv) {
    if (argc != 3) return 1;
    const int limit = std::atoi(argv[1]);
    const int max_order = std::atoi(argv[2]);
    std::vector<int> smallest(limit + 1);
    for (int i = 2; i <= limit; ++i) {
        if (smallest[i] == 0) {
            smallest[i] = i;
            if (Word(i) * i <= Word(limit)) {
                for (int k = i*i; k <= limit; k += i) {
                    if (smallest[k] == 0) smallest[k] = i;
                }
            }
        }
    }
    for (int q = 5; q <= limit; ++q) {
        if (smallest[q] != q || (q % 24 != 1 && q % 24 != 5)) continue;
        int degree = q-1;
        while (degree % 2 == 0) degree /= 2;
        Word base = (q - (9%q)) % q;
        if (power(base, degree, q) != 1) continue;
        int order = degree;
        while (degree > 1) {
            int factor = smallest[degree];
            while (degree % factor == 0) degree /= factor;
            while (order % factor == 0 && power(base, order/factor, q) == 1) order /= factor;
        }
        if (order <= max_order) std::cout << q << ' ' << order << '\n';
    }
}

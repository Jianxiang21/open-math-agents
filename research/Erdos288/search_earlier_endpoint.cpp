// Exhaust all separated solutions with b <= B and upper length <= V.
// c and d are unrestricted. Output goes to verify_candidates.py.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <vector>

using U = std::uint64_t;
using W = __uint128_t;
const W scale = W(1) << 110;

W ceil_quotient(W numerator, W denominator) {
    return numerator/denominator + (numerator%denominator != 0);
}

struct ModularTest {
    U prime;
    std::vector<std::uint32_t> prefix;
    ModularTest(U bound, U p) : prime(p), prefix(bound+1) {
        std::vector<std::uint32_t> inverse(bound+1);
        inverse[1] = 1;
        for (U k=1; k<=bound; ++k) {
            if (k>1) inverse[k] = p-(p/k)*inverse[p%k]%p;
            if (k*inverse[k]%p != 1) throw std::runtime_error("bad inverse");
            prefix[k] = (prefix[k-1]+U(inverse[k]))%p;
        }
    }
    bool possible(U a,U b,U c,U v,U n) const {
        U required=(n+prime-prefix[b]+prefix[a-1])%prime;
        U numerator=0, denominator=1;
        for (U i=0; i<v; ++i) {
            U term=(c+i)%prime;
            numerator=(numerator*term+denominator)%prime;
            denominator=denominator*term%prime;
        }
        return required*denominator%prime==numerator;
    }
};

int main(int argc,char** argv) {
    if (argc!=3) return 1;
    U bound=std::stoull(argv[1]), max_length=std::stoull(argv[2]);
    if (bound<1 || bound>50000000 || max_length<1 || max_length>64)
        throw std::runtime_error("use B within [1,50000000] and V within [1,64]");
    std::vector<W> prefix(bound+1);
    for (U k=1; k<=bound; ++k) prefix[k]=prefix[k-1]+scale/k;
    ModularTest first(bound,1000000007), second(bound,1000000009);
    std::vector<U> cursor(max_length+40);
    U lower_count=0, upper_count=0, survivors=0;
    for (U b=1; b<=bound; ++b) {
        // H(c,d) <= v/(b+1), so only lower sums just below an integer qualify.
        W upper_max=ceil_quotient(max_length*scale,b+1);
        for (U n=1; n*scale<=prefix[b]+b+upper_max; ++n) {
            if (n>=cursor.size()) throw std::runtime_error("unexpected integer total");
            W target=n*scale;
            W minimum=prefix[b]>target ? prefix[b]-target : 0;
            U& begin=cursor[n];
            while (begin<b && prefix[begin]<minimum) ++begin;
            for (U k=begin; k<b; ++k) {
                U a=k+1,u=b-k;
                W floor=prefix[b]-prefix[k];
                if (floor+b+upper_max<target) break;
                if (floor>=target || floor+u+upper_max<target) continue;
                W gap_high=target-floor;
                if (gap_high<=u) throw std::runtime_error("ambiguous sign; increase precision");
                W gap_low=gap_high-u;
                ++lower_count;
                for (U v=1; v<=max_length; ++v) {
                    // v/(c+v-1) <= H(c,d) <= v/c.
                    W lower=ceil_quotient(v*scale,gap_high);
                    W from=std::max<W>(b+1, lower>=v ? lower-(v-1) : 1);
                    W to=v*scale/gap_low;
                    // HarmonicMean.lean proves c = ceil(v/H - (v-1)/2)
                    // whenever (v-1)^2 < 4c+2(v-1). Use c >= b+1.
                    if ((v-1)*(v-1)<4*(b+1)+2*(v-1)) {
                        auto midpoint_start = [&](W gap) {
                            W numerator=2*v*scale;
                            W correction=(v-1)*gap;
                            return numerator<=correction ? W(0) :
                                ceil_quotient(numerator-correction,2*gap);
                        };
                        from=std::max<W>(from,midpoint_start(gap_high));
                        to=std::min<W>(to,midpoint_start(gap_low));
                    }
                    if (to>std::numeric_limits<U>::max()-max_length)
                        throw std::runtime_error("upper endpoint beyond arithmetic range");
                    if (from>to) continue;
                    for (U c=U(from); c<=U(to); ++c) {
                        ++upper_count;
                        // The harmonic and arithmetic mean bounds in HarmonicMean.lean
                        // give v/mid <= H(c,v) <= v*(1/c+1/(c+v-1))/2.
                        W mid_lower=ceil_quotient(2*v*scale, 2*W(c)+v-1);
                        W end_upper=ceil_quotient(v*scale,2*W(c))+
                            ceil_quotient(v*scale,2*(W(c)+v-1));
                        if (mid_lower>gap_high || end_upper<gap_low) continue;
                        if (!first.possible(a,b,c,v,n) || !second.possible(a,b,c,v,n)) continue;
                        ++survivors;
                        std::cout << "C " << a << ' ' << u << ' ' << c << ' ' << v << ' ' << n << '\n';
                    }
                }
            }
        }
    }
    std::cerr << "complete B=" << bound << ", V=" << max_length << ", eligible lower intervals="
              << lower_count << ", upper candidates=" << upper_count << ", survivors=" << survivors << '\n';
}

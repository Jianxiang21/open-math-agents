// Exhaustively screen pairs of intervals of length at most L.
// Every reported candidate is to be tested with exact rational arithmetic.
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <vector>

using U = std::uint64_t;
using Wide = __uint128_t;
constexpr U scale = U(1) << 58;

struct Interval {
    std::uint16_t start, length;
    U floor_sum;
};

struct Bounds {
    U low, high;
};

U ceil_div(Wide x, Wide y) {
    return U(x / y + (x % y != 0));
}

// Write T=2c+v-1 and x_i=2i-v+1. Symmetric terms have cancelling odd
// powers in 1/(T+x_i). The means of x_i^2 and x_i^4 are
// (v^2-1)/3 and (v^2-1)(3v^2-7)/15. Bound the remaining even terms
// by the geometric tail with ratio ((v-1)/T)^2 <= 1/2.
Bounds far_bounds(U c, U v) {
    U t = 2*c+v-1;
    Wide t2 = Wide(t)*t;
    U d2 = (v-1)*(v-1);
    if (2*Wide(d2)>t2) throw std::runtime_error("geometric tail bound unavailable");
    Wide numerator = 2*Wide(scale)*v;
    U low = U(numerator/t);
    U high = ceil_div(numerator,t);
    if (v==1) return {low,high};
    U v2=v*v;
    U low2=U(Wide(low)*(v2-1)/t2);
    U high2=ceil_div(Wide(high)*(v2-1),t2);
    U low4=U(Wide(low2)*(3*v2-7)/(15*t2));
    U high4=ceil_div(Wide(high2)*(3*v2-7),15*t2);
    U tail=high;
    for (int i=0;i<3;++i) tail=ceil_div(Wide(tail)*d2,t2);
    return {low+low2/3+low4,high+ceil_div(high2,3)+high4+2*tail};
}

// A rational identity remains valid modulo any prime that divides none
// of its denominators. Prefix sums of inverses check a whole interval at once.
struct ModularSums {
    const U p;
    std::vector<U> sums;
    explicit ModularSums(U prime) : p(prime), sums(prime) {
        std::vector<U> inv(p);
        inv[1]=1;
        for (U i=1;i<p;++i) {
            if (i>1) inv[i]=p-(p/i)*inv[p%i]%p;
            if (i*inv[i]%p!=1) throw std::runtime_error("invalid modular inverse");
            sums[i]=(sums[i-1]+inv[i])%p;
        }
    }
    bool excludes(const Interval& x,U c,U v,U n) const {
        U i=x.start%p, j=c%p;
        if (!i || !j || i+x.length>p || j+v>p) return false;
        U first=sums[i+x.length-1]+p-sums[i-1];
        U second=sums[j+v-1]+p-sums[j-1];
        return (first+second)%p!=n%p;
    }
};

void emit(const Interval& first,U c,U v,U n) {
    static const ModularSums tests[] = {ModularSums(65537),ModularSums(131071),ModularSums(524287)};
    for (const auto& test:tests)
        if (test.excludes(first,c,v,n)) return;
    std::cout << "C " << first.start << ' ' << first.length << ' '
              << c << ' ' << v << ' ' << n << '\n';
}

// H(c,v) decreases with c. Estimate the start, then use the rigorous bounds
// on BOTH sides to certify that no start outside the bracket can give r.
void search_far(const Interval& first,U v,U n,Bounds r,U cutoff) {
    U far_start=cutoff+1;
    Wide budget=Wide(scale)*v;
    if (budget/r.low > 1000000000000000ULL)
        throw std::runtime_error("maximum possible start exceeds the certified arithmetic range");
    U last=U(budget/r.low);
    if (last<far_start) return;
    long double midpoint=(static_cast<long double>(r.low)+r.high)/(2*scale);
    long double estimate=v/std::expm1(midpoint)+0.5L;
    U center=std::clamp(U(estimate),far_start,last);
    U lo=std::max(far_start,center-1);
    U hi=std::min(last,center+1);
    for (U step=2;lo>far_start && far_bounds(lo-1,v).low<=r.high;step*=2)
        lo=lo-far_start<step ? far_start : lo-step;
    for (U step=2;hi<last && far_bounds(hi+1,v).high>=r.low;step*=2)
        hi=last-hi<step ? last : hi+step;
    for (U c=lo;c<=hi;++c) {
        Bounds h=far_bounds(c,v);
        if (h.low<=r.high && h.high>=r.low) emit(first,c,v,n);
    }
}

int main(int argc,char** argv) {
    if (argc!=2) return 1;
    U L=std::stoull(argv[1]);
    if (L<4 || L>4096) throw std::runtime_error("supported lengths are 4 through 4096");
    U cutoff=std::max(2*L,U(L*std::sqrt(static_cast<long double>(L))));
    std::vector<U> prefix(cutoff+L+1);
    for (U i=1;i<prefix.size();++i) prefix[i]=prefix[i-1]+scale/i;
    auto floor_sum=[&](U a,U k){return prefix[a+k-1]-prefix[a-1];};

    std::vector<Interval> lower;
    lower.reserve(L*L*9/8+2*L);
    for (U a=1;a<=2*L;++a) {
        for (U u=1;u<=L;++u) {
            U f=floor_sum(a,u);
            // Every valid partner starts at c>=a and has at most L terms.
            if (f+u+floor_sum(a,L)+L<scale) continue;
            lower.push_back({static_cast<std::uint16_t>(a),static_cast<std::uint16_t>(u),f});
        }
    }
    // Group the lower intervals by the high bits of the complementary
    // residue. An exact match can only lie in a scaled interval of width 2L.
    unsigned shift=58;
    while ((scale>>shift)*4 < lower.size()) --shift;
    U bins=scale>>shift;
    std::vector<unsigned> offsets(bins+1);
    auto residue=[](U x){return (scale-x%scale)%scale;};
    for (const auto& x:lower) ++offsets[(residue(x.floor_sum)>>shift)+1];
    for (U i=1;i<=bins;++i) offsets[i]+=offsets[i-1];
    std::vector<unsigned> indices(lower.size());
    {
        auto position=offsets;
        for (unsigned i=0;i<lower.size();++i)
            indices[position[residue(lower[i].floor_sum)>>shift]++]=i;
    }
    for (U c=1;c<=cutoff;++c) {
        for (U v=1;v<=L;++v) {
            U s=floor_sum(c,v), low=s%scale, high=low+2*L;
            auto check=[&](U first_key,U last_key) {
                unsigned begin=offsets[first_key>>shift], end=offsets[(last_key>>shift)+1];
                for (unsigned i=begin;i<end;++i) {
                    const Interval& x=lower[indices[i]];
                    if (x.start>c) continue;
                    U total=x.floor_sum+s;
                    U n=ceil_div(total,scale);
                    if (n>0 && n*scale-total<=x.length+v) emit(x,c,v,n);
                }
            };
            if (high<scale) check(low,high);
            else {check(low,scale-1);check(0,high-scale);}
        }
    }
    std::cerr << "near search finished through start " << cutoff << '\n';
    for (const Interval& x:lower) {
        U n=x.floor_sum/scale+1;
        U gap=n*scale-x.floor_sum;
        if (gap<=x.length)
            throw std::runtime_error("lower sum straddles an integer; increase precision");
        Bounds r{gap-x.length,gap};
        // At c>cutoff the partner is less than one. A lower sum exactly
        // equal to an integer has next target gap one and therefore cannot contribute.
        if (Wide(r.low)*(cutoff+1)>Wide(scale)*L) continue;
        U v0=std::max(U(1),ceil_div(Wide(r.low)*(cutoff+1),scale));
        for (U v=v0;v<=L;++v) search_far(x,v,n,r,cutoff);
    }
    std::cerr << "complete L=" << L << ", eligible first intervals=" << lower.size() << '\n';
}

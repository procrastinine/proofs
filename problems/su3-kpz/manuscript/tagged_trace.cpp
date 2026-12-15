// Exact short-time coefficients for SU(d) exchange on the integer line.
// c++ -O3 -std=c++20 tagged_trace.cpp -o tagged_trace
// ./tagged_trace              # Taylor derivatives through order twelve
// ./tagged_trace 10 > moments.txt && python3 colour_moments.py moments.txt
//
// An extra site, called the tag, is fixed by every physical translation.
// Each output row gives a derivative order, a displacement and the integer
// coefficients of that derivative in ascending powers of z = d^(-2).
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

namespace {
constexpr int limit = 10;
constexpr int origin = limit;
constexpr int tag = 2*limit+1;
using Integer = std::int64_t;
using Mask = std::uint32_t;
using Perm = std::array<unsigned char, tag+1>;
using Words = std::map<Perm, Integer>;
using Polynomial = std::array<Integer, limit+2>;
constexpr Mask sites = (Mask(1)<<tag)-1;

Perm identity() {
    Perm p{};
    for (int i = 0; i <= tag; ++i) p[i] = i;
    return p;
}

Perm inverse(const Perm& p) {
    Perm q{};
    for (int i = 0; i <= tag; ++i) q[p[i]] = i;
    return q;
}

Mask support(const Perm& p) {
    Mask mask = 0;
    for (int i = 0; i < tag; ++i)
        if (p[i] != i) mask |= Mask(1)<<i;
    return mask;
}

// At the r-th commutator only bonds meeting the preceding support matter.
Words bracket(const Words& words, int r) {
    Words next;
    for (const auto& [p, a] : words) {
        Perm inv = inverse(p);
        for (int i = origin-r; i < origin+r; ++i) {
            if (p[i] == i && p[i+1] == i+1) continue;
            Perm left = p, right = p;
            std::swap(left[inv[i]], left[inv[i+1]]);
            std::swap(right[i], right[i+1]);
            next[left] += a;
            next[right] -= a;
        }
    }
    for (auto it = next.begin(); it != next.end(); ) {
        if (it->second == 0) it = next.erase(it);
        else ++it;
    }
    return next;
}

// A term represents a * d^(-loss) times a permutation. Tracing out a
// physical site deletes it from its cycle. A fixed point costs nothing.
// Deleting a point of a longer cycle costs exactly one factor of 1/d.
struct Term {
    Perm p;
    Mask active;
    int loss;
    Integer a;
};
using Terms = std::vector<Term>;

Terms restrict_to(const Terms& input, Mask keep) {
    std::map<std::pair<Perm, int>, Integer> sums;
    for (const auto& t : input) {
        Perm p = t.p;
        int loss = t.loss;
        for (Mask bits = t.active & ~keep; bits; bits &= bits-1) {
            int i = std::countr_zero(bits);
            if (p[i] == i) continue;
            int j = p[i];
            while (p[j] != i) j = p[j];
            p[j] = p[i];
            p[i] = i;
            ++loss;
        }
        sums[{p, loss}] += t.a;
    }
    Terms result;
    for (const auto& [key, a] : sums)
        if (a) result.push_back({key.first, support(key.first), key.second, a});
    return result;
}

// Consecutive local indices for the active sites and the tag.
// In the second factor a physical index i refers to site i+x.
struct Local {
    std::array<unsigned char, limit+2> p{};
    Integer a;
    int loss;
};

std::vector<Local> relabel(const Terms& list, Mask mask, int x) {
    std::array<int, tag+1> idx{};
    int size = 0;
    const Mask all = mask | (Mask(1)<<tag);
    for (Mask b = all; b; b &= b-1) idx[std::countr_zero(b)] = size++;
    if (size > limit+2) throw std::logic_error("support too large");
    std::vector<Local> out;
    out.reserve(list.size());
    for (const auto& term : list) {
        Local a{{}, term.a, term.loss};
        for (Mask b = all; b; b &= b-1) {
            int j = std::countr_zero(b);
            if (j != tag && j+x >= tag) {
                a.p[idx[j]] = idx[j];
                continue;
            }
            int image = term.p[j == tag ? tag : j+x];
            if (image != tag && (image < x || !(mask & (Mask(1)<<(image-x)))))
                throw std::logic_error("untraced site");
            a.p[idx[j]] = idx[image == tag ? tag : image-x];
        }
        out.push_back(a);
    }
    return out;
}

// Each product consists of two m-fold commutators, with the first
// permutation already inverted. The full permutation has even parity.
void pair_terms(const Terms& first, const Terms& second, Mask mask, int x, Polynomial& h) {
    if (second.empty()) return;
    const auto left = relabel(first, mask, 0), right = relabel(second, mask, x);
    const int n = 1 + std::popcount(mask);
    for (const auto& a : left) for (const auto& b : right) {
        int length = n + b.loss;
        Mask unseen = (Mask(1)<<n)-1;
        while (unseen) {
            --length;
            int i = std::countr_zero(unseen);
            do {
                unseen &= ~(Mask(1)<<i);
                i = a.p[b.p[i]];
            } while ((unseen>>i) & 1);
        }
        if (length % 2) throw std::logic_error("odd permutation");
        h.at(length/2) += a.a * b.a;
    }
}

void derivatives(const Words& words, int m) {
    Integer norm = 0;
    Terms full;
    std::map<Mask, Terms> groups, intervals;
    for (const auto& [p, a] : words) {
        norm += std::abs(a);
        Mask mask = support(p);
        groups[mask].push_back({inverse(p), mask, 0, a});
        full.push_back({p, mask, 0, a});
    }
    // Before pairing, every trace reduces or preserves the sum of absolute
    // coefficients. Its square bounds every partial sum in one output row.
    if (norm > 200000000) throw std::overflow_error("coefficient bound");

    // Cache partial traces on intervals to shorten the restrictions to masks.
    const Mask big = ((Mask(1)<<(2*m+1))-1) << (origin-m);
    intervals[big] = std::move(full);
    for (int len = 2*m; len >= 1; --len) {
        for (int j = origin-m; j <= origin+m+1-len; ++j) {
            Mask keep = ((Mask(1)<<len)-1)<<j;
            int extra = j > origin-m ? j-1 : j+len;
            intervals[keep] = restrict_to(intervals.at(keep | (Mask(1)<<extra)), keep);
        }
    }

    Polynomial mass{};
    for (int x = 0; x <= 2*m; ++x) {
        Polynomial h{};
        for (const auto& [mask, first] : groups) {
            // Only the intersection with the translated support can contribute.
            // With no intersection the second factor traces to zero even at
            // the tag, by conjugation invariance and the vanishing total trace.
            Mask keep = (mask<<x) & sites & big;
            if (!keep) continue;
            Mask span = ((Mask(1)<<std::bit_width(keep))-1)
                      & ~((Mask(1)<<std::countr_zero(keep))-1);
            const auto& list = intervals.at(span);
            if (span == keep) pair_terms(first, list, mask, x, h);
            else pair_terms(first, restrict_to(list, keep), mask, x, h);
        }
        // Divide by 1-z using partial sums and include the sign of i^(2m).
        for (int i = 1; i <= m+1; ++i) h[i] += h[i-1];
        if (h[m+1]) throw std::logic_error("nonzero remainder");
        std::cout << 2*m << ' ' << x;
        for (int i = 0; i <= m; ++i) {
            Integer c = m % 2 ? -h[i] : h[i];
            std::cout << ' ' << c;
            mass[i] += (x ? 2 : 1)*c;
            if (m <= 6 && i > 0) {
                const int expected = m == 6 && i == 1
                    ? (x == 0 ? 22176 : x == 1 ? -22176 : x == 2 ? 11088 : 0) : 0;
                if (c != expected) throw std::logic_error("colour coefficient");
            }
        }
        std::cout << std::endl;
    }
    if (mass != Polynomial{}) throw std::logic_error("total charge");
}
}

int main(int argc, char** argv) {
    int last = argc > 1 ? std::stoi(argv[1]) : 6;
    if (argc > 2 || last < 1 || last > limit) throw std::invalid_argument("use an order from 1 to 10");
    Perm first = identity();
    std::swap(first[tag], first[origin]);
    Words words{{first, 1}};
    for (int m = 1; m <= last; ++m) {
        words = bracket(words, m);
        derivatives(words, m);
    }
}

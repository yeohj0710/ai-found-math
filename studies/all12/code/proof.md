# The maximum product of twelve axis-parallel square sides in a unit square

20 December 2026, KST. Computer-assisted proof, not peer reviewed.

**Problem.** Erich Friedman, [Math Magic, December 2019](https://erich-friedman.github.io/mathmagic/1219.html), squares in squares, n = 12. The entry credited to MM is 9/2²⁶. The page reports an update on December 14, 2026. We compare against that entry only. No priority or publication claim is made.

**Theorem.** Place twelve closed squares with positive sides and pairwise disjoint interiors inside the closed unit square. If their sides are parallel to the boundary, the maximum product of side lengths is

    P = a⁶ b⁴ c² = (305203 − 83941√13) / 17414258688,
    a = (7−√13)/12,  b = 1/2−a,  c = (1−a)/2.

Every maximizing multiset contains exactly six copies of a, four of b, and two of c. Zero sides, if allowed, do not help. This proves a lower bound for the unrestricted problem, exceeding the displayed reference by 9.1625923 percent. The upper bound does not cover tilted squares.

## 1. Construction

Along each of the top and bottom edges, place a row of four squares in order a,a,b,b from the left. Anchor each to its edge. Stack two a-squares at the right between the two rightmost b-squares. Center two c-squares vertically and place them side by side from the left. Indeed 2a+2b = 2c+a = 1, and 2a+c ≤ 1 since a ≤ 1/3. Also b ≤ a. This works for any a in [1/4,1/3]. At 1/4 the product is exactly the reference. In the interior the logarithmic derivative is

    6/a − 4/b − 1/c = (12a²−14a+3)/(2abc).

The smaller root gives the displayed construction. No complete horizontal or vertical cut through its interior avoids all square interiors. The obstruction to a first cut can also be checked at square endpoints (exact.py).

## 2. Reduction to permutations

Order centers by x+y. In that order, write their ranks in the x−y order. Break ties arbitrarily, consistently within each ordering. For a pair in the same order, Δx ≥ |Δy|, so their horizontal projections have disjoint interiors. A reversed pair has Δy ≥ |Δx| and the vertical projections have disjoint interiors. Here we used the fact that in at least one coordinate the center separation is at least half the sum of the two sides. It follows that the sum of the side lengths of every increasing or decreasing subsequence is at most 1. Call any such subsequence a chain.

Only necessity is needed. The eight symmetries of a permutation plot permute the points and preserve the collection of chain subsets up to relabeling. In particular a diagonal reflection exchanges positions with values, and a horizontal or vertical reflection changes the direction of monotonicity. Accordingly it suffices to check the lexicographically least permutation in each orbit. This is a direct geometric reduction related to [the sequence-pair representation](https://limsk.ece.gatech.edu/book/papers/sequence-pair.pdf).

## 3. Four sufficient certificates

Let s_i be the actual side lengths. In addition to the chain bounds we always have ∑s_i² ≤ 1. All numerical comparisons to P below are verified in the ordered field Q(√13) by exact.py.

**Case 0. A chain of six.** Its product is at most 6⁻⁶. The other six have total area at most 1 and hence product at most 6⁻³. Even this relaxed bound 6⁻⁹ is strictly smaller than P.

**Case 1. Disjoint chains of five and four.** Give the five indices targets t=1/5, the four t=1/4, and the other three t=√(11/60). Then ∑t_i²=1. By Cauchy–Schwarz, ∑t_i(s_i−t_i)≤0. Multiply this by 60/11. For each chain add its inequality ∑(s_i−t_i)≤0 multiplied by 1/t−60t/11, which is positive. This yields ∑s_i/t_i≤12. AM–GM now gives a product at most 5⁻⁵ 4⁻⁴ (11/60)^(3/2), strictly less than P.

**Case 2. Integer weights.** Choose k chains with repetition, and let v_i count occurrences. The combined inequality ∑v_i s_i ≤ k gives

    ∏s_i ≤ (k/12)¹² / ∏v_i

whenever every count is positive. Stop if the integer product of counts is at least ceil(6830674 (k/12)¹²). This is a strict bound since 1/6830674 < P. No optimality of the chosen weights is required.

**Case 3. A six-chain certificate.** Choose disjoint length-four chains F,G. Of the remaining four indices, call two T and the other two U. Require each member of T together with U to form a triple. Require two more chains H,J of length four, each consisting of T and two members of F ∪ G, meeting precisely in T. Put

    L = 1/a,   M = 1/(2c),   D = 1/b − 1/a.

Assign L to each of F,G, M to each triple and D to each of H,J. All multipliers are positive. The quadratic equation for a gives M+2D=L and 2(L+M+D)=12. The coefficients on the four indices of F ∪ G in H or J are L+D=1/b. The other four indices in F ∪ G get L=1/a. Both in T get M+2D=1/a, and both in U get 2M=1/c. Therefore the twelve scaled sides have sum ≤12. AM–GM gives ∏s_i ≤ P, and equality forces the claimed multiset. The certificate is sufficient even if the geometry of some such permutations does not attain equality.

## 4. Exhaustion

The final checker visits every permutation in lexicographic order using std::next_permutation. It separately counts the full orbit of each minimum using the number of symmetries fixing it. It stops with an error on the first unresolved representative. A failed search for an early certificate only passes the representative to the next case.

| Case | Orbit representatives | All permutations |
| --- | ---: | ---: |
| 0 | 26,535,014 | 212,102,946 |
| 1 | 21,599,157 | 172,711,014 |
| 2 | 11,768,331 | 94,080,094 |
| 3 | 13,526 | 107,546 |
| All | 59,916,028 | 479,001,600 |

The chain search uses the longest increasing and decreasing subsequences ending at each position. For case 2 a dynamic program uses a decreasing integer score per occurrence count and packs a membership mask in the low 12 bits. Each selected chain is checked separately for monotonicity. For case 3 all four-element subsets are tested, followed by pairs and submasks. A point belongs to a set precisely when its bit is set.

The C++ checker uses only integers. At most 60 chains of length at most five are selected in case 2. Thus at most 300 total occurrences can enter a product. Any partial product with j positive factors is at most (300/j)^j ≤ 25¹² for 1≤j≤12. Zero factors are harmless. The threshold recurrence keeps the quotient and remainder of 6830674 k^j divided by 12¹². The largest quotient is below 1.7×10¹⁵ and the product of a remainder and k is below 5.36×10¹⁴. Both fit uint64_t. The packed score is below 12×30001×4096, fitting a signed 32-bit integer. The 495-entry list accommodates all twelve-choose-four subsets.

## 5. Reproduction

Run both checks. No network or external packages are needed.

    python -B exact.py
    c++ -std=c++17 -O3 verify.cpp -o verify
    ./verify

On Windows from a Visual Studio x64 developer command prompt:

    python -B exact.py
    cl /std:c++17 /O2 /EHsc verify.cpp
    verify.exe

The Python check confirms the construction, all 66 pair separations, the absence of a first cut, the exact weights and strict thresholds. The C++ check confirms completeness of the combinatorial upper bound. The browser diagram is explanatory. It does not run the full permutation enumeration.

## 6. Exact count of order constraints admitting equality

Of the 107,546 cases reaching the sharp bound, **102,258** admit the optimal side product, in **12,865** symmetry orbits. The other 5,288 fail at least one further chain inequality. This counts abstract permutation constraint systems, not distinct geometric placements. Different systems can produce the same geometry. Continuous slack can also yield multiple placements for a single system.

Run the supplemental checks in the directory containing sharp.txt:

    c++ -std=c++17 -O3 residual.cpp -o residual
    ./residual
    python -B orders.py sharp.txt

For MSVC compile residual.cpp alone with the same flags as verify.cpp. The first field of each line encodes the permutation in base twelve with a and b for 10 and 11. The next five fields are bit masks F,G,T,H,J. residual.cpp checks distinctness, minimality under the eight symmetries and membership in case 3 by calling the same classifier as the exhaustive checker. The cardinality thus verifies completeness. The Python test validates every supplied six-chain certificate and checks equality feasibility independently.

The equality conditions of that certificate fix each of the twelve lengths. For a prescribed order place square i immediately to the right of every earlier square of smaller rank and above every earlier square of larger rank, choosing the smallest coordinates meeting those inequalities. The right edge is the largest sum of an increasing chain ending at i. The top edge is the analogous decreasing chain maximum. These recurrences prove by induction that the constraints are feasible exactly when all these maxima are ≤1. Every pair is separated along one of the two axes. This assigns a packing to a constraint system without requiring that sorting the resulting centers produce the same system.

To do this with small integers orders.py encodes a,b,c by 565741454, 434258546, 717129273 on a scale of 2000000000. The program first tests the sign of each possible chain sum minus one against exact arithmetic in Q(√13). All (6+1)(4+1)(2+1) count triples are checked, including exact ties. The numerical encoding is used only for these comparisons. The feasible orbits have sizes 8, 4 and 2 with multiplicities 12703, 155 and 7 respectively.

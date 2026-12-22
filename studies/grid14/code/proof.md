# Fourteen squares and the geometry of a missing tile

20 December 2026, KST. Computer-assisted proof. Independent peer review and priority are not claimed.

**Question.** Maximize the product of side lengths of n interior-disjoint squares inside the unit square. We impose axis-parallel sides. [Math Magic, December 2019](https://erich-friedman.github.io/mathmagic/1219.html) gives constructions for this problem, including 2⁹/3²³ for n=14 and 1/2³⁰ for n=15. We prove both values under the stated restriction and determine all maximizers. The n=16 upper bound holds even with rotations by AM–GM on areas.

**Results.** For 14 there are exactly two optimal arrangements up to the eight symmetries of the container. In each, five sides equal 1/3 and nine equal 2/9. For m²−1, m≥2, every maximizer consists of m−1 intact rows of m unit-grid squares and one row containing m−1 squares with arbitrary horizontal gaps, or its transpose. The maximum product is m^(1−m²). Section 6 also treats a family of two-size tilings for arbitrary k≥3. No optimality for that whole family is asserted.

## 1. Sum estimate

We use the lattice argument of Baek, Koizumi and Ueoro, [A note on the Erdős conjecture about square packing](https://arxiv.org/abs/2411.07274), Theorem 1.1 and the lattice proof of Theorem 2.1. Their sum theorem directly gives the estimates below. Here is the short argument for the needed cases.

Scale the box by an integer h and take all squares half-open. Write S for the original sum of side lengths. The expected number of vertical unit-spaced lines meeting the scaled squares, counted separately for each square, is hS for a uniform shift. A horizontal shift gives the same expectation. Choose the two shifts separately so each count is at least ceil(hS). If square i meets uᵢ vertical and vᵢ horizontal lines, each is either the floor or ceiling of its scaled side. Hence (uᵢ−1)(vᵢ−1)≥0. At most h² intersection points belong to squares. Consequently

    h² ≥ ∑uᵢvᵢ ≥ ∑(uᵢ+vᵢ−1) ≥ 2 ceil(hS)−n.

For n=14 take h=3 to get S≤11/3. For n=m²−1 take h=m to get S≤(m²−1)/m.

## 2. Fourteen squares, long chains

Order centers by x+y and write their ranks by x−y as a permutation. Break ties arbitrarily in each order. In an increasing subsequence the horizontal displacement between consecutive centers dominates the absolute vertical displacement. Non-overlap forces horizontal separation by at least half the sum of their sides. Thus their horizontal projections have disjoint interiors. In a decreasing subsequence the analogous vertical separation holds. Either kind of subsequence, called a chain, has sum of sides at most 1.

Take a chain X of length five, reversing the rank order if necessary to make it increasing. The following alternatives suffice. When a weight A multiplies the sum estimate, B multiplies the X constraint and C multiplies each of r extra chain constraints, let wᵢ be the resulting coefficient of side i. AM–GM gives

    P ≤ ((11A/3+B+rC)/14)^14 / ∏wᵢ.

| Extra constraints | A | B | C | Coefficients with multiplicities | Bound / target, rounded |
|---|---:|---:|---:|---|---:|
| One disjoint four-chain |3|2|1|5×5, 4×4, 5×3|0.945851|
| Five-chain sharing two indices with X |2|1|1|2×4, 6×3, 6×2|0.843750|
| Five-chain sharing four indices with X |10|3|3|4×16, 2×13, 8×10|0.989924|
| Two disjoint four-chains each meeting X once |12|7|3|2×22, 3×19, 6×15, 3×12|0.967781|

Here multiplicity precedes coefficient. check.py compares each rational expression strictly with 512/3²³.

To prove completeness, assume the first three alternatives fail. The other nine points have no four-chain. Group them by the length of the longest increasing subsequence ending there. Each group is decreasing, hence the three groups have size three each. By the analogous grouping with directions exchanged, every point is on an increasing triple. In particular every member of group one starts an increasing triple and every member of group three ends one.

Let X₂ and X₄ be the second and fourth members of X. Any group-one member comparable in increasing order with X₂ would either precede X₂, forming a five-chain with the last four members of X, or follow X₂, forming a five-chain with the first two members of X and the triple it starts. Both are excluded. Thus X₂ forms a decreasing four-chain with group one. Reversing both orders gives the corresponding result for X₄ and group three. This is precisely the last alternative. Longer chains are covered by choosing any five members.

## 3. Fourteen squares, all remaining orders

short.cpp inserts a new last element with every possible relative rank, raising previous ranks at least that large. Deleting the last element gives a unique parent. Longest increasing and decreasing lengths ending at old elements do not change. A new length-five chain prunes the entire prefix at depth j, accounting for 14!/j! full orders. Of 87,178,291,200 orders, 288,576,288 avoid such a chain. Complementing ranks, reversing positions, and transposing the permutation diagram preserve all chains up to relabelling. The program checks each lexicographic orbit minimum, computing orbit sizes from the stabilizers and checking their sum.

For nonnegative integer weights on chains of total weight K let cᵢ count incidences with multiplicity. Then ∑cᵢsᵢ≤K. Positive counts give P ≤ (K/14)^14/∏cᵢ. The computation uses three kinds of evidence.

1. base.h repeatedly chooses a monotone chain and checks it directly. Stop after K≤28 chains when the integer product of counts reaches ceil((K/14)^14 × 3²³/512). The 28 thresholds are checked independently by check.py. Only K=28 can give equality. In that case sᵢ=2/cᵢ, cᵢ≤28, ∑cᵢ≤112 and ∑4/cᵢ²≤1. The Python divisor recursion tests every nondecreasing factorization consistent with these conditions. It prunes using the lower bound from the smallest allowed factor and the AM–GM upper bound from the remaining sum. Only five sixes and nine nines survive.
2. dual.h uses a floating-point simplex search to suggest integer weights. A suggestion is accepted only after verifying monotonicity of each chain used, total weight 28d, five counts 6d and nine counts 9d for a positive integer d. Consequently the product bound is exact without relying on numerical tolerances. It forces the same lengths at equality.
3. ref.h starts with W copies of each singleton and moves weights between verified chains. It preserves total weight 14W. Starting from 16 and multiplying by cᵢ/W, rounding down after each step, yields a lower bound on 16∏(cᵢ/W). Reaching 16×183873397 is strictly sufficient. The fallback paths are also checked, although they were unused in the reported run.

| First successful test | Representatives |
|---|---:|
| At most 28 chains | 34,731,577 |
| Integer certificate found by simplex | 1,302,184 |
| Exchanged weights | 49,181 |
| Total | 36,082,942 |
| Unresolved | 0 |

The short-order count and sum of orbit sizes are checked by the executable. Different search paths on other platforms may change intermediate counts. A nonzero exit code invalidates the run. All accepting tests use integers. A product of j positive counts at stage one is bounded by (112/j)^j≤8^14. Scores are bounded by 4×24001×16384<2³¹. The path array contains at most C(14,3)+C(14,4)=1365 distinct monotone subsets of sizes three and four. At most 14 weights enter the final simplex certificate, each ≤10×16384. The exchange stages have ∑cᵢ/W≤56. Their intermediate products before division are ≤16×4^14×1024. These products fit uint64_t. Score and exchange decisions need not optimize anything to be valid.

## 4. Equality for fourteen

Scale by nine. Five squares of side 3 and nine of side 2 have total area 81. There can be no open gap. A generic horizontal line through any tile's interior meets a sequence of integer widths from the left boundary, so the tile's horizontal position is integral. The vertical argument is identical. In check.py the first unused cell in row order must be the upper-left corner of a remaining square. Trying both sizes there until the board is covered gives all twelve tilings. Direct comparison with section 6 verifies the two symmetry types. Their products are 3⁵ 2⁹/9¹⁴=512/3²³. Thus the bound is attained.

## 5. One missing square

For n=m²−1 the sum estimate and AM–GM show that the maximum is m^(1−m²), attained exactly when all sides are 1/m. Scale by m and assign each lower-left corner to the cell given by its two floor coordinates. There are m possible indices in each direction, including the singleton m−1 at the endpoint. Two corners in the same cell cause overlapping interiors. Hence exactly one cell is missing.

In any full row of cells, the y differences are strictly less than one. The m horizontal projections must therefore be disjoint in their interiors and fill the width. All x coordinates in that row are their integer indices. Full columns similarly force integer y coordinates. Only the row and column through the missing cell can move, and then only along those lines.

In the exceptional row, squares to the right of the missing cell are fixed in x by the right boundary and successive separation. On the left their fractional offsets are nondecreasing toward the gap. Any positive offset forces the immediate left neighbor into the missing cell. The analogous statement holds for an upward shift from below in the exceptional column. Both positive shifts together would create overlap inside the missing cell. Thus only a row or only a column may slide. Conversely arbitrary nonnegative gaps summing to one in a single deficient row or column work. This classification includes the fully aligned positions.

For n=m², AM–GM on squared lengths gives m^(−m²) even without the parallelism restriction. A grid attains it.

## 6. A general tiling classification

Fix k≥3. Tile a square of side k² by 2k−1 squares of side k and k² squares of side k−1, all parallel. Call them large and small. There are exactly 4k positions when identical pieces are unlabelled, or ⌊k/2⌋+1 up to rotation and reflection.

Along any horizontal line avoiding edges the counts satisfy ku+(k−1)v=k². Thus u is 1 modulo k−1 and lies between 0 and k. Either all k tiles are large or there is one large tile and k small ones. The total height of the all-large rows is k, by integrating the large cross-sectional width. The same holds for columns.

Each mixed row has a single large segment of length k. It must cover every all-large column away from the edges, whose total width is already k. Thus the all-large columns form a single band, starting at x=i(k−1) for some integer 0≤i≤k. Similarly there is a horizontal band starting at y=j(k−1). Their union is the large-tile region.

If 0<i<k, the vertical band is not aligned to a multiple of k. In an all-large row the large squares start at multiples of k. Every such square extends at least partly outside the vertical band. Its height must therefore exactly span the horizontal band. Hence that entire row of k squares is fixed. The parts of the vertical band above and below it have heights divisible by k, so k divides j(k−1) and j is 0 or k. Exchanging directions proves that (i,j) is on the boundary of the integer grid [0,k]².

Conversely each boundary pair determines a tiling. When j is an endpoint, place a full large row at that edge, fill the remaining vertical band with large squares, and tile the two remaining rectangles with small squares. The full row is forced: at the edge all its squares must start flush. All remaining regions then have unique regular grids. Transpose for a vertical edge. This gives 4k pairs, whose distances along the edge to the nearest corner classify the orbits. For k=3 these distances are 0 and 1. For k=4 this also classifies the two-size tilings of the published 23-square construction, without proving the unrestricted 23-square product optimum.

## 7. Reproduction

Run from the extracted directory. No network access or external package is required.

    python -B check.py
    c++ -O3 -std=c++17 short.cpp -o verify
    ./verify

On a Visual Studio x64 developer command line use the following after Python.

    cl /O2 /fp:precise /EHsc /std:c++17 short.cpp
    short.exe

The original summary on standard error is in results.txt. The browser shows the constructions and checks their coordinates. It does not repeat the permutation enumeration.

# Six larger products and the optimum for thirteen axis-parallel squares

20 December 2026 KST. Computer-assisted result. No external review or priority claim.

Erich Friedman's [December 2019 Math Magic](https://erich-friedman.github.io/mathmagic/1219.html) asks how to maximize the product of side lengths when n squares fit inside a square of side 1. The comparison uses the exact expressions under “Squares in Squares”, last updated 14 December 2026, viewed 20 December KST. Boundary contacts are allowed, interior overlaps are forbidden.

| n | Published comparison | Verified increase, rounded | Status |
|---|---|---|---|
|13|1 / 2²⁵|2.509834%|Maximum for axis-parallel squares proved below|
|19|2¹² / (5¹⁹ 3⁶)|6.194879%|Lower bound|
|21|1 / (3⁹ 2³³)|2.410446%|Lower bound|
|22|2 / 5²²|4.152621%|Lower bound|
|28|5¹² / (3²⁸ 2⁵²)|4.461601%|Lower bound|
|30|2⁹ / (5³⁰ 3⁹)|8.743585%|Lower bound|

The strict comparisons use rational points, including the n=13 row. The optimum for n=13 uses an algebraic parameter. All six examples give lower bounds if arbitrary rotations are allowed. There is no unrestricted upper bound here. No claim is made about other unpublished or published constructions.

## 1. A family of interlocking packings

Take integers m ≥ 3 and 2 ≤ h ≤ m−1. Put i=m+1−h and k=h−1. For a between 1/(m+1) and 1/m, put

    b=(1−ia)/h,   c=(1−ka)/i.

Along the top, place one row of i squares of side a and h squares of side b, aligned to the top edge. At the bottom use h−1 such rows, stacking each column flush from the bottom. The left and right stacks have different heights. Fit a grid of i columns and i−1 rows of c on the left, starting a below the top. At the right, fit k columns and i rows of a, starting b below the top.

Indeed b ≤ a, ka ≤ hb, ia+hb=1 and ic+ka=1. The vertical clearance on the left follows from ha+(i−1)c ≤ 1, a linear inequality true at both endpoints. On the right ia=1−hb. Where the central left grid reaches underneath the right stack of shorter b squares, the same clearance suffices. Thus

    n=m²+2h−1,   P=a^((2h−1)i) b^(h²) c^(i(i−1)).

The logarithmic derivative divided by i is

    (2h−1)/a − h/b − (i−1)k/(1−ka).

At a=1/(m+1) this is 2(m+1)k/(i+1)>0. Hence there is a strict improvement over that endpoint for every pair in this infinite family. The stated endpoint need not be anyone's previous record. For 19,21,28,30 use (m,h)=(4,2),(4,3),(5,2),(5,3). For 22 use a variant with one a and four b per row, three rows in total, b=(1−a)/4. The left opening holds one c=1−3a and the right holds three columns of two d=(1−3b)/2. Take 1/5 ≤ a ≤ 1/4. Then 3d ≤ 4b and c+3d ≤ 1.

For each case data.json records exact integer coordinates and a common denominator. Each square has the form [x,y,side,class]. The origin is at the upper left. The sample is a rational witness with no dependence on a numerical optimizer. check.py also certifies a common separating direction for every pair at the two ends of each interval. All coordinates and sides are affine, so this proves feasibility throughout the intervals.

## 2. Thirteen squares

Use the following six positive lengths on 0.244 ≤ t ≤ 0.25.

    A=5/2−9t, B=3t−1/2, C=1/2−t, D=10t−2, E=t, F=3/2−5t.

Place the following rectangular grids. The first pair gives the upper-left corner.

    (0,0)    1×1 of A       (A,0)     3×1 of B
    (0,A)    2×1 of C       (0,A+C)   1×1 of D
    (2C,B)   2×2 of E       (D,B+2E)  2×1 of F

At t=1/4 this is a 4×4 grid with a 2×2 corner replaced by one large square. It has the published product. The maximum over this interval is

    P* = A B³ C² D E⁴ F²,

evaluated at the unique zero of

    −9/A + 9/B − 2/C + 10/D + 4/E − 10/F = 0.

This is the logarithmic derivative. It decreases strictly as a sum of terms with derivatives −multiplicity × (slope/side)². The root lies in (0.24579197756129, 0.24579197756130). Exact endpoint signs, coefficient positivity below, and the strict inequality P* > 1/32735000 follow by rational arithmetic in check.py. Feasibility follows by the affine separation check above.

## 3. Universal upper bound for thirteen axis-parallel squares

Sort centers by x+y, breaking ties arbitrarily, then assign ranks by x−y, breaking ties consistently within that ordering. In any increasing subsequence of the resulting permutation, consecutive centers satisfy Δx ≥ |Δy|, and therefore Δx is at least half the sum of the side lengths. This follows from non-overlap and parallel sides. Their horizontal projections have disjoint interiors. Decreasing subsequences give the same conclusion vertically. Call either type of subsequence a chain. For every chain the sum of sides is at most one. All sides together satisfy ∑s² ≤ 1. Positive sides suffice for a maximizer.

### Long chains

Fix any five-chain X. Give the five positions in X temporary integer sizes 2 and the other eight positions sizes 3. There must be a chain with sum greater than 10 in these temporary sizes. Otherwise place the squares in permutation order at integer coordinates. Set the left edge of each square to the maximum right edge of earlier squares of smaller rank, or zero if none. Set the bottom edge to the maximum top edge of earlier squares of larger rank, or zero if none. Every pair is separated. The right and top edges equal the maximum increasing and decreasing chain sums ending at that position, by induction. This would put eight 3×3 squares and five 2×2 squares in a 10×10 grid.

The latter integer packing is impossible. grid.py lists all 64 placements of a 3×3 square and all 81 placements of a 2×2 square by their lower corners. It enumerates compatible subsets in increasing order of the placement index using exact 100-bit cell masks. All 37,760 placements of eight 3×3 squares leave fewer than five mutually disjoint 2×2 placements. This argument applies only to the auxiliary integer sizes. It does not round the original sides.

A chain of sum greater than 10 contains a subchain Y with (a,b) among (0,4),(1,3),(3,2),(4,1), where a counts indices in X and b those outside it. Indeed consider b≥4, b=3, b=2, and b=1 respectively. Now return to the original sides. For the four classes (both, X only, Y only, neither) let v be the trial lengths in grid.py and L,M,N positive rational weights. The identity ∑(s−v)²≥0 and the area bound give ∑vs≤(1+∑v²)/2. Add the two chain inequalities with weights L,M to this bound with weight N. Thus

    wᵢ=L 1[i∈X]+M 1[i∈Y]+N vᵢ,
    ∑wᵢsᵢ ≤ K=L+M+N(1+∑vᵢ²)/2.

AM–GM now gives ∏sᵢ≤(K/13)¹³/∏wᵢ. The four rational checks in grid.py all give strictly less than 1/32735000. This proves the assertion even when there is a chain longer than five.

### Integer certificates

For chains with nonnegative integer weights of sum K, let vᵢ be the total weight on chains containing position i. Then ∑vᵢsᵢ ≤ K. Positive vᵢ give

    ∏sᵢ ≤ (K/13)¹³ / ∏vᵢ.

The first search adds up to 60 chains, stopping if ∏vᵢ ≥ ceil(33120000(K/13)¹³). The other searches start with W copies of each singleton, moving weight between actual chains, so K=13W. They stop if ∏(vᵢ/W) ≥ 32735000, checked by rounding down after each multiplication on an initial scale of 32. Every successful test is strict against P*. The heuristics only choose the chains. The program checks monotonicity of every chain as it is introduced.

### Sharp certificate

Here A through F denote classes of indices with multiplicities 1,3,2,1,4,2 and the corresponding target lengths at the root. The code verifies the following chains.

* One ABBB chain.
* Two ACD chains, one per C.
* Two CCEE chains, each containing both Cs and a complementary pair of Es.
* One DFF chain.
* Six BEEF chains, allowing repetition, with every B present twice, every E and every F three times.

Each indicated target sum is one. Define

    L=3/B+2/D−2/A−2/F,  M=(1/A−L)/2,  R=1/B−L,
    H=(1/C−M)/2,      T=1/D−2M.

All five are positive throughout the root bracket by direct interval bounds. Assign weights L, M, H, T, R/2 respectively to each listed chain in the five groups. The total coefficients at A,B,C,D,F are L+2M, L+R, M+2H, 2M+T, T+3R/2. Each equals the corresponding reciprocal. The E coefficient H+3R/2 equals 1/E as well. To see this, differentiate the five affine chain identities with the weights frozen at the root. The sum of the resulting weighted derivatives vanishes. The logarithmic derivative vanishes there too. Subtracting leaves only four copies of the E discrepancy since E'=1. Thus ∑sᵢ/targetᵢ≤13, proving the sharp AM–GM bound. Equality forces the target multiset.

## 4. Enumeration and safety of integer arithmetic

verify.cpp generates each relative order by appending a new item of rank 0 through the previous length, raising all previous ranks at least that large. Each child has a unique parent. Only chains ending at that new item can extend either maximum. Once a length-five chain is formed, all completions are counted using 13!/k! for prefix length k and covered by the long-chain argument. The code checks 13! in total. Among the remaining orders it tests only lexicographic minima under inversion, reversal and rank complementation. These eight plot symmetries preserve the chain family up to relabelling, and orbit sizes are obtained from stabilizers. The sum of orbit sizes is checked.

| Certificate | Representatives | Permutations |
|---|---:|---:|
| Integer, added chains | 11,863,601 | 94,878,232 |
| Integer, rearranged weights | 254,491 | 2,035,176 |
| Sharp | 29,522 | 236,176 |
| Integer, refined weights | 3,008 | 24,064 |
| No chain of five | 12,150,622 | 97,173,648 |

A sharp certificate is an upper bound. Its occurrence is not an assertion that every corresponding order realizes equality. The construction already attains equality.

For the first integer search K≤60 and the total count is ≤240. A nonzero partial product of j counts is ≤(240/j)^j≤(240/13)^13<2⁶⁴. Long division uses 13¹³=302875106592253, and a remainder times 60 is below 2⁶⁴. A score including the low 13-bit mask is bounded by 4×30001×8192<2³¹. For both exchange searches the sum of normalized counts is ≤52. Every normalized partial product is ≤4¹³ by AM–GM and monotonicity of (52/j)^j on j=1,…,13. Even before division the running value is bounded by 32×4¹³×1024. All exchange scores use unsigned 64-bit masks with integer local terms ≤10⁸, including at most four terms per chain and eight per difference. The priority scores and rounding are irrelevant to validity. Only a successful certificate ends the search. A failure to certify any representative aborts the check.

## 5. Reproduce

In a fresh extracted directory run the commands below. Python writes data.json. The HTML uses that same data embedded offline and includes a separate BigInt geometry checker. It does not enumerate all orders.

    python -B grid.py
    python -B check.py
    c++ -O3 -std=c++17 verify.cpp -o verify
    ./verify

Or in an x64 Visual Studio developer prompt run these two lines after both Python checks.

    cl /O2 /EHsc /std:c++17 verify.cpp
    verify.exe

The expected C++ result is in results.txt. No packages, floating-point optimization, or network calls are needed to check the theorem.

## 6. Classification of all maximizing geometries

**Theorem.** Up to rotations and reflections of the unit square, exactly two axis-parallel packings attain P*. One is given in section 2. For the other keep A and B fixed, put D above the pair of Cs, and put the pair of Fs above the four Es. This replaces the upper-left corners for D, C, F and E by (0,A), (0,A+D), (D,B) and (2C,B+F), respectively.

Here is the additional verification. Run the following commands in the same directory. On Windows compile witness.cpp with the same cl flags and use cmd for standard input redirection.

    c++ -O3 -std=c++17 witness.cpp -o witness
    ./witness < candid.txt > witness.txt
    python -B orbits.py
    python -B shapes.py

The supplied witness.txt is also ready for both Python checks. candid.txt gives the base-13 permutation and its orbit size. witness.cpp checks orbit minimality, verifies failure of both earlier integer tests, and emits explicit sharp chains. Each row after the permutation gives six bit masks for the EEF portions of the six BEEF chains in order of the B index, two per B. The remaining seven masks give A through F and the first pair of Es for CCEE. Bit 0 denotes the first position. orbits.py independently checks all chains, multiplicities, orbit minima, uniqueness and absence of a length-five chain. Together with the exact count of sharp representatives from verify.cpp, this covers every possible equality case.

For each tight permutation the lengths in its certificate are forced by equality in AM–GM. The least possible left and top coordinates are longest sums of earlier increasing and decreasing chains before each square. As in the integer grid argument, placing squares at those coordinates meets every constraint whenever they fit. For any pair the sum in the direction of the chosen separation is exactly the corresponding order constraint. Thus a feasible order gives a packing. Conversely, any packing inducing the order satisfies those same inequalities. An infeasible order cannot realize equality.

For these computations a chain sum is affine in t. Every possible subset sum is compared with 1 at both ends of the rational root bracket. Its sign relative to 1 agrees at both, so all those tests are exact at the root, including ties. Of the 29,522 representatives, 262 are infeasible. The 29,260 feasible representatives all have orbit size eight. There are 234,080 feasible order systems.

For every feasible order, apply the same recurrence from the opposite corner using reversed positions and complemented ranks. This gives coordinate upper bounds. In all 29,260 cases every upper bound equals the corresponding lower bound. Thus the coordinates are forced. Reversing either plot axis or interchanging plot axes acts by a symmetry of the container on these constraints. Normalize each coordinate list by taking the lexicographically least of all eight geometric images, ignoring the order of squares. shapes.py verifies that all subset sums and their complements have unchanged relative order across the bracket. Hence normalization, equality, and rigidity comparisons are exact at t. The resulting set has size two and is checked against both explicit layouts above. This classification counts geometric arrangements, not relabellings of congruent squares.

# A jump from flexible to rigid square packings

20 December 2026, KST. Self-contained proof for parallel squares. No assertion of publication, priority or independent peer review.

## Theorem

Let m≥2 be an integer. Fit n squares of positive sides in a unit square with disjoint interiors, **all sides parallel to the container**. Maximize P, the product of their sides. Treat tiles as unlabelled. Keep the box and its axes fixed unless otherwise stated.

| n | maximum P | connected components of the maximizing configurations | components modulo box symmetries |
|---|---|---|---|
| m²+1 | (1/m)^(m²−m) (1/(m+1))^(m+1) | 2m, each a convex polytope of dimension n in its natural coordinates | ceil(m/2) |
| m²+2 | [m/(m²−1)]^((m−1)²) [1/(m+1)]^(2m+1) | 4(m−1), each a single point | ceil(m/2) |

The same maximizers give the best geometric mean. Section 6 extends this to a range of other means. Section 7 counts every optimal grid placement, including the vertices of the flexible families.

[Erich Friedman, Math Magic, December 2019](https://erich-friedman.github.io/mathmagic/1219.html) asks the packing question. Its formulas for 5, 6, 10, 11, 17, 18, 26 and 27 agree with these values. The restriction on rotations matters. We do not infer optimality among arbitrarily rotated squares.

## 1. A bound on each side from the loss in the sum

Use an integer box side H and write sᵢ for the rescaled sides, S=∑sᵢ. Use half-open squares, including left and bottom edges. Let uᵢ count vertical lines at integers plus x meeting square i, and vᵢ horizontal lines at integers plus y. Write U=∑uᵢ and V=∑vᵢ. The two shifts in [0,1) can be chosen independently. Both expected totals are S, since integrating the line counts gives the interval length.

Both counts for a tile belong to {floor(sᵢ),ceil(sᵢ)}, hence (uᵢ−1)(vᵢ−1)≥0. No lattice point is counted twice. Thus

    U + V + ∑ (uᵢ−1)(vᵢ−1) = n + ∑uᵢvᵢ ≤ n + H².

Maximizing U and V separately gives 2 ceil(S) ≤ n+H². This is the lattice method for side sums from [Baek, Koizumi and Ueoro, A note on the Erdős conjecture about square packing](https://arxiv.org/abs/2411.07274).

Here is the refinement used below. Suppose n+H²=2K is even. Put Δ=K−S. Then

    sᵢ ≥ 1−Δ  for every i.

It suffices to consider Δ<1 and sᵢ<1. Both maxima are at least K by integrality and at most K by the joint bound, so both equal K. No pair of maximizing shifts can miss tile i in both coordinates. That would contribute 1 to the nonnegative sum above. Consequently in at least one direction every shift missing tile i has total at most K−1. The set of missing shifts in that direction has measure 1−sᵢ. Integrate the loss from K to obtain Δ≥1−sᵢ.

## 2. Two chains

Order the centers by increasing x+y. List their ranks by increasing x−y in that order. Break any ties consistently within each ordering. An increasing subsequence has successive horizontal displacements dominating the absolute vertical displacements. Interior disjointness forces separation horizontally by at least half the sum of the two sides. A decreasing subsequence has the corresponding vertical property. Thus a monotone subsequence, called a chain here, has total side length at most H.

With more than m² tiles there is a chain of length h=m+1. Otherwise the pair of longest increasing and decreasing lengths ending at each position would distinguish all positions with only m² pairs, since one coordinate increases for each ordered pair of positions.

For m²+2 tiles one of the following holds.

1. There is a chain of length h+1.
2. There are two chains of length h with at most one common tile.

Indeed, assume the longest length is h. If both directions attain h, take one of each. Otherwise reverse the values if necessary so all longest chains increase. Deleting any one tile still leaves more than m², so no tile belongs to all longest chains.

For completeness, put each position on a longest chain in its layer r, its index along that chain. This is well defined since its longest increasing prefix ending there has length r, or else a longer chain would result. In a layer, values decrease with position. Take the earliest position in each layer. They increase in position because each next one has some predecessor. They also increase in value because each earlier one has some successor in the next layer and the earliest member there has the largest value. The latest positions likewise increase in position by using successors, and in value by using predecessors. No layer is a singleton, so these two chains are disjoint.

## 3. One addition

Use H=m. Then S≤m² by Section 1 and integrality. Take a chain of m+1 tiles. Give it target sides tᵢ=e=m/(m+1), and give the rest target 1. Then

    ∑ sᵢ/tᵢ = S + (sum on the chain)/m ≤ m²+1 = n.

AM–GM gives ∏sᵢ≤∏tᵢ with equality precisely at the targets. A row of m+1 small tiles and m−1 full rows of m unit tiles attain them.

### All flexible maximizers

Transpose if necessary to make the chain horizontal. Its projected intervals of length e exactly fill [0,m]. Almost every vertical cut therefore crosses one small tile and at most m−1 unit tiles. The latter count integrates to m(m−1), so it equals m−1 almost everywhere. Unit tiles consequently form m columns with left coordinates 0,...,m−1. Indeed the m−1 tiles starting at zero fill the count to abscissa 1, forcing all replacements to start at 1, and so on.

Column i (0≤i<m) meets small tiles i and i+1 in positive projected widths, numbering small tiles from 0. Both small vertical intervals lie in the gaps of the same stack of m−1 unit tiles. The gaps total 1. Since 2e>1 they must use the same gap. If there are j units below, the gap lies in [j,j+1]. A small tile shared by adjacent columns needs the same j in both, hence j is constant.

Put d=1−e. The complete coordinates are as follows, with the origin at bottom left.

* Small tile i starts at (ie,j+aᵢ), with 0≤aᵢ≤d.
* The m−1 unit tiles of column i start at (i,r+bᵢᵣ) for 0≤r<j and (i,r+e+bᵢᵣ) for j≤r≤m−2.
* The b values lie in [0,d] and are nondecreasing down the index list (increasing height). Every lower b is ≤min(aᵢ,aᵢ₊₁), every upper b is ≥max(aᵢ,aᵢ₊₁).

These inequalities are necessary by the consecutive gaps and sufficient by inspection of the projections. Strict choices exist by taking lower b values near 0, a near d/2 and upper b near d. The n offsets have full dimension. Each such polytope is compact and connected. They are pairwise disjoint because the small tiles have overlapping vertical projections in a single band, distinguishing the orientation and j. The ordered coordinates recover an unlabelled placement continuously and uniquely on each polytope. Finitely many disjoint compact images give exactly 2m components. Reflection identifies j with m−1−j and transposition interchanges the orientations.

## 4. Two additions

Use H=h=m+1. Now n+h²=2K+1 with K=m²+m+1. The first bound of Section 1 gives S≤K. Put Δ=K−S. There is a particularly short way to control a shared tile z. **Delete it.** The surviving m²+1 tiles have sum at most mh in this box by Section 3. So

    S−s_z ≤ mh = K−1,   hence s_z ≥ 1−Δ.

For a second derivation, the parity here is odd, so change scale for the individual bound. In a second box of side m we have n+m²=2(m²+1). Its deficit is

    Δ′ = m²+1 − (m/h)S = (1+mΔ)/h.

The even case of Section 1 therefore gives (m/h)sᵢ ≥ 1−Δ′ = (m/h)(1−Δ). Returning to the h-box we obtain sᵢ ≥ 1−Δ.

We can select p=2h−1 tiles of total T≤p+Δ.

* For a chain of h+1 tiles take them all (sum X≤h), plus the m−1 shortest of the remaining m(m−1). Their combined sum is ≤X+(K−X)/m ≤ h+m=p.
* For disjoint h-chains take the p shortest in their union. Their average is at most 1.
* For h-chains meeting at z take the union. Section 1 gives T≤2h−s_z≤2h−1+Δ.

Set target tᵢ=1 on the selection and b=m/(m−1) on the other (m−1)² tiles. Then

    ∑ sᵢ/tᵢ = ((m−1)S + T)/m ≤ n − (m−2)Δ/m ≤ n.

AM–GM again gives the desired product. Equality forces each sᵢ=tᵢ even when m=2. Their areas sum to h². One row and one column of small squares around an (m−1) by (m−1) block of large squares attain the bound. Rescale to the unit box for the theorem.

## 5. All rigid maximizers

Multiply lengths in Section 4 by a=m−1. The box side becomes L=m²−1=ma+a, large sides m, small sides a. Full area forces tiling. A horizontal cut away from all tile boundaries crosses U large and V small tiles, where mU+aV=L. Thus U is a multiple of a, either 0 or a, and correspondingly V=m+1 or 1. Integrating U over height gives ma², so the mixed cuts have total height ma. All-small cuts occupy total height a. Likewise all-small columns occupy total width a.

Every mixed horizontal cut has a single small tile of width a. It must cover all the all-small columns up to endpoints. Hence those columns form one band [im,im+a] for some integer 0≤i≤a, with the offset forced by the large tiles to its left. Similarly the horizontal band is [jm,jm+a]. The small tiles fill precisely the union of the bands. The remaining rectangles have unique grids of large tiles by filling successive boundary rows.

If 0<i<a, the vertical band starts off the a-grid as gcd(m,a)=1. In the horizontal band every generic cut is tiled by intervals starting at multiples of a. Every one extends outside the vertical band in positive width. Its tile is therefore confined vertically to the horizontal band, filling its height. The vertical band below it has length jm, necessarily divisible by a. Hence j=0 or a. Conversely when j is an endpoint, fill that whole horizontal band and fill the rest of the vertical band with a-tiles, which fits since ma is divisible by a. This is forced when i is interior. Transpose for the other orientation. When both indices are endpoints, each arm outside the intersection has transverse width a and length ma, forcing the tiling from its free end and leaving precisely one corner tile.

Thus every perimeter pair (i,j) on the integer square [0,a]² gives exactly one tiling and there are no others. There are 4a pairs. Modulo box symmetries the shorter distance to the nearest corner on an edge ranges from 0 to floor(a/2), giving ceil(m/2) classes.

## 6. A simultaneous result for means

For strictly concave increasing differentiable f on positive sides the tangent at each target gives an upper bound for ∑f(sᵢ). In Section 3 the two sums S and the chain sum are bounded by their target values. The respective weights f′(1) and f′(e)−f′(1) are nonnegative. Thus the classification works for all such f.

In Section 4 the weights of S and T are f′(b) and f′(1)−f′(b). The change from the target is bounded above by [f′(1)−2f′(b)]Δ, hence the same conclusion follows if f′(1)≤2f′(b). Strict concavity forces each target. This includes the power means of order r<1 with b^(1−r)≤2, using f(x)=x^r/r for r≠0 and log x for r=0. In particular, for m≥4 the harmonic mean and geometric mean have exactly the same maximizers in both families. All these means scale linearly with the box.

## 7. Counting placements on grids

In Section 3 subdivide the slack d into q≥1 equal steps. Equivalently impose the coordinate grid of mesh 1/[m(m+1)q] in the original box. For fixed j the count is

    1ᵀ M^m 1,    M_uv = C(min(u,v)+j,j) C(q−max(u,v)+m−1−j,m−1−j),

where 1 is the all-ones column of length q+1, u,v range from 0 to q and C is the binomial coefficient. For fixed adjacent small offsets u,v the two factors count weakly increasing integer lists below and above them by combinations with repetition. Multiply along the m columns, summing over the m+1 small offsets. Sum over j and double for both orientations.

At q=1 the matrix is [[m−j,1],[1,j+1]]. This counts exactly the vertices of that component. Indeed all feasible binary offsets are extreme points of the enclosing cube. Conversely any feasible real offset vector divided by d is the average over thresholds t in [0,1] of the binary vectors obtained by marking entries ≥t. Each preserves all order inequalities. A nonbinary vector is a nontrivial convex combination.

## Reproduction

Run python -B check.py in this directory with Python 3.10 or newer. This finite check supplements the general proof. It recomputes the public examples, the integer identities, small chain cases, transfer counts and small tilings without using the display code. The continuous upper bound and equality classification follow from the arguments above.

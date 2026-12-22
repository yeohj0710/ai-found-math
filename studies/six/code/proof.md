# Six disks with variable radii in a unit square

Computer-assisted result, 20 December 2026 KST. No priority claim or independent peer review.

[Erich Friedman, Math Magic, December 2019](https://erich-friedman.github.io/mathmagic/1219.html) lists a six-disk product of 5.23 × 10⁻⁵, credited to Changrui Yao. The extra digits below are consistent with truncation. No improvement over that underlying construction is asserted.

## Theorem

Among all packings in the unit square the product P of six radii has a unique maximizing configuration up to relabeling and square symmetries. Its precise specification is the root of the 34 equations in §4 inside the specified neighborhood. In the representative below, with rounded coordinates, its only reflection axis is x+y=1.

    i           x                y                r
    0    0.226879627957   0.226879627957   0.226879627957
    1    0.241668546381   0.758331453619   0.241668546381
    2    0.526531943377   0.473468056623   0.161189133075
    3    0.609844399953   0.161607740975   0.161607740975
    4    0.773120372043   0.773120372043   0.226879627957
    5    0.838392259025   0.390155600047   0.161607740975

The following integer is certified.

    floor(10^84 P) =
    52368629822085467841119500577307337795947739103131694551857178299078813540515768

For comparison, the optimal equal radius is √13/(12+2√13) ≈ 0.187680601147. See the six-circle entries of [Packomania](https://www.packomania.com/csq/) and [MathWorld](https://mathworld.wolfram.com/CirclePacking.html). In a square of side 6 place centers at (0,0), (0,4), (3,2), (3,6), (6,0), (6,4). The minimum distance is √13. Add outer margins of √13/2 and rescale to side 1. The variable-radius optimum improves the product by about 19.827% over the optimal equal-radius product. Equal-radius optimality is used only for comparison.

## 1. Covering all possible directions

Write z=(x₀,y₀,r₀,...,x₅,y₅,r₅). In the compact feasible set, r_i≥0, each center coordinate is between r_i and 1−r_i, and center distances are at least the corresponding radius sums. Shrinking each of the first 18 entries of ref.txt corresponding to a radius by 2×10⁻¹⁵ gives a feasible configuration with rational product L>0.00005236862982208. So every maximizer has strictly positive radii. Denote the original 18 entries by z₀ and the last 16 by μ₀, all read as exact decimals.

Order the disks by x coordinate and record the permutation p of y ranks. Break ties arbitrarily. Reversing the x order, complementing y ranks and transposing the coordinate axes generate the eight square symmetries. Enumeration reduces 720 orders to 115 representatives.

For each pair i<j put s=1 if p_i<p_j and −1 otherwise, X=x_j−x_i, Y=s(y_j−y_i). Both are nonnegative and X+Y>0. Restrict the direction t=Y/(X+Y) to [a,b]. Initially all 15 intervals are [0,1]. A split bisects one interval, including the midpoint in both children. The resulting boxes describe a covering of continuous packings.

The function h(t)=‖(1−t,t)‖₂ is convex. Round each endpoint value upward, then interpolate linearly. Write the result as A(1−t)+Bt. Every packing in the box satisfies

    AX+BY−r_i−r_j ≥ 0,
    −aX+(1−a)Y ≥ 0,
    bX−(1−b)Y ≥ 0.

The first inequality follows by multiplying the secant bound by X+Y. The last two are the sector restrictions. At each leaf multiply these inequalities by the respective nonnegative weights W,U,V provided for each pair. Collecting terms gives

    ∑ c_i r_i ≤ ∑ F_i · (x_i,y_i),       c_i = ∑ incident W.

Every coordinate of the vectors F_i sums to zero over i. Each term on the right is bounded above by the sum of the positive components of F_i minus ‖F_i‖₁ r_i. Thus with C_i=c_i+‖F_i‖₁ and 12g=∑‖F_i‖₁,

    ∑ C_i r_i ≤ 6g,        ∏ r_i ≤ H = g⁶ / ∏ C_i.

Here all C_i are checked positive. The product bound follows by AM–GM. The difference 6g−∑ C_i r_i is the sum of the nonnegative weighted slacks from all three inequalities and the weighted distances from the walls chosen by the signs of the force components.

The verifier check.py traverses 5,601 leaves to depth at most 150. In 5,396 leaves H<L, excluding every maximizer. The remaining 205 leaves have permutation 143052. No disk contact or symmetry is assumed in this search.

## 2. Localizing without assuming which circles touch

For a remaining leaf with product at least L let v_i=C_i r_i/g. Then ∑ v_i ≤ 6 and ∏ v_i ≥ L/H. With any one v held fixed the product is at most v((6−v)/5)⁵. This function rises to v=1 and decreases afterward on [0,6]. Both values at v=1±δ with δ=0.00004 are below L/H, as checked in every remaining leaf. Thus |v_i−1|<δ. Also (1−ε/6)⁶<L/H, with ε=10⁻⁹. So the total weighted slack is below εg.

Put R_i=g/C_i and concatenate center coordinates in a vector q of length 12. Now |r_i−R_i|≤δR_i. Each nonzero wall term of weight w=|F_ik| gives a strip for coordinate q_ik of half-width δR_i+εg/w centered at R_i or 1−R_i. Each pair inequality with weight w>0 likewise gives a strip for its linear expression in X,Y. For the first inequality the strip has center R_i+R_j and half-width δ(R_i+R_j)+εg/w. For either direction inequality the center is zero with half-width εg/w. Dropping terms with w/g<10⁻⁶ is safe.

Write these strips |M q−b|≤h componentwise. A different 12-row rational matrix T is supplied for each of the 205 leaves. For the seed center vector q₀ we have

    |q−q₀| ≤ |Tb−q₀| + |T| h + |TM−I| 1

componentwise, since coordinates are in [0,1]. This is true for any T of compatible size. The matrices were found by approximate weighted least squares, but the verifier needs only the displayed inequality. It uses their integer entries divided by 10¹⁰. The resulting maximum error over center coordinates and radii is less than 0.000124. We use the larger d=0.00013 from here onward.

## 3. All sixteen contacts are necessary

At any maximizer in this d-box minimize f=−∑log r_i. For a coordinate u adjacent to wall b∈{0,1} use the constraint (2b−1)(u−b)+r_i ≤ 0. Each pair constraint is half the squared radius sum minus half the squared center distance, also ≤0.

The only possibly active constraints, in the order used by the code, are these eight walls and eight pairs.

    (disk, coordinate, wall)
    (0,x,0) (0,y,0) (1,x,0) (1,y,1) (3,y,0) (4,x,1) (4,y,1) (5,x,1)
    (disk, disk)
    (0,2) (0,3) (1,2) (2,3) (2,4) (2,5) (3,5) (4,5)

For every omitted wall the initial margin exceeds 2d. For every omitted pair the initial distance exceeds the initial radius sum by more than 5d, enough since 2√2+2<5. Sector and order constraints were used only to cover configurations and impose no local restrictions here.

Let A(z) be the 18×16 matrix of the listed constraint gradients. Use infinity norms and their induced matrix norms. With A₀=A(z₀), the exact left inverse L₀=(A₀ᵀA₀)⁻¹A₀ᵀ has norm below 7. Each disk is incident to at most five pairs and each pair gradient entry changes by at most 2d. Therefore ‖A−A₀‖≤10d. Since 70d<1 the columns stay independent, as does every subset.

By the first-order multiplier condition, ∇f+Aμ=0, with nonnegative multipliers and zeros on inactive constraints. Indeed, by the inverse function theorem one may take the active constraint values as part of local coordinates. Free derivatives then vanish and derivatives with respect to active constraint values are nonpositive.

Let H₀ be the Hessian of f plus the listed constraints weighted by μ₀ at z₀. We verify ‖L₀ H₀‖<160 and the stationarity residual at the seed has norm below 10⁻¹⁴. Because r_i>0.16, the derivative of 1/r² has magnitude below 500. Expanding stationarity in z at fixed μ₀ gives remainder at most 250d², since all the other gradients are affine. The remaining multiplier term is A(z)(μ−μ₀). Apply L₀ to obtain

    ‖μ−μ₀‖ ≤ (7×10⁻¹⁴ + 160d + 7·250d²)/(1−70d) < 165d.

Every seed multiplier exceeds 0.56. All sixteen multipliers are positive, forcing every listed contact.

## 4. Unique root and digits

Let F(z,μ) consist of the 18 stationarity equations followed by the 16 constraint values. For the Jacobian J₀ at the seed, the inverse V has the following strict bounds on the infinity norms of its four blocks, by exact rational elimination.

               stationarity     constraints
    z rows          1.54             25
    μ rows         32               434

Use the scaled norm max(‖δz‖,‖δμ‖/165). Throughout the scaled d-box apply J−J₀ to a scaled unit input. The first 18 outputs have norm at most a=500d+10·165d+10d·165. The terms bound respectively the change in the objective Hessian, the multiplier change times the pair Hessians, and the change in the multiplier block times the scaled input. A pair Hessian has absolute row sum at most 2. The last 16 outputs have norm at most b=12d, as each pair gradient has six varying entries.

Consequently the derivative of the map u ↦ u−VF(u) has scaled norm at most max(1.54a+25b,(32a+434b)/165)<0.81. The mean value bound on this convex box gives uniqueness of a root. Existence follows because the global maximum is attained and has been forced into the box along with its multipliers. No convergence assumption about a numerical solver is required.

For precision, eight rounded rational steps using V yield a vector u in the box, within 10⁻¹¹ of the seed. The residual satisfies 27‖F(u)‖∞ < 0.19×10⁻⁸⁹. Since V has norm below 27 from unscaled inputs to scaled outputs, the known root differs from u by less than 10⁻⁸⁹ in scaled norm. Taking products at the lower and upper radius endpoints gives the same floor after multiplication by 10⁸⁴.

Reflecting in x+y=1 swaps disks 0 and 4, and 3 and 5. After those swaps the reflected seed coordinates differ by less than 10⁻¹⁴. Thus the reflected maximizer lies in the same d-box, and uniqueness forces equality. The unique largest disk sits off all other symmetry axes, excluding other reflections.

## Reproduction

Run the following in the extracted folder. Python requires only the standard library. Assertions must remain enabled.

    python -B check.py
    node verify.js

Python reads ref.txt, bound.txt and inverse.json. Its proof comparisons use rational arithmetic and integer square roots. Node independently uses BigInt to check the global upper bound 0.000052368629850 and coverage of 720 orders. It does not verify the local multiplier argument. Neither implementation is a proof assistant formalization.

Each six-digit permutation in bound.txt precedes a binary tree in preorder. “S k” bisects the direction interval of pair k, indexed from zero lexicographically. “L j w ...” gives sparse weights, with 3k, 3k+1 and 3k+2 indexing the three inequalities of pair k. Absent indices have weight zero. The matrices in inverse.json are in traversal order for the leaves satisfying H≥L.

The optional C++17 generator bound.cpp uses an LP and geometric mean cuts to discover the tree. It writes bound.txt. The optional Python script coeff.py uses NumPy to suggest strip multipliers and writes inverse.json. Run generators only in a separate folder with the verifier and seed, without a preexisting inverse.json. Floating solutions can vary with the environment. Neither generator is part of the trusted checks.

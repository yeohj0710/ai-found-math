# Seven disks in the unit square. Exact optimal product and a compass construction

Computer-assisted proof, 20 December 2026 KST. No claim of historical priority or external peer review. The value is consistent with the 6.58 × 10⁻⁶ shown for Maurizio Morandi in [Erich Friedman's December 2019 Math Magic problem](https://erich-friedman.github.io/mathmagic/1219.html), if the displayed digits were truncated.

## Result

For seven closed disks contained in a unit square, with disjoint interiors, define

    s = √2,  k = 1+s,  A = s−√(2−s),  B = k−√(2+s)
    t = A/2 + √((A/2)²+B)
    a = 1/(t²+2t+k),   b = ka,   c = at²,   d = s/2−kc.

The largest product of radii is exactly a⁴c²d, approximately 0.000006589530811105193919076255339410876775. Up to symmetries of the square and relabeling the only maximizing placement has the following centers and radii.

    0  (a, b)       a
    1  (c, 1−c)     c
    2  (b, a)       a
    3  (1/2, 1/2)   d
    4  (1−b, 1−a)   a
    5  (1−c, c)     c
    6  (1−a, 1−b)   a

All lengths can be constructed with straightedge and compass. For a positive length v, a semicircle with diameter 1+v and the perpendicular above the division at 1 gives √v by similar triangles. Sums, differences, products and reciprocals use line segments and similar triangles. After constructing t one may first draw the arrangement at scale 1/a, making the four small disks unit disks. Its square has side k+2t+t². The other radii are t² and s(k+2t+t²)/2−kt². Scale back by similar triangles.

## 1. Global exclusion

All comparisons in core.py and check.py are rational unless labeled as display only. Write z=(x₀,y₀,r₀,...,x₆,y₆,r₆). The feasible set with nonnegative radii is compact. Read the first 21 values of ref.txt as exact decimal coordinates z₀, and call the last 20 entries μ₀. After shrinking every radius by 2×10⁻¹⁵, the walls and all squared pair distances pass the containment and nonoverlap tests. The resulting product L exceeds 0.000006589530811104. Every maximizer therefore has positive radii.

Sort disks by x, breaking ties arbitrarily. Record the y ranks p, again resolving ties arbitrarily. Reversing either order or interchanging coordinates acts as the eight square symmetries. There are 694 representative permutations for 5040 orders. For each i<j let X=x_j−x_i, Y=sign(p_j−p_i)(y_j−y_i). Both are nonnegative, and X+Y>0. Cover each directional parameter Y/(X+Y) by an interval [l,h], initially [0,1]. Its first split is at 15/32, deliberately avoiding a split at the diagonal. Later midpoints are rounded down to multiples of 2⁻²⁵. Both children include the division point.

On that interval interpolate upper approximations to the endpoint values of the convex function u↦√((1−u)²+u²) by a line P(1−u)+Qu. The line is an upper bound everywhere in the interval, so the following quantities are nonnegative.

    PX+QY−r_i−r_j,    −lX+(1−l)Y,    hX−(1−h)Y

For each of the 21 pairs use the nonnegative integer multipliers W,U,V in final.txt. Summing gives ∑c_i r_i ≤ ∑F_i·(x_i,y_i), where c_i is the sum of incident W and F_i collects signed coefficients of the center coordinates. Each vector component sums to zero across disks. A positive coefficient times a coordinate is at most that coefficient times 1−r_i, and a negative one gives the upper bound coefficient times r_i. Define

    C_i=c_i+‖F_i‖₁,     g=∑‖F_i‖₁/14.

Then ∑C_i r_i ≤ 7g. All C_i are positive. AM–GM gives ∏r_i ≤ H=g⁷/∏C_i. Moreover 7g−∑C_i r_i equals the sum of the three kinds of weighted slacks above and weighted distances from the walls selected by signs of F_i.

The certified tree has 10,524 leaves and maximum depth 202. Exactly 10,506 leaves have H<L. The remaining 18 all have p=2503614. Across the whole tree H<0.000006589530815. No symmetry or contact was imposed on the optimizer.

## 2. Confinement of all maximizers

On each remaining leaf put v_i=C_i r_i/g for any packing with product at least L. Then ∑v_i≤7 and ∏v_i≥L/H. With v_i=v fixed, AM–GM on the others gives an upper bound v((7−v)/6)⁶. It increases up to v=1 and decreases thereafter on [0,7]. Both endpoint values at 1±δ, δ=0.000032, are below L/H. Thus |v_i−1|<δ. Also (1−ε/7)⁷<L/H for ε=10⁻⁹, forcing total weighted slack below εg.

Write R_i=g/C_i. Radius errors from R_i are bounded by δR_i. For any wall term of weight w>0 this restricts its coordinate to R_i or 1−R_i with tolerance δR_i+εg/w. A weighted separation term gives a strip about R_i+R_j with tolerance δ(R_i+R_j)+εg/w. A sector term gives a strip about zero with tolerance εg/w. Terms with w/g<10⁻⁶ may safely be dropped.

Stack the resulting bounds as |M q−b|≤h for the 14 center coordinates q. For any compatible matrix T, since each coordinate is in [0,1], the componentwise error from the seed q₀ satisfies

    |q−q₀| ≤ |Tb−q₀| + |T|h + |TM−I|1.

Use the integer matrices of inverse.json divided by 10¹⁰. Their origin in weighted least squares is irrelevant to the bound. The largest error in any center coordinate or radius is below 0.000121. In the next part use the slightly larger ρ=0.00013.
 
## 3. All twenty contacts are forced

Use the infinity norm and induced matrix norm. At the maximizer minimize f=−∑log r_i subject to upper bounds zero on the following expressions. A wall at b∈{0,1} in coordinate u has expression (2b−1)(u−b)+r_i. A pair has half the squared sum of radii minus half the squared center distance. The only possible active walls and pairs, in order, are

    (disk, coordinate, wall)
    (0,x,0) (1,x,0) (1,y,1) (2,y,0) (4,y,1) (5,x,1) (5,y,0) (6,x,1)
    (disk, disk)
    01 02 03 13 14 23 25 34 35 36 46 56

Omitted walls have seed margins above 2ρ. Omitted pair distances exceed the radius sums by more than 5ρ at the seed, sufficient since 2√2+2<5. Sector restrictions and ordering are not constraints for this local argument.

Write G(z) for the 21×20 matrix with the listed gradients as columns. The exact left inverse L₀=(G₀ᵀG₀)⁻¹G₀ᵀ at the seed has norm below 9. Each disk occurs in at most six pairs and each varying gradient entry varies by at most 2ρ, so ‖G−G₀‖≤12ρ. Since 108ρ<1, all columns remain independent, as does each subset. At a minimum there are nonnegative multipliers μ, zero on inactive constraints, satisfying ∇f+Gμ=0. To see this directly, take the active constraint values as part of a local coordinate system by the inverse function theorem. Derivatives with respect to the free coordinates vanish, and derivatives with respect to the active constraint values are nonpositive.

Let H₀ be the Jacobian in z of ∇f+Gμ₀ at the seed. The checks give ‖L₀H₀‖<160 and stationarity residual below 10⁻¹⁴. Since all radii exceed 0.16, the derivative of 1/r² has magnitude below 500. Taylor expansion at fixed μ₀ has remainder bounded by 250ρ² since the constraint gradients are affine. The other term is G(z)(μ−μ₀). Multiplying by L₀ gives

    ‖μ−μ₀‖ ≤ (9×10⁻¹⁴ + 160ρ + 9×250ρ²)/(1−108ρ) < 165ρ.

The smallest seed multiplier exceeds 0.56. All multipliers must therefore be positive and all twenty contacts must hold.

## 4. Local uniqueness forces the symmetries

Let F consist of the 21 stationarity equations followed by the 20 constraint values. By exact rational elimination the inverse V of its Jacobian at the seed has block norm bounds

                 stationarity    constraints
    z rows           0.95             20
    μ rows          16               341

Use the scaled norm max(‖δz‖,‖δμ‖/165). In the scaled box of radius ρ apply the change in Jacobian to a scaled unit vector. The stationarity outputs are bounded by u=500ρ+12×165ρ+12ρ×165. These terms are respectively the changes in objective Hessian, multipliers times pair Hessians (each absolute row sum at most 2), and gradient matrix times the scaled multiplier input. The constraint outputs are bounded by v=12ρ from the six varying gradient entries per pair. The derivative of w↦w−VF(w) thus has norm at most

    max(0.95u+20v, (16u+341v)/165) < 0.65.

The mean value bound on a convex box shows there is at most one root in it. Existence follows from attainment of the global maximum and the preceding arguments. The already established tighter error 0.000121 (or running the check with that bound) leaves more than enough room for symmetry. Swapping coordinates with permutation 2503614 and rotating a half turn with permutation 6543210 each preserve the seed to within 10⁻¹⁴. Both transformed maxima therefore remain within the original ρ-box, with their own multipliers confined by §3. Uniqueness forces both symmetries. This proves the claim for every maximizer, since any one can first be brought to this representative by square symmetries and relabeling.

## 5. Eliminating the variables

The two symmetries and eight wall contacts now give the coordinate table at the beginning, with the four unknowns a,b,c,d. The neighborhood fixes the signs used below. Contact 02 gives √2(b−a)=2a and hence b=ka. From 01 one obtains

    (c−a)²+(1−c−b)²=(c+a)²,    1−c−b=2√(ca).

Write t=√(c/a). Then a=1/(t²+2t+k), c=t²a. Contact 13 gives d=s/2−kc. Lastly, 03 requires

    (1/2−a)²+(1/2−b)²=(d+a)².

With M=1/a and multiplying by M² the difference of the two sides becomes

    (M/2−1)²+(M/2−k)²−(sM/2−kt²+1)²
    = −k [t⁴−2st³−(2+s)t²+4t+k].

Factor the quartic as

    (t²−At−B)(t²−(s+√(2−s))t−(k+√(2+s))).

This follows by multiplication using √(2−s)√(2+s)=s. The certified region forces 1.14<t<1.15. In this interval the second factor is negative. Since A,B>0, the first factor has only one positive root, precisely the nested radical in the result. We did not assume any symmetry in the initial global bound.

## 6. Reproduction

Run in the extracted directory using Python 3.10 or newer with assertions enabled and Node.js. No network or third-party packages are needed for verification.

    python -B check.py
    python -B radicals.py
    node verify.js

The lines of digits.txt contain t,a,c,d and the product, each truncated after 1000 decimal places. check.py verifies them by integer bisection of the quartic. It uses the sign of 2(2t³+t²−1)²−((t²−1)²+4t)², the negative quartic times a positive factor on this interval. The negative quartic has positive derivative throughout the bracket. radicals.py instead evaluates the nested radicals with integer interval operations rounded outward. Node independently checks the 5040-order covering and the global upper bound using BigInt and upward-rounded secant coefficients. It does not check the local multiplier argument.

In final.txt each seven-digit representative is followed by a binary tree in preorder. S k splits the interval of lexicographic pair k, indexed from zero. L followed by index and weight pairs gives sparse nonnegative multipliers, indices 3k,3k+1,3k+2 respectively. The matrices in inverse.json are in traversal order for H≥L and have denominator 10¹⁰.

The optional C++17 program final.cpp discovers certificates by a numerical LP with cuts for the geometric mean. The optional build.py requires NumPy to suggest the matrices. Regenerate only in an independent folder without existing output files. Rounding can change the generated tree. Neither generator is trusted by the proof.

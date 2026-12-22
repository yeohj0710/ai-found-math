# The product of nine radii in a unit square

Computer-assisted proof, 20 December 2026 KST. No historical priority or peer review claim. The [December 2019 Math Magic table](https://erich-friedman.github.io/mathmagic/1219.html) credits Changrui Yao with 1.00 × 10⁻⁷. A short decimal may have been truncated, so no comparison of the unrounded configurations is claimed.

**Theorem.** Over all nine closed disks with disjoint interiors contained in the unit square, the maximum product of radii is

    0.000000100891813854820121112771813613586105989275964412532687…

There is a unique optimum modulo square isometries and labels. Its only nonidentity symmetry is a diagonal reflection. There are exactly four unlabeled optimal placements in a fixed square. The optimum has twelve wall contacts and fourteen disk contacts. No symmetry, order, tangency or equality of radii is assumed. The exact solution is the unique zero of the system in Section 4 in the specified box. The accompanying file digits.txt gives all 27 geometric components and the maximum, truncated to 210 decimal places.

## 1. Reduction to finitely many upper bounds

Allow radius zero to have a compact feasible set. The maximum is positive. The 27 coordinates in ref.txt are rational approximations in triples x,y,r. Shrink the radii by 2×10⁻¹⁵. bounded.py checks all walls and all 36 squared pairwise distances exactly. Write L for this feasible product, so L > 0.00000010089181385480.

Order the centers by x and denote their y ranks by p. Resolve ties arbitrarily, using only weak inequalities in the proof. Reflection in coordinate axes and exchange of coordinates act by reversal of indices, reversal of ranks and inversion of the permutation. Out of 362,880 permutations there are 46,066 lexicographic orbit representatives. For each, forest.txt stores a preorder binary tree. A branch S k splits lexicographic pair k, indexed from 0. A leaf L followed by index-weight pairs specifies a nonnegative vector, initially all zero. bounded.py reconstructs and checks the whole forest. independent.js verifies the global upper bound independently with integer arithmetic, different rounding and a coverage test that accumulates orbits instead of choosing representatives. The numerical LP search that provided the weights is not needed for either check.

For i<j, put X=x_j−x_i, Y=sign(p_j−p_i)(y_j−y_i). Then X,Y≥0, and X+Y>0 for all configurations of interest. Start the direction parameter t=Y/(X+Y) in [0,1]. Split the full interval at 15/32 and all subintervals at their midpoint rounded down on the 2⁻²⁵ grid. In each case both closed children are taken, sharing their boundary.

On [l,h] the chord of the convex function √((1−t)²+t²) lies above the function. Interpolate upper bounds at l,h and write the resulting line A(1−t)+Bt. Upper rounding A and B individually is safe since their coefficients are nonnegative. For D=2²⁵, S=10²⁵, the function top(k) in bounded.py is a strict upper bound on S D times the function at k/D. Extrapolating the two rounded heights to 0,1 and taking ceilings gives the coefficients on scale S D. Therefore

    A X+B Y ≥ r_i+r_j
    −l X+(1−l)Y ≥ 0
    h X+(h−1)Y ≥ 0.

For each pair, weight these rows in that order. Sum them to obtain f·z ≥ Σ c_i r_i, where z contains only the center coordinates. By wall bounds

    f·z ≤ Σ max(f_j,0) − Σ (|f_ix|+|f_iy|)r_i.

Both x and y force sums are zero. Set C_i=c_i+|f_ix|+|f_iy| and g=Σ |f_j|/18. Hence Σ C_i r_i≤9g and, as all C_i are checked positive, AM–GM gives P≤H=g⁹/∏C_i. Among 242,606 leaves just 33 have H≥L, all with p=(0,7,4,8,2,5,6,1,3). The upper comparisons are rational. Maximum tree depth is 193.

## 2. Joint localization using the variance of the radii

At any surviving optimum put R_i=g/C_i, v_i=r_i/R_i and t_i=v_i−1. We have Σv_i≤9, ∏v_i≥L/H. For a fixed v_i=v the product is at most v((9−v)/8)⁸. This increases up to 1 and decreases afterward. Checking the endpoints 1±δ, with δ=0.000086, gives |t_i|<δ. With ε=4×10⁻⁹ we also check (1−ε/9)⁹<L/H. Thus the total normalized slack 9−Σv_i is less than ε. This equals the sum of the weighted slacks of all pair, angle and wall rows, with weights divided by g.

Taylor's theorem gives log(1+t)≤t−t²/(2(1+δ)²). As Σt_i≤0,

    Σ t_i² ≤ 2(1+δ)² log(H/L) ≤ 2(1+δ)²(H/L−1) < (0.000091)².

For the rows of normalized weight w≥.005 form Mz=B+At+e. Here B is the nominal right side at radii R, A records the signed R contributions, and e consists of signed slacks with Σ w_j |e_j|<ε. For a wall these equations use its single coordinate. For a pair they use the linear form in Section 1. For a direction constraint the nominal right side and its radius changes vanish.

Let z₀ be the reference centers. For any matrix V of compatible dimensions, set v to row i of V, h to row i of VA, and m to the mean of h. The i-th coordinate error is bounded by

    ‖(I−VM)_i‖₁ + |(VB)_i−z₀i| + ε max_j |v_j|/w_j
         + ε|m| + .000091 ‖h−m1‖₂.

This follows by writing z=(I−VM)z+V(B+At+e), using the unit coordinate bounds, the **total** slack budget and Cauchy–Schwarz after subtracting the mean. The verifier rounds a least-squares left inverse to supply V, but checks the residual against the unrounded rows exactly. Radius errors are bounded by |R_i−r₀i|+δ R_i. In all 33 leaves every error is less than d=0.000145.

## 3. All 26 contacts must be active

Use the full 27-vector u in triples and write u₀ for its reference. The possible active inequalities g_j≤0 are, in the order of walls and active in bounded.py, the radius minus distance to the wall, and ((r_i+r_j)²−‖center_i−center_j‖²)/2. check.py excludes every other contact throughout the d-box. For a pair the change of distance minus radius sum is at most (2√2+2)d<5d. Radii stay above .14.

Minimize f=−Σ log r_i. Let A(u) have the 26 constraint gradients as columns, A₀=A(u₀), and let μ₀ be the last 26 numbers of ref.txt. Define

    F(u,μ)=(∇f(u)+A(u)μ, g(u)).
    J₀=F′(u₀,μ₀)=[H₀ A₀; A₀ᵀ 0].

All vector norms below are maximum norms and all matrix norms maximum absolute row sums unless scaled explicitly. The rational checks give ‖F₀‖<10⁻¹⁴. There is a left inverse B of A₀ with ‖B‖<20 and ‖BH₀‖<434. Since each disk occurs in at most five contact pairs and each changed entry of A varies by at most 2d, ‖A−A₀‖≤20d, ‖Aᵀ−A₀ᵀ‖≤12d. Thus ‖B(A−A₀)‖<400d<1. The full possible active set, and hence any subset, has independent gradients.

Every global minimizer therefore satisfies the Lagrange multiplier conditions for inequalities. Pad inactive constraints with multiplier zero. Expand stationarity about (u₀,μ₀). The nonlinear remainder of ∇f is bounded by 365d² since 2/.14³<730. The constraint gradients are affine. Applying B gives

    ‖μ−μ₀‖ ≤ (20×10⁻¹⁴+434d+20×365d²)/(1−400d) < 480d.

Every reference multiplier exceeds .072>480d, so none can be zero. All 26 tangencies are now forced, hence every maximizer solves F=0.

## 4. Uniqueness, symmetry and digits

check.py verifies J₀⁻¹ by rational multiplication. The norms of its four blocks are respectively bounded by (.321,25) in the first row and (21,977) in the second. Use the weighted norm max(‖Δu‖,‖Δμ‖/480) in the d-box about (u₀,μ₀). Consider T(w)=w−J₀⁻¹F(w). The change of H is at most 730d+10×480d because each pair Hessian has absolute row sum 2. The changes in the two off-diagonal blocks are as above. Write a=730d+10×480d+20×480d and b=12d. The derivative of T has norm at most

    max(.321a+25b, (21a+977b)/480) < .8.

Thus at most one zero lies in the box. Existence follows already from compactness and localization. Also T maps the box into itself since the weighted displacement at the reference is at most 26×10⁻¹⁴. The rational 53-vector precision.txt is inside the box and has residual below 10⁻²³⁵. Its weighted distance to the exact zero is at most 26×10⁻²³⁵/(1−.8)<10⁻²³². Truncating interval endpoints verifies every printed digit, including the product.

Ranks have strict gaps and p is an involution. Reflection across x=y followed by relabeling by p leaves the order unchanged. It gives another maximum in the same representative, hence the identical placement. The smallest radius is unique and its center lies in the lower-left corner region on that diagonal. Of the eight square symmetries only identity and the indicated reflection fix that center. This proves the precise symmetry and count of placements.

## Reproduction

Python with assertions enabled. Run check.py for the proof, independent.js under Node for the second global bound. The numerical search and high precision refinement are optional. See mechanism.md for a two-variable reconstruction and the certified continuous motion. The method uses only elementary convexity, the first-order constraint qualification theorem and explicit inequalities checked by the included programs.

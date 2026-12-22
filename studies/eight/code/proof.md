# A symmetry change between eight and nine disks in the unit square

Computer-assisted proofs, 20 December 2026 KST. These results have not been peer reviewed. No historical priority claim. The starting point is [Erich Friedman's Math Magic problem, December 2019](https://erich-friedman.github.io/mathmagic/1219.html). Its table credits Changrui Yao for both numerical entries. The decimal lengths printed there do not determine the precision of the original submissions.

Let the disks be closed, contained in the unit square and have disjoint interiors. Tangency is allowed. The objective is the product of their radii. Positive optima exist by compactness with zero radii allowed, since a positive grid is feasible.

* Eight disks have a unique maximizer up to labels. Its symmetry group is that of the square. For relative loss at most 2×10⁻⁷ we prove a linear bound on the errors of all 24 coordinates and radii.
* Keeping those eight disks fixed, the largest possible ninth disk is unique. It lies at the center. A better nine-disk strategy requires moving disks.
* For nine disks **every** quarter-turn invariant arrangement has product at most 6⁻⁹, with equality only for the regular 3 by 3 grid. A rational example beats that bound by over 1.67%. Thus no unrestricted nine-disk maximizer is quarter-turn invariant. We do not identify the unrestricted maximum. Reflection symmetry alone is not excluded.

## I. Exact arrangement and stability for eight disks

Write a=(√2−1)/2, b=√2−1/2−√(2−√2), h=1/2, c=h−2a. The four axial disks have radius a and centers (a,h), (1−a,h), (h,a), (h,1−a). Four corner disks have radius b, with each coordinate independently b or 1−b. In lexicographic center order use labels 0 through 7. Here .20710<a<.20711 and .14884<b<.14885. Adjacent axial disks touch because √2(h−a)=2a. The two axial disks nearest each corner touch the corner disk because (h−b)²=4ab. All other center separations strictly exceed sums of radii, directly from those ranges and the coordinates. Wall contacts are immediate. Write P*=(ab)⁴.

### Global exclusion

Sort by x, and label y ranks by a permutation p. Break ties arbitrarily. Reflection of either coordinate reverses its ranks and interchange of coordinates inverts p. The 40,320 possible orders have 5,282 representatives. No point with tied coordinates is excluded, since only weak inequalities are used. The certificate stable.txt gives a tree in preorder for each representative. Read S k as a branch on the pair of lexicographic index k, with 0-based indices. Read L followed by pairs of integers as a leaf, placing the nonnegative weight at the indicated position of a zero vector. The checker requires the entire forest and no leftover lines.

For each i<j write X=x_j−x_i, Y=sign(p_j−p_i)(y_j−y_i), both nonnegative. Distinct centers suffice for positive products. Restrict t=Y/(X+Y) to [l,r] starting with [0,1]. Split first at 15/32, then at the midpoint rounded down to the grid D=2²⁵. Both closed children are required.

The norm N(t)=√((1−t)²+t²) is convex by the triangle inequality. The chord through upper approximations to its endpoint values is an upper bound A(1−t)+Bt. Upper rounding A,B individually preserves it. In global8.py, for integer endpoint k, top(k) exceeds S D N(k/D) with S=10²⁵. Linear extrapolation to 0 and 1 followed by ceiling gives coefficients on scale T=S D. The three valid inequalities, in order, are

    A X+B Y ≥ r_i+r_j
    −l X+(1−l)Y ≥ 0
    r X+(r−1)Y ≥ 0.

Sum using the leaf's weights. With the common scaling restored, write the result as f·z ≥ Σ c_i r_i, where z lists center coordinates. Wall bounds give f·z ≤ Σ max(f_j,0) − Σ_i (|f_ix|+|f_iy|) r_i. Each force component sums to zero across the disks. Hence

    Σ C_i r_i ≤ 8g,   C_i=c_i+|f_ix|+|f_iy|,    g=Σ|f_j|/16.
    P ≤ H=g⁸/∏C_i.

The last line is AM–GM and all C_i are checked positive. The lower cutoff F is (1−2×10⁻⁷) times a rational lower bound on P* from integer square roots. Among 39,620 leaves only 13 can have H≥F. The eight-disk checker uses exact rational comparisons. Floating point is only for display and in the optional search that originally supplied weights.

### Localization of the 13 leaves

Fix P≥F. Put R_i=g/C_i, v_i=r_i/R_i. Their sum is at most 8 and their product is at least F/H. For any one v_i=v the product is at most v((8−v)/7)⁷, increasing up to 1 and decreasing thereafter. At 1±.0007 this is below F/H. Likewise (1−.00000025/8)⁸<F/H. Thus |v_i−1|<.0007 and 8−Σv_i<.00000025. The latter is the sum of all weighted nonnegative slacks, divided by g, including wall slacks.

A row with weight w after division by g therefore has slack ≤.00000025/w. For w≥.01 replace radii with R_i in that row and add .0007 times the involved radius sum to this slack allowance. This gives |Mz−B|≤e componentwise for the center coordinates. Within each remaining order permute the disks according to the checked rank pairs in global8.py. No coincidence of actual coordinates is assumed here. Compute V=(MᵀM)⁻¹Mᵀ and verify VM=I exactly. For the nominal centers z₀ the componentwise error is bounded by |VB−z₀|+|V|e. The analogous radius error is |R_i−r₀i|+.0007 R_i. All bounds plus the 10⁻³⁴ error of nominal coordinates and radii are below .0014.

### Local rigidity without assuming any contacts of the competitor

Use triples (x_i,y_i,r_i). Let δ be displacement from the exact candidate and d=‖δ‖∞. Let L=log(P*/P), initially possibly negative. Use the 12 active wall constraints (r_i minus distance to wall) and 12 active pair constraints ((r_i+r_j)²−distance²)/2, all ≤0. Let G denote their Jacobian at the rational approximation in global8.py and e=10⁻³⁴. Each exact row changes by at most 12e in 1-norm. For a competing feasible arrangement, by expanding each pair around the exact contact, each entry of Gδ is at most 12ed plus 4d² for a pair or just 12ed for a wall. Indeed the two squared coordinate differences contribute at most (4d²+4d²)/2 and the squared radius-sum change has favorable sign. Write this upper vector as w and s=w−Gδ≥0.

Let V=G⁻¹ and μ=Vᵀ times the log-product gradient at the rational approximation. check.py verifies μ>0, Σμ<100, Σ_pairs μ<42, ‖V‖∞<20, max_i |Σ_pairs V_ij|<1.1, max_ij |V_ij|/μ_j<2.1. By concavity of log the exact gradient applied to δ is at least −L. Its 1-norm error is below 500e. Hence

    μᵀs ≤ 168d² + 1700ed + L.
    d = ‖V(w−s)‖∞ ≤ 358d² + 10⁻²⁰ d + 2.1 L.

This proves L≥0 and equality only at d=0, since d<.0014. In fact d≤4.3 L≤5(1−P/P*) in the stated range, by integrating 1/x. The exact candidate is itself invariant under all square symmetries, so undoing the ordering leaves only a choice of labels.

## II. Inserting a ninth disk

For the eight fixed disks the center fits radius c. To see uniqueness, use coordinates relative to the center of the square and by symmetry take x≥y≥0 for a proposed disk of radius at least c. Then x≤2a<.415. The east axial center is (R,0) with R=h−a=a+c between .292 and .293. For 0<x<R the squared distance is at most (R−x)²+x²<R². For x≥R it follows that y²≥R²−.123²>.26². Both coordinates are then within .10 of the corresponding northeast corner center coordinate h−b. This violates the required separation b+c>.23. Only the origin survives.

A consequence for unequal weights is also rigorous. For a distinguished ninth radius r and objective P r^λ, the preceding arrangement still uniquely maximizes it for 0<λ≤10⁻⁷. A competitor at least as good must have 0≤L≤λ log(.5/c)<2×10⁻⁷, so the stability estimate applies. The ninth disk, shrunk by 3d if necessary, fits the exact arrangement because center displacement is at most √2 d and radius displacement at most d for every old disk. Thus r≤c+3d and L≤3λd/c≤15λL/c, forcing L=0.

For a contrasting upper threshold, set t₀=√(a/b), and for 1≤t≤t₀ replace b by 1/(2(1+2t)), a by t²b, c by 1/2−2a. This gives feasible disks throughout. The axial radius increases to its contact limit, the corner radius never exceeds 1/6, axial-corner tangency is preserved, and the center clears corners since √2(1/2−b)>b+c. Differentiating log((ab)⁴ c^λ) gives the sign of

    2(1+2t−2t²)/(t²(1+t)) − λ.

The fraction is strictly decreasing on this interval and at t₀ lies between .38008559 and .38008560. For larger λ than that endpoint value a slight decrease of t beats the frozen arrangement. The precise global transition is not asserted. At λ=1 this path ends optimally within the family at the 3 by 3 grid, but the next proof covers **all** quarter-turn invariant arrangements.

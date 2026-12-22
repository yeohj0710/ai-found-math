# Five disks of variable radii in a unit square

20 December 2026 KST. Computer-assisted proof, supplied for independent checking. This is not a priority claim or a claim of external review.

The [December 2019 Math Magic problem](https://erich-friedman.github.io/mathmagic/1219.html) asks for the greatest product of the radii. The five-disk entry credits Changrui Yao and gives 4.29 × 10⁻⁴ at limited precision. Our value is consistent with truncation. We claim no improvement over the underlying construction.

## Result

There is a unique maximizer up to the symmetries of the square and relabeling. In the representative below the two coordinates of a point are measured from two adjacent sides. Values here are rounded.

    disk       x                  y                 radius
      0     0.199532974483     0.199532974483    0.199532974483
      1     0.235589818309     0.764410181691    0.235589818309
      2     0.444258753394     0.444258753394    0.146561541117
      3     0.735162092961     0.735162092961    0.264837907039
      4     0.764410181691     0.235589818309    0.235589818309

Write P for the maximum. The exact characterization is the unique solution of the 29 equations in §4 within the stated box, taking the product of the five radius components. The numerical conclusion is

    floor(10^88 P) =
    4298608382978488357695792138457214531855715072192739585875485503188881031525200312733

In comparison, the best equal radius is (√2−1)/2. For radius r the centers belong to a square of side 1−2r. Two of five centers must lie in one of its four quarter squares, hence 2r ≤ (1−2r)/√2. Its four corners and center give equality. Varying radii raises the product by approximately 12.8123 percent over this equal-radius optimum.

## 1. Candidate and exhaustive directions

Let p_i=(x_i,y_i), r_i≥0. Impose all wall inequalities r_i≤x_i,y_i≤1−r_i and all separations r_i+r_j≤‖p_i−p_j‖. Compactness gives a maximum. The first 15 values of ref.txt, read as exact decimals in (x,y,r) order, give z₀. Shrink each radius by 2×10⁻¹⁵ while retaining those centers. Direct rational tests in check.py verify feasibility and product L>0.0004298608382978. We can therefore restrict attention to strictly positive radii.

Number the disks in increasing x order and record their y ranks as a permutation p. Break ties arbitrarily. Horizontal and vertical reflections and transposition reduce the 120 permutations to 23 representatives, as certified by enumerating the orbits. The angular tree treats all ten pairs in lexicographic order, starting with (0,1).

For i<j put X=x_j−x_i, Y=s(y_j−y_i), where s is +1 if p_j>p_i and −1 otherwise. Both X,Y are nonnegative and X+Y>0. Define t=Y/(X+Y). Each node restricts each t to a closed interval [a,b] within [0,1]. Every split bisects one interval, covering its midpoint in both children. This tree covers continuous packings, including ties and tangencies.

On that interval h(t)=‖(1−t,t)‖ is convex. Round both endpoint values upward and take the affine interpolant A(1−t)+Bt. It majorizes h by convexity. Each pair thus satisfies three linear inequalities with nonnegative slacks

    AX + BY − r_i − r_j ≥ 0,
    −aX + (1−a)Y ≥ 0,
    bX − (1−b)Y ≥ 0.

The last two express the sector restriction. At a leaf multiply these by the three nonnegative integers W,U,V provided for that pair. Sum over the ten pairs. Collect the coefficients of the center coordinates as forces F_i. The resulting inequality is

    ∑ c_i r_i ≤ ∑ F_i · p_i,     c_i = ∑ incident W.

The box of possible centers gives F_i · p_i ≤ ∑_k max(F_ik,0) − ‖F_i‖₁ r_i. Each force component sums to zero over all centers. With C_i=c_i+‖F_i‖₁ and 10g=∑‖F_i‖₁, we have

    ∑ C_i r_i ≤ 5g,           ∏ r_i ≤ g⁵ / ∏ C_i = H.

The second inequality follows by AM–GM, with all C_i checked positive. Importantly, 5g−∑ C_i r_i is a sum of nonnegative slacks, including the weighted pair slacks and all eight or more wall terms with nonzero force.

The rational verifier traverses 1,335 leaves to depth at most 51. In 1,319 leaves H<L. All 16 remaining leaves have p=04231. No particular contact pattern is assumed in this step.

## 2. A small region containing every maximizer

Work in a remaining leaf with product at least L. Put v_i=C_i r_i/g. Then ∑v_i≤5 and ∏v_i≥L/H. Holding any one v fixed, AM–GM bounds the product by v((5−v)/4)⁴. This increases to 1 at v=1 and decreases thereafter on [0,5]. The checks at v=1±0.00004 show that |v_i−1|<0.00004. Also (1−10⁻⁹/5)⁵<L/H implies 5g−∑ C_i r_i<10⁻⁹g.

These estimates bound every radius relative to z₀. For each of disks 0,1,3,4 the sign of each force component selects its near wall, and the distance from contact is at most 10⁻⁹g/|F_ik|. For disk 2 use the first pair slack with i=0,1 and j=2. Each is below 10⁻⁹g/W, with W>0. The two resulting strip inequalities localize p₂ by a 2×2 inverse. In localize(), each strip error includes the absolute residual at z₀ and the propagated errors of both radii and the other center.

All error bounds on the 15 coordinates are strictly below d=10⁻⁴. This conclusion concerns any global maximizer after a symmetry and relabeling. Rounding displayed results plays no role.

## 3. Which contacts must occur?

Minimize f=−∑log r_i locally. Use constraints h≤0. For wall coordinate u and boundary b∈{0,1}, the constraint is (2b−1)(u−b)+r_i. For a pair it is

    ((r_i+r_j)² − ‖p_i−p_j‖²)/2.

By strict margins throughout the d-box around z₀ the only possible active constraints are the following, in this order.

* Walls, x then y for each disk, with boundary choices (0,0), (0,1), (1,1), (1,0) for disks 0,1,3,4 respectively.
* Pairs (0,2), (1,2), (1,3), (2,3), (2,4), (3,4).

For omitted pairs the verified initial distance exceeds the initial radius sum by more than 5d, enough since 2√2+2<5. The order and sector restrictions played their role only in the global covering. They are not optimization constraints here.

Let A(z) be the 15×14 matrix of gradients of these 14 constraints. Use infinity norms and their induced matrix norms. A₀=A(z₀) has a left inverse B=(A₀ᵀA₀)⁻¹A₀ᵀ with ‖B‖<7, verified exactly. Every disk is incident to at most four listed pairs. Their gradients have entries varying by at most 2d, hence ‖A−A₀‖≤8d. Since 7·8d<1, A has independent columns throughout the box. Every subset is likewise independent.

At a local maximum of the product the usual first-order multiplier condition therefore applies to the active subset. To see this directly, use independent constraint values as part of local coordinates by the inverse function theorem. The derivatives of f in all free coordinates vanish and the derivatives in the active coordinates are nonpositive. Thus ∇f+Aμ=0 with μ≥0 and zeros on omitted constraints.

Let μ₀ be the last 14 entries of ref.txt. The stationarity residual at (z₀,μ₀) has norm below 10⁻¹⁴. Since r_i>0.146, the change in ∇f is bounded by 47d. Subtract stationarity at the seed, multiply by B and use ‖μ₀‖<6 to obtain

    ‖μ−μ₀‖ ≤ 7(10⁻¹⁴ + 47d + 8d·6)/(1−7·8d) < 0.07.

The seed multipliers all exceed 0.22. Thus none can be zero. All 14 constraints must be active.

## 4. Uniqueness and enclosure

Take the system F(z,μ)=(∇f+Aμ,h), with h the 14 constraint values. Write J₀ for its Jacobian at the seed and V=J₀⁻¹. Direct rational elimination verifies the four block infinity norm bounds

               stationarity   constraints
    z rows          0.2            9
    μ rows          9            210

Use the scaled norm max(‖δz‖,‖δμ‖/700). On the convex scaled d-box the derivative of F differs from J₀ by at most the following two output bounds for a unit scaled input:

    a = 650d + 8·700d + 8d·700,       b = 12d.

Indeed the radius Hessian entries 1/r² vary by at most 650d. Each pair constraint Hessian has row sum of absolute values at most 2 and at most four affect a row. Multiplier changes contribute at most 8·700d. The top right change contributes 8d·700. In the lower left block up to six entries per row each change by at most 2d.

Consequently the derivative of T(q)=q−VF(q) has scaled norm at most max(0.2a+9b,(9a+210b)/700)<0.26. Any two roots here must coincide by the mean value bound. A root exists because a global maximizer exists and, by the preceding steps, yields a root in this box. This argument needs no assumption that a Newton run converges or that T preserves the whole box.

The symmetry in the displayed solution is forced. Reflection across x=y with disks 1 and 4 exchanged preserves the box up to the tiny rounding discrepancies of the seed. For precision, the verified residual enclosure below puts the optimal z within 10⁻¹⁰ of z₀, whose reflected and relabeled coordinates agree within 10⁻¹⁴. The reflected configuration is another global maximizer within the d-box, hence has the same coordinates.

For numerical reporting sharpen() takes seven steps with the fixed rational V and rounds each component after each step. For the resulting rational q within the box, 10‖F(q)‖∞ < 0.74×10⁻⁹⁰. Since V has norm below 10 from unscaled residuals to scaled outputs, the true root q* satisfies

    ‖q−q*‖scaled ≤ 10‖F(q)‖∞ / (1−0.26) < 10⁻⁹⁰.

The rational products of the lower and upper radius endpoints give the same floor after scaling by 10⁸⁸.

## 5. Reproduction

Extract the archive and run Python 3.9 or later with assertions enabled.

    python -B check.py

The script uses only the standard library and reads fine.txt and ref.txt. Its proof comparisons use rational numbers and integer square roots. The floating displays are diagnostics. For a second implementation of the global bound use Node with BigInt support.

    node verify.js

This checks coverage of 120 orders, and H<0.00042986083855 everywhere. It independently bounds 1,319 leaves below 0.0004298608382978. It does not repeat the local multiplier proof.

Certificate format: each five-digit permutation is followed by one binary tree in preorder. “S k” splits the direction interval of zero-based pair k. “L j w ...” gives sparse nonnegative weights, where j=3k,3k+1,3k+2 labels the three inequalities and w is an integer. Absent indices have weight zero.

The optional C++17 program fine.cpp generates a direction tree with an LP augmented by tangent inequalities to the geometric mean. It uses floating point only to discover weights and splits. Run in a separate empty directory because it writes fine.txt. Results may vary by compiler. The included certificate is sufficient and the generator is outside the trusted proof. The argument is a mathematical proof with machine-checked arithmetic, not a proof assistant formalization.

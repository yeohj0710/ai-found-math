# Maximizing the product of three or four disk radii in a square

Research note, 20 December 2026 KST. Computer-assisted proof, not peer reviewed.
[Problem and numerical table, Erich Friedman, Math Magic, December 2019](https://erich-friedman.github.io/mathmagic/1219.html).
The configurations are consistent with the displayed values. No record or priority claim is made.

## Theorem

For disks in the closed unit square with pairwise disjoint interiors, put

    r = 1 − 1/√2,   S = 2r,   t = (1 − √r)²,   M = t r².

With arbitrary radii and centers the maximum product equals M for three disks and 1/256 for four. Any maximizing triple has radii t,r,r. The four equal radii 1/4 are necessary at a maximum for four.

The triple is realized at (t,t), (r,1−r), (1−r,r). The two large disks touch by √2(1−2r)=2r. Each touches the small one since (1−t−r)²=4tr. The four-disk construction uses the four quadrant centers. In any configuration, a pair of radius sum s has center separation at least s and at most √2(1−s). Hence s≤S.

## Three disks

Consider only products abc≥M. Sort the centers by each coordinate, breaking ties arbitrarily. If the two median indices coincide, reflections give a common monotone order A,B,C. Then a+2b+c is bounded above by the sum of two consecutive Euclidean distances and thus by their total Manhattan distance, at most 2(1−a−c). AM–GM on 3a,2b,3c gives abc≤4/243<M.

Otherwise the third index A is extreme in both orders. Reflect to place it first in each order. With a possible exchange of axes and corresponding relabeling we have

    x_A ≤ x_B ≤ x_C,   y_A ≤ y_C ≤ y_B,   b ≥ c.

Write s=b+c. We first dispose of s<583/1000 by exact rational subdivision, then prove an analytic bound reaching the extremum.

### Continuous boxes for s<583/1000

Since Δy_AB≤1−a−b, Δx_AB≥√max(0,2(a+b)−1). An analogous bound holds for Δy_AC. Thus

    X = 1−c−max(b,a+√max(0,2(a+b)−1)) ≥ Δx_BC ≥ 0,
    Y = 1−b−max(c,a+√max(0,2(a+c)−1)) ≥ Δy_CB ≥ 0,
    X²+Y² ≥ s².

Here each Δ denotes the nonnegative coordinate difference. Both X and Y decrease weakly in all three radii. In a closed box of radii, evaluate them at the lower endpoints with square roots rounded DOWN to get upper bounds. If either is negative or their squared sum is smaller than the squared lower bound on s, the box is impossible.

For reproducibility, check3.py starts with [0,1/2]³, using integer coordinates in units of 10⁻⁹. Terminate a box at the first applicable test:

1. Product of upper endpoints ≤ 0.018058132 < M.
2. Upper b < lower c.
3. A lower pair sum exceeds 0.585786438 > S.
4. Lower b+c ≥ 0.583 (the next lemma covers these points).
5. The preceding separation test excludes it.

Otherwise bisect the next coordinate in cyclic order a,b,c at the integer midpoint rounded down, including the cut in both children. These are bounds on closed real intervals. Every point is covered, even with irrational radii. Exhaustion gives 465,82,56,22,387 leaves respectively and maximum depth 34. The code raises if a subdivision stalls. Run python -B constants.py with Python 3.9 or later. It checks the rational estimates using fractions and integer square roots and runs the subdivision. The HTML uses a separately written BigInt traversal. Neither program formalizes the analytic reasoning.

### Near the largest pair sum

Now 0.583≤s≤S. Put δ=S−s, so 0≤δ<0.003. By AM–GM and the tangent line to 4M/s² at S,

    a ≥ 4M/s² ≥ t+(t/r)δ ≥ t+0.718δ = A,
    b ≥ s/2 = r−δ/2 = B.

Here A and B denote scalar lower bounds. The BC separation and Δy_CB≤1−s imply Δx_BC≥√(2s−1). Write u=x_B−b. Since x_C≤1−c,

    0≤u≤1−s−√(2s−1)≤3.46δ<0.0104.

The last function vanishes at S and its derivative has magnitude at most 1+1/√0.166<3.46. Now Δx_AB≤b+u−a and Δy_AB≤1−a−b. Squaring the AB separation bound gives

    g(a,b)−2(b−a)u ≤ u²,     g(a,b)=4ab−(1−a−b)².

At fixed u the left side increases strictly in both radii on [0,1/2]². Its partial derivatives are 2(1+b−a)+2u and 2(1+a−b)−2u. Consequently

    g(A,B)≤[2(B−A)+u]u≤(0.166+0.0104)3.46δ = 0.610344δ.

But g(t,r)=0 and along the segment 0 to δ, A<0.213, B≥0.2915. Hence

    dg(A,B)/dδ = 0.718·2(1+B−A)−(1+A−B)
               ≥ 0.718·2.157−0.922 = 0.626726.

This forces δ=0. Then u=0 and strict monotonicity forces a=t, b=r, c=r. This proves the first assertion.

## Four disks

Suppose P=∏r_i≥1/256. Deleting any disk leaves product at most M, so r_i≥1/(256M)>0.216. The pair bound gives r_i<0.370. The distance of each center to the square center O is at most √2(1/2−r_i)<0.402, less than every pair separation (>0.432). No center can coincide with O.

For any pair i,j define

    x=4r_i−1, y=4r_j−1, d=x+y, h=xy, T=d+h=16r_i r_j−1.

We have −0.136<x,y<0.48, −0.272<d<0.344, h>−0.066, −0.254<T<0.38. For the last upper bound use r_i r_j≤(S/2)². Let θ be the smaller angle at O. Its cosine is (u²+v²−D²)/(2uv), where u,v are the radial lengths and D the separation. Replacing D by the smaller radius sum and then u,v by their upper bounds increases the expression, since the radius sum exceeds both upper bounds. Substitution gives

    cos θ ≤ −z,     z = [8d−(x−y)²]/[4(1−d+h)].

The denominator is positive and below 5.2. Direct expansion gives

    z−2T = [7d²−4h−8h²]/[4(1−d+h)].

The numerator is at least (7/2)T². Indeed for h<0, −4h−8h²≥7h², and 7(d²+h²)≥(7/2)(d+h)². For h≥0, h≤d²/4, so the numerator is at least (6−d²/2)d²≥5.9d², while |T|≤1.1|d|. Thus

    z ≥ 2T+0.67T² ≥ sin(2T).

For T≥0 use sin v≤v for v≥0. For T<0 use sin v≥v−v³/6 at v=−2T and (4/3)|T|<0.67. The bound is strict if T≠0. Because π/2+2T lies in (0,π), cosine monotonicity gives θ≥π/2+2T.

Order the centers by polar angle around O. Each consecutive cyclic gap is at least the smaller angle of that pair, including any gap over π. The gaps sum to 2π. Summation gives ∑16r_i r_{i+1}≤4, with cyclic indexing. AM–GM yields 16⁴P²≤1. The four quadrant disks attain equality. Equality requires every adjacent T=0 and equality in the numerator bound, hence d=h=0 for each adjacent pair (the numerator is strictly positive when T=0 and d or h is nonzero). Thus every radius is 1/4.

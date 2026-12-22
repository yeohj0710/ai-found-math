# Two constructions and two restricted optima

The objective P is the product of side lengths of squares with pairwise disjoint interiors inside [0,1]². Boundary contacts are allowed. The comparison is against the exact expressions in Erich Friedman's Math Magic, December 2019, "Squares in Squares".

https://erich-friedman.github.io/mathmagic/1219.html

The examples are valid even when rotations are allowed. The upper bounds have the restrictions stated separately below. Neither priority nor optimality under arbitrary rotations is asserted.

## Seven squares, all axis-parallel arrangements

On a 7 by 7 grid put side-3 squares at lower-left corners (0,0), (3,0) and (0,3). Put side-2 squares at (3,3), (5,3), (3,5) and (5,5). Divide coordinates and sides by 7. The product is 432/823543, exceeding the listed 1/2048 by 7.4304559 percent.

Here is a finite proof of optimality for axis-parallel squares. Sort the centers by x+y. Write down their ranks in increasing x-y order to obtain a permutation. Break ties arbitrarily in each order. For any pair in increasing order in both lists, Δx ≥ |Δy|. Thus the two horizontal projections have disjoint interiors, since at least one coordinate gap is at least half the sum of their side lengths. If the pair is reversed in the second order then Δy ≥ |Δx|, and the vertical projections have disjoint interiors instead. Consequently the sum of the side lengths on every increasing or decreasing subsequence is at most 1. This direct argument for squares is related to the sequence-pair representation of Murata et al., 1996, https://limsk.ece.gatech.edu/book/papers/sequence-pair.pdf.

The check7 function tests all 5040 permutations. There are two cases.

1. In 4158 permutations a monotone subsequence of length four exists. Its product is at most (1/4)^4. Each pair among the other three squares has total side at most 1, by disjointness in some coordinate. Adding the three inequalities bounds their sum by 3/2. Their product is at most (1/2)^3. The resulting bound 1/2048 is strictly below the construction.
2. In the other 882 permutations, find two disjoint monotone triples A and B and two monotone triples C and D meeting in exactly the single index omitted by A and B. The finite check is exhaustive over all pairs of triples. Sum the six inequalities for A,A,B,B,C,D. Exactly three sides occur twice and four occur three times. Applying AM-GM to the seven weighted sides gives P ≤ (6/7)^7 / (2^3 3^4) = 432/7^7.

Equality forces three sides of length 3/7 and four of length 2/7. This also proves uniqueness of the multiset of optimal side lengths within the axis-parallel class.

## Twelve squares, all recursively separable layouts

A slicing layout can be recursively divided by complete horizontal or vertical cuts through the current rectangle, avoiding every square interior, until each cell holds one square. All squares in this claim are axis-parallel. A cut may run along a square boundary. Empty margins are allowed.

Let r be the unique zero of 64r³ − 42r² − 9r + 5 between 1/4 and 1/3. The polynomial decreases throughout this interval, since its derivative is 192r² − 84r − 9 < 0 there. Set

    b = (1-r)/3,   e = (1+2r)/6,   d = (5-8r)/6.

Put three squares of side r along the bottom. Above this strip, put a 2 by 3 grid of side b at the left. In the remaining width 2e, put two squares of side e side by side, with one of side d above them. Indeed 3r ≤ 1, 3b = e+d = 1-r, 2b+2e = 1 and d ≤ 2e. The same construction works for every r in the stated interval.

The optimal slicing product is r³ b⁶ e² d. Substituting the rational 0.31487362238680 already beats 9/2^26 by more than 0.753 percent. Verification uses the exact rational product. To bound the optimum, check opposite signs of the cubic at 0.31487362238679 and 0.31487362238680. Bound each positive factor above by the larger endpoint value. The exact product at the rational witness is a lower bound.

### Exhaustion of cut trees

Merge consecutive cuts of the same direction into one node with two or more children. Rotate the whole layout if necessary to fix the root direction. At a node, permuting the strips preserves feasibility and every side length. Thus a single unordered tree suffices for each shape, with the axes exchanged at successive levels. The generator recursively lists each multiset of smaller trees with the required total leaf count, in nondecreasing order of leaf count and enumeration index. The numbers of trees for 1 through 12 leaves are

    1, 1, 2, 5, 12, 33, 90, 261, 766, 2312, 7068, 21965.

For a rectangle of width W and height H start from the linear cost xW+yH, for nonnegative integers x,y. At a side-by-side cut distribute y into nonnegative integers y_i with sum y. Repeat x in every child. Then

    sum_i (x W_i + y_i H_i) ≤ x W + y H.

Apply recursively after swapping axes. A leaf of side s contributes at least (x+y)s. For each cut tree T, maximize the product of the resulting leaf coefficients by dynamic programming over the integer splits. If the root budget is B and the best coefficient product is K, weighted AM-GM gives P ≤ (B/12)^12 / K when K is positive. This is a rigorous bound even if a better real-valued choice of coefficients exists. If K is zero, retain the tree.

Use budgets 4, 8, 12, 18, 36 in order. Keep only trees whose bound still exceeds the rational witness. The survivor counts are 133, 60, 28, 5, 3. All comparisons are rational. The last three are exactly the following, with s a leaf, U=(s,s), V=(s,s,s) and J=(s,U).

    (V,(V,V,J))
    (V,(J,(U,U,U)))
    (V,(J,(U,(U,U))))

### A sharp bound on the remaining three

Orient the root so that V is a horizontal strip containing three squares side by side. Call their average side X. In the other strip there are six squares averaging B, and a block J with two side-by-side squares averaging E and a single square of side D above or below them. Here B denotes an average side, independently of the earlier integer budget.

The six squares lie in two columns of three, three rows of two, or a row of two stacked with two columns of two. In each case their sum of sides is at most three times their available width and at most twice their available height. For the mixed layout add the row bound to the bounds on the two columns. Hence

    X + 3B ≤ 1,     2B + 2E ≤ 1,     X + E + D ≤ 1.

AM-GM within the groups gives P ≤ X³ B⁶ E² D. At (r,b,e,d) all three constraints are tight. Give them the positive multipliers

    λ = 3/r − 1/d,    μ = 1/e − 1/(2d),    ν = 1/d.

Positivity follows from 1/4 < r < 1/3. Their weighted sum has coefficients 3/r, 6/b, 2/e, 1/d, since

    (9/r − 6/b + 2/e − 4/d) r b e d = (64r³ − 42r² − 9r + 5)/12 = 0.

The sum of the right sides is 12 by substitution of the tight point. Apply AM-GM to three copies of X/r, six of B/b, two of E/e and one D/d. Their product is at most one, proving the claim. The construction realizes equality.

## Reproduction

Run python -B check.py with Python 3.10 or later. No data file, network connection or external package is needed. The independent browser checker in study.html builds the unordered trees by joining pairs of smaller normalized trees, uses integer comparisons and works offline. The diagrams use approximate rendering only. The optional dp.cpp file is the floating-point discovery search on square grids through size 100. It plays no role in the proof.

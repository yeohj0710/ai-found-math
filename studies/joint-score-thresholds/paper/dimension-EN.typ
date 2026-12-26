#import "layout.typ": *
#set text(size: 11.25pt)
#set par(leading: .58em, spacing: .84em)
#section("03", [How many bands are necessary?], [], false)
== Proposition 2. Small sets certifying a joint threshold
For $d>=2$ columns, any feasible closed threshold for a nonempty set of rivals equals the threshold of a nonempty subset of size at most $d-1$. If the full set is impossible even at one, some subset of at most $d$ rivals is already impossible.

*Proof.* Work in the $(d-1)$-dimensional affine space $sum_j z_j=1$ of final masses. The constraints on rival $i$ and on the replacement budget $t$ respectively define
$ C_i = {z : sum_j a_(i j) z_j >= 0}, quad P_t = {z : z_j >= (1-t)/d " for all " j}. $
Here $P_t$ is a single convex set. By the row-mean identity, feasibility at $t$ means that $P_t$ intersects all the $C_i$ jointly. If the minimum $T$ is positive and attainable, then at every $0<=t<T$ the intersection is empty. Finite Helly [8] gives an empty subfamily with at most $d$ sets. It must include $P_t$, since at $T$ all rival constraints hold at one point. Thus at most $d-1$ rivals suffice. Along a sequence approaching $T$ from below, one subset recurs infinitely often. Its threshold is $T$ by monotonicity. At zero any singleton suffices. Infeasibility at one follows by applying Helly at one, this time allowing $d$ rival constraints without $P_1$. $square$

== Sharpness for binary forecasts
Theorem 1 with $k=d-1>=2$ and $beta>r$ needs all $d-1$ rivals. For $d=2$ use one row $(1,-1-2 delta)$. For the second bound take $k=d$, with entries of one off the diagonal and $-(d delta+d-1)$ on the diagonal. Each proper nonempty subset attains $r$ by the missing column, but the mean over rivals is $-delta$ in every column. The same binary realization applies.

#note[Consequently, if every smaller nonempty subset has threshold $r$, a strictly larger attainable closed threshold needs at least $k+1$ columns. With $k$ columns only $r$ or impossibility can occur. With fewer than $k$ columns the full threshold must be $r$. Identical rows with maximum one and mean $-delta$ realize equality.]

== The same Brier scores on a fixed reporting grid
Choose any finite list of the rational constructions above for fixed $k,d,r$. They can share outcomes, every leader report and every model’s Brier loss. Even reports restricted to multiples of $1/m$ suffice. In left band $j$, let the leader report its right endpoint and just rival $i$ its left endpoint, with outcome zero. The sole advantage is $g_j=(2j-1)/(2m)$. Interchange endpoints for the negative sign. Choose a common integer $N$ clearing the denominators of $A_(i j)/g_j$ in every matrix. Give each entry $N abs(A_(i j))/g_j$ such rows and add their event reversals. Concatenate these blocks over the list. In each scenario activate just its own block. Elsewhere every rival copies the fixed leader. For $n$ rows the resulting matrix is $(2N/n) A$. All Brier gaps equal $2N delta/n$ in every scenario. $square$

== Four panels on the same 100 questions
The file hundred.csv shares rows across four scenarios. Use $m=20$, $h in {1,1/4,0,-1/4}$ and measure losses in units of $1/4000$. Brier losses are always 43, 55, 55. In the first two columns the advantage is $24(2h-1)$ on the diagonal and 24 elsewhere. Both rows end with
$ (-5(3+4h), -7(3+4h), -9,-11,-13,-15,-17,-19). $
The row mean is $-12$. The best individual advantage is 24, and the best common advantage is $24h$ by averaging the first two columns. Individual minima are both $1/3$. The joint cases are $1/3$, $2/3$, endpoint only, and impossible, respectively.

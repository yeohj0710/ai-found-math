#import "style.typ": *
#import "references.typ": refs
#show: article.with(lang: "en", title: "The worst Gaussian BH false discovery rate for a growing number of tests", short: "Gaussian BH for finite families")

For $m$ jointly Gaussian tests, the worst false discovery rate of the Benjamini-Hochberg (BH) procedure has a sharp equivalent when $m$ grows and $log m=o(sqrt(log(1/q)))$. The one-sided coefficient is twice the two-sided coefficient. Correlations may be arbitrary, including perfect dependence. The upper bound uses the last successful rank to separate the directions of null scores. An interpolation of Gaussian observations then bounds how often a change in the rank can contribute.

= 1   Model and bounds

Let $Z_i=mu_i+u_i^⊤ W$ with $norm(u_i)=1$ and $W$ standard Gaussian of any finite dimension. Write $Q$ and $phi$ for the standard normal upper tail and density. Use $b=1$ for right tails, $p_i=Q(Z_i)$ and true nulls $mu_i<=0$. Use $b=2$ for two tails, $p_i=2Q(abs(Z_i))$ and true nulls $mu_i=0$. For two tails add a second signed row per test by negating both $mu_i$ and $u_i$. With natural logarithms put
$ D=log(1/q), quad L=log(2m), quad x_s=Q^(-1)((q s)/(b m)), quad n=x_1, quad X=x_m. $

Take $0<q<1/4$. A row passes a threshold if its score is at least that threshold. BH selects the largest integer $R in [1,m]$ with at least $R$ rows passing $x_R$, or zero if none. At positive thresholds only one sign can pass. At $R>0$ exactly $R$ rows pass by maximality. FDR is the expected fraction of true nulls among them, with zero fraction at $R=0$. Let $S_(b)(m,q)$ be its supremum over dimensions, means and unit vectors at fixed $m,q,b$.

#note[
#mark[Theorem 1.] If $m → infinity$, $q ↓ 0$ and $L=o(sqrt(D))$, then
#eq(1)[$ S_(b)(m,q) = (1+o(1)) (q sqrt(log m))/(2 b sqrt(pi)). $]
For $L<=D$ and sufficiently large $D$, with absolute constants $c,C>0$,
#eq(2)[$ c q sqrt(L) <= S_(b)(m,q) <= C q (sqrt(L)+L^(3/2)/sqrt(D)). $]
Thus $S_(b)(m,q) ≍ q sqrt(L)$ whenever $L=O(sqrt(D))$, with constants allowed to depend on that growth bound.
]

The proof also gives, for each fixed $A>0$ and $L<=A D$ as $m,D → infinity$,
#eq(3)[$ S_(b)(m,q) >= (1-o_(A)(1)) q/(b sqrt(2 pi)) (X(n-X))/sqrt(n^2-X^2). $]

== Earlier bounds and the question here

BH #mark[\[1\]] has a harmonic general-dependence bound #mark[\[2\]]. Dobriban #mark[\[3\]] showed fixed-level failure in two tails. Lei #mark[\[4\]] obtained Gaussian lower bounds on the scale $q sqrt(D)$. Wei #mark[\[5\]] gave a dimension-free upper bound of order $q D$ and sharp fixed-factor results. Hoxha #mark[\[6\]] subsequently gave a jointly Gaussian lower bound of order $q D$ with unrestricted dimension. Further coefficient bounds appear in #mark[\[7, 8\]].

Here the family size itself is prescribed. Formula (1) gives a coefficient for a joint limit, leaving the unrestricted coefficient open. The construction in Section 7 adapts Wei's one-factor signal profile #mark[\[5, Supplement S2.9\]] to a varying ratio $(log m)/D$. Our upper bound has no factor restriction. Neither bound calibrates a particular fixed nominal level.

#pagebreak()
= 2   The last successful rank

== Cells on the logarithmic rank scale

First work along $L→infinity$, $L=o(D)$. For $x>0$ use the normal hazard bounds
$ x < lambda(x) := phi(x)/Q(x) < x+1/x. $
Thus $n ∼ X ∼ sqrt(2D)$ and $n-X=O(L/n)$. If $R<s<=m$ for real $s$, fewer than $s$ rows pass $x_s$. Otherwise rank $ceil(s)$ succeeds. Ranks $1$ and $R>m/2$ together cost at most $3q$ by summing the marginal probabilities at $x_1$ and $x_m$ with weights $1$ and $2/m$.

Fix $0<delta<1/10$ and $0<epsilon<delta/10$. For uniform $theta in [0,delta)$ consider cells $[k,h)$ with $k=exp(theta+j delta)$, $j in bb(Z)$, $h=k exp(delta)$. Count only $[k,(1-epsilon)^2 h)$ for $1<=k<h<=m$. Every remaining rank is included with probability $omega=1+2 log(1-epsilon)/delta$. Fix the grid until the final average.

For a true signed row $i$ write $y=x_h$ and condition on $u_i^⊤W=y+z$. Thus $W=(y+z)u_i+G$ with $G$ standard on $u_i^⊥$. Rejection requires $z>=-mu_i>=0$. Integrate the conditional probability of the rank event, even without requiring rejection of $i$, against
$ phi(y+z)/k dif z <= (1+o(1)) e^delta (n q)/(b m) e^(-X z) dif z. $
The part $z>(10 log L)/n$ costs $o(q)$ over all cells and labels. Fix $z$ in the remaining range, and let $I$ be the true signed rows with $mu_i>=-z$.

== Rows away from the opposite direction

Fix $r=1/32$. For each $i in I$ call row $l$ distant if $norm(u_l+u_i)>=r$. The sum over cells of the conditional probabilities of $k<=R<(1-epsilon)^2 h$ with more than $epsilon R$ distant rows passing $x_R$ is, per $i$,
#eq(4)[$ O_(delta,epsilon)(1+ L^(3/2)/n). $]
Let $N_(i)(t)$ count distant rows passing $t$ at $(t+z)u_i+G$. On the event above, $epsilon k<=N_(i)(y)<h$. Its probability is bounded by a constant depending only on $delta,epsilon$ times
$ E [exp(-(N_(i)(y))/h)-exp(-(N_(i)(y))/k)]. $
Summing cancels the intermediate terms except for changes from $y$ to $y'=x_(h exp(delta))$ between successive cells. The sum costs at most one plus the sum of
$ E [exp(-(N_(i)(y))/h)-exp(-(N_(i)(y'))/h)]. $
Sample each distant row independently with probability $1-exp(-1/h)$. The difference is the probability of no sampled pass at $y$ and some pass at $y'$, since each indicator is nonincreasing in $t$. For a fixed sample, no pass means membership in an intersection of halfspaces in $u_i^⊥$. Putting $rho=u_i^⊤ u_l$, the offsets along their unit normals change by at most $(y-y')sqrt((1-rho)/(1+rho))=O(1/n)$. Identical loadings impose a condition independent of $t$. Empty or deterministic samples give no loss. Nazarov's inequality #mark[\[9, Theorem 1\]] bounds each difference by $C sqrt(L)/n$ even for dependent normals. There are $O_(delta)(L)$ cells, proving (4).

#pagebreak()
= 3   A common set of opposite rows

Restrict to $max_l abs(u_l^⊤ G)<=4sqrt(L)$. A union bound over $b m$ rows and $O_(delta)(L)$ cells costs $o(1)$ per $i$. Write $H_(i h)$ for the probability with this restriction, the shortened rank event and at most $epsilon R$ distant passes at $x_R$. Consider
$ B = {l : mu_l >= (2-r^2)n}. $
If $H_(i h)>0$, at least $(1-epsilon)k$ rows of $B$ are within $r$ of $-u_i$. Indeed, a row there can pass only if its mean is at least
$ X+(1-r^2/2)y-4sqrt(L) >= (2-r^2)n. $
Conversely every row of $B$ at distance at least $2r$ from $-u_i$ passes $y$, since its score is at least $(2-r^2)n+(-1+2r^2)(n+z)-4sqrt(L)>=n$. Fewer than $h$ rows can do this. Omit cells with $h>abs(B)/4$. This costs $O_(delta)(1)$ per label, since positive contributions require $h<=exp(delta) abs(B)/(1-epsilon)$.

Let $C subset.eq I$ contain the labels with positive contributions in the remaining cells. If $C$ is empty there is nothing to bound. Otherwise any two labels in $C$ have loadings at distance at most $4r$, since their opposite $2r$-neighborhoods each contain more than half of $B$. Hence $abs(C)<=m$ even in two tails. This is where the two-sided coefficient loses a factor of two. Fix $i_0 in C$ and set
$ J={l : norm(u_l+u_(i_0))<=5r}. $
For every $i in C$, this set contains all rows within $r$ of $-u_i$, and $u_l^⊤ u_i<=-1/2$ throughout $J$.

== Survival above a rank

Let $p_(i)(K,a)$ denote the probability that at $a u_i+G$ fewer than $ell$ rows of $J$ pass $x_ell$ for every real $ell in [K,m]$. Call this survival. The set is open, since it suffices to test the integers $ceil(K),…,m$. With the same $G$, survival is nondecreasing in $K$ and $a$. Write $a_h=x_h+z$. Then
#eq(5)[$ H_(i h) <= p_(i)((1-epsilon)^2 h,a_h)-p_(i)((1-epsilon)k,a_h-8epsilon/n). $]
The first event holds by maximality. At least $(1-epsilon)R$ rows of $J$ pass $x_R$. Lowering the projection by $8epsilon/n$ raises their scores by at least $4epsilon/n$, more than $x_((1-epsilon) R)-x_R<=-log(1-epsilon)/X$. Thus the second event, a subset of the first, cannot occur. On summing (5) over consecutive cells, the cost is at most one plus the sum over all but the last cell of
#eq(6)[$ p_(i)((1-epsilon)^2 h,a_h)-p_(i)((1-epsilon)h,a_(h exp(delta))-8epsilon/n). $]
We only use (6) where $h exp(delta)<=m$.

== The first visit

Say that $i$ visits cell $h$ if $H_(i h)>= L^(-4)$. Omit labels with no visit and cells before the first visit of each other label. The total omitted is $o(m)$ since there are $O_(delta)(L)$ cells. Write $h_i$ for the upper endpoint of the first visit and set
$ T_i=log(m/h_i). $
A large $T_i$ leaves many ranks at which the label could contribute. We next show that any sizable set of labels with this property must have well-separated directions on average. That separation pays for the number of ranks in the sum of (6).

#pagebreak()
= 4   Angular spread forced by an early visit

Fix $0<eta<1/100$. Take $(log L)^4<=T<=L$ and any subset $S$ of at least $m/L^3$ retained labels with $T_i>=T$. Put $overline(u)_S=abs(S)^(-1) sum_(i in S) u_i$. We claim
#eq(7)[$ V_S := n^2 (1-norm(overline(u)_S)^2) >= (2-5eta)T. $]

== Counting labels in a common projection

Fix any unit vector $c$. Consider labels with $n^2 norm(u_i-c)^2<(2-4eta)T$. Their projections along $c$ are positive, since $T=o(n^2)$. For the conditional observation of a first visit $h_i=h$, let $w$ be its projection on $c^⊥$. At this $w$ form the following list, indexed by $l in I$ with $u_l^⊤ c>0$,
$ (a_h-u_l^⊤ w)/(u_l^⊤ c). $
The entry for $i$ equals $W^⊤ c$. Every entry no greater than it gives a row passing $x_h$, since $mu_l>=-z$. The visit event requires fewer than $h$ entries no greater than that of $i$. At fixed $w,h$ fewer than $h$ labels can have this property, including ties.

Write $v$ for the projection of $u_i$ on $c^⊥$ and $d=norm(v)$. In this space the conditional mean and covariance of $w$ are $a_h v$ and $I-v v^⊤$. Its log density relative to the standard Gaussian, evaluated at its own draw, has distribution
$ -1/2 log(1-d^2)+1/2 a_h^2 d^2+a_h d sqrt(1-d^2) Z - 1/2 d^2 Z^2, quad Z ∼ N(0,1). $
Only the direction of $v$ changes, and for $d=0$ the expression is zero. Since $n^2 d^2<=(2-4eta)T$ and $a_h/n→1$ uniformly, this is at most $(1-eta)T$ except with probability $exp(-c_eta T)=o(L^(-4))$. Each such label therefore has the list property under the reference Gaussian with probability at least $L^(-4) exp(-(1-eta)T)/2$.

Summing the reference probabilities over all first-visit cells with $h<=m exp(-T)$ and using the list count bounds the number of close labels by
$ O_(delta)(m L^5 exp(-eta T))=o(m/L^3). $
This is uniform in $c$. If $V_S<=2T$, then $norm(overline(u)_S)=1-o(1)$. Take $c=overline(u)_S/norm(overline(u)_S)$. The mean squared distance to $c$ is $2(1-norm(overline(u)_S))$. All but a vanishing fraction have squared distance at least $(2-4eta)T/n^2$. Multiplication by $n^2(1+norm(overline(u)_S))/2$ proves (7). If $V_S>2T$ the claim is immediate.

== A finite selection of directions

Put $tau=eta^2$ and choose an integer $P>=4/eta$. Draw $P$ independent uniform labels from $S$ with replacement. For their average $overline(u)$, the expected value of $n^2(1-norm(overline(u))^2)$ is $(1-1/P)V_S$, by expanding the square. Thus a multiset exists with $V=n^2(1-norm(overline(u))^2)>=(2-6eta)T$.

#pagebreak()
= 5   Interpolating the survival events

Fix $i in C$, $h exp(delta)<=m$ and $(log L)^4<=T<=L$. Suppose $P$ labels $j$ of $C$, allowing repetition, have $V>=(2-6eta)T$ as above and earlier visits $h'_j$ with
$ log(P/epsilon)<= log(h/h'_j)<=tau T. $
We claim (6) is bounded above by
#eq(8)[$ (1+O(eta)+o(1)) (delta+16epsilon)/(2 sqrt(pi T)). $]
The constant in $O(eta)$ is absolute. Other parameters stay fixed in $o(1)$. Set $v=u_i$, $a=a_h$, $a'=a_(h exp(delta))-8epsilon/n$, $b_j=a_(h'_j)$. Then
$ 0<a-a'<=(delta+9epsilon)/n, quad a<= b_j<=a+(2tau T)/n. $
Write $u_j=rho_j v+beta_j d_j$ with $rho_j=v^⊤u_j$, $beta_j=sqrt(1-rho_j^2)$ and $d_j$ a unit vector perpendicular to $v$. Rotate $v$ to $u_j$ by $U_j$, sending $d_j$ to $-beta_j v+rho_j d_j$ and fixing the orthogonal complement. If $beta_j=0$ then $u_j=v$, take the identity rotation and drop all terms with $d_j$.

== Dividing the allowed count

In $v^⊥$ take the first survival set at $((1-epsilon)^2 h,a)$ for $i$, of probability $p$. For $j$ take the survival set at $(epsilon(1-epsilon) h/P,b_j)$ pulled back by $U_j$ and impose $abs(d_j^⊤ g)<sqrt(20 log L)$ when applicable. Each has probability at least $L^(-4)/2$, since its starting rank is at least $(1-epsilon)^2 h'_j$ and the discarded tails have smaller probability. Assume $p>0$ or (8) is immediate. For points $g_i,g_j$ in these respective sets put
$ F &= n^2 avg_j norm(v-u_j)^2 = n^2 norm(v-overline(u))^2+V, quad
 s = (2(delta+16epsilon))/((1-10tau)F), \
 w &= (1-s)(a v+g_i)+s avg_(j)(b_j u_j+U_j g_j). $
Here $avg_j$ denotes the average over the $P$ choices and $s<1$ eventually. At any $ell in [(1-epsilon)h,m]$, fewer than $(1-epsilon)ell$ rows of $J$ pass $x_((1-epsilon)ell)$ at the first point. At each other point fewer than $epsilon ell/P$ pass $x_(epsilon ell/P)$. Outside the union, of size strictly less than $ell$, each score at $w$ is below
$ (1-s)x_((1-epsilon)ell)+s x_(epsilon ell/P)
 <= x_ell + (-log(1-epsilon)+s log(P/epsilon))/X <= x_ell + (2epsilon)/n. $
The last inequality holds for all sufficiently large $L$. This union bound is what permits the use of survival sets with no convexity assumption.

The projection drops by at least the amount needed to correct the scores,
$ a-v^⊤ w &= s avg_j (a-b_j rho_j + beta_j d_j^⊤ g_j) \
 &>= s/n [(1-o(1)) F/2 - 2tau T - sqrt(20 F log L)] >= (delta+16epsilon)/n. $
Indeed $avg_(j)(1-rho_j)=F/(2n^2)$, $avg_j beta_j<=sqrt(F)/n$, $F>=(2-6eta)T$ and $sqrt((log L)/F)=o(1)$ with $tau$ fixed.

#pagebreak()
= 6   Translation and summation

Move $w$ along $+v$ to projection $a'$ by at least $7epsilon/n$. Add the perpendicular correction
$ s avg_(j)(1-rho_j)(d_j^⊤g_j)d_j. $
Its norm is at most $(s F sqrt(20 log L))/(2n^2)=o(1/n)$. Every score of $J$ drops by at least $(7epsilon)/(2n)-o(1/n)$ since $u_l^⊤ v<=-1/2$. Thus survival holds from $(1-epsilon)h$ at projection $a'$. The resulting perpendicular point is
$ (1-s)g_i+s avg_j g_j + s avg_j b_j beta_j d_j. $
Before the last deterministic translation the set of these averages has Gaussian probability at least $p^(1-s)(L^(-4)/2)^s >= p-O(s log L)$ by log-concavity of Gaussian measure for Minkowski sums of open sets (Prékopa-Leindler). The translation has length at most
$ s(a norm(v-overline(u))+(2tau T)/n) <= (1+o(1))s n norm(v-overline(u)) + o(1/sqrt(T)). $
Here $T=o(n^2)$. Translation changes any standard Gaussian probability by at most the length divided by $sqrt(2pi)$, by comparing the densities along the shift. Also $s log L=O((log L)/T)=o(1/sqrt(T))$ uniformly. Since $2n norm(v-overline(u))/F<=1/sqrt(V)$ by the definition of $F$, we obtain (8).

== Choosing the earlier visits

Labels with $T_i<(log L)^4$ cost $O_(delta)(m(1+(log L)^4))=o(m sqrt(L))$. Group the others by $T_i in [T,(1+eta)T)$ on a geometric grid starting at $(log L)^4$. In each group divide the possible $log h$ after first visits, a range of length at most $(1+eta)T$ ending at $log m$, into $O_(eta)(1)$ blocks of length at most $tau T$.

In each block start afresh and collect distinct visiting labels in the group. Before their count reaches $m/L^3$ the cost per cell is at most $m/L^3+m L^(-4)$. Skip the transition cell and all cells within $log(P/epsilon)$ to its right, at cost $O_(delta,epsilon,eta)(m)$ per block. With no transition the whole block has already been bounded. Across $O_(eta)(log L)$ blocks these costs are $o(m sqrt(L))$.

At transition, (7) and the sampling argument supply $P$ endpoints. Take one visit through transition for each. Every later cell after the skipped portion in this block satisfies the hypotheses of (8). Sum (5) on the remaining interval for each label, allowing all its cells. The boundary cost of one per block per label is negligible. Since each label's range covers at most $1+(1+eta)T/delta$ cells, (8), $T<=log m$ and $abs(C)<=m$ bound the total, including (4), by
$ m(1+O(eta)+o(1))(1+(16epsilon)/delta) sqrt(log m)/(2sqrt(pi)) + O_(delta,epsilon)(b m(1+L^(3/2)/n))+o(m sqrt(L)). $

== The constant in the upper bound

The estimate is uniform in $z$ and in the grid. Integrate the bound of Section 2 using $n/X→1$ and average the grid, dividing by $omega$. For $L=o(sqrt(D))$ this gives
$ limsup (S_(b)(m,q))/(q sqrt(log m)) <= e^delta/(2 omega b sqrt(pi)) (1+O(eta))(1+(16epsilon)/delta). $
Send $eta$, $delta$ and $epsilon/delta$ to zero. Fixed choices give the upper half of (2) for $L→infinity$ and $L=o(D)$. For the extension to $L<=D$ use $O(q L)$ by charging at most $2q$ per dyadic rank interval, by the null marginals. A sequence with unbounded ratio to the upper scale in (2) must then have both $L→infinity$ and $L/D→0$, already covered.

#pagebreak()
= 7   A one-factor lower construction

Fix $A>0$ and let $m,D→infinity$ with $L<= A D$. Following the signal profile of Wei #mark[\[5, Supplement S2.9\]], take $M=floor(m/L)$ signals and $m_0=m-M$ true nulls. Use $r=X/n$, $sigma=sqrt(1-r^2)$ and independent standard normals $G,E_i$. The scores are
$ Z_i^0 = r G+sigma E_i quad (1<=i<=m_0), quad Z_j^1 = (1+r)x_j-G quad (1<=j<=M). $
The normal tail bounds give $X ≍ sqrt(D)$, $n=O_(A)(sqrt(D))$ and $n^2-X^2=2log m+O_(A)(1)$. In particular $r>=c_A>0$ and $sigma X>=c_A sqrt(L)$. We use a shrinking relative rank error so that the estimates hold even when $L/D→0$.

Condition on $G=r y$ for $y=x_k$, $L^2<=k<=M$ real. All signal scores are positive since $G<=r n=X$. At least $floor(k)$ signals pass $x_(floor(k))$, so $R>=floor(k)$. At rank $ell>=k$ the fraction of $ell$ supplied by signals is at most
$ (Q((r y+x_ell)/(1+r)))/(Q(x_ell)) <= exp(-(X r (y-x_ell))/(1+r)) <= (k/ell)^(c_A). $
Indeed $log(ell/k)<=2n(y-x_ell)$ by integrating the hazard. For a null, the conditional density at $t$ relative to a standard normal is
$ sigma^(-1) exp(G^2/2 - (r t-G)^2/(2sigma^2)) <= e^(X^2/2)/sigma. $
Hence the expected null count at rank $ell$, including both tails when applicable, is bounded by $q ell e^(X^2/2)/sigma<=C ell/(X sigma)<=C_A ell/sqrt(L)$.

Condition further on one specified null passing the positive threshold $x_(floor(k))$. The remaining nulls are still independent given $G$. For $d=L^(-1/4)$ and integer $ell>=(1+d)k$, success requires at least $c'_A d ell$ null passes. Subtracting the specified pass, the Bernoulli Chernoff bound gives probability at most $exp(-c''_A d ell)$ for large $L$. Summing over these ranks costs $o_(A)(1)$ uniformly for $k>=L^2$. The specified null's contribution conditional on $G$ is therefore at least
$ (1-o_(A)(1))/((1+d)k) Q((x_(floor(k))-r^2 y)/sigma)=(1-o_(A)(1)) (Q(sigma y))/k. $
Here $x_(floor(k))-y<=C/(X k)$ and the tail comparison follows by integrating the hazard. Sum over nulls and integrate over $G=r y$. Uniform normal tail asymptotics give
$ FDR >= (1-o_(A)(1)) (q r)/b integral_(x_M)^(x_(L^2)) (phi(r y) Q(sigma y))/(Q(y)) dif y
 = (1-o_(A)(1))(q r)/(b sigma sqrt(2pi)) (n-X). $
The integrand is $(1+o_(A)(1))/(sigma sqrt(2pi))$ and the omitted endpoint lengths total $O_(A)((log L)/X)=o(n-X)$. This proves (3). For $L=o(D)$ use $X/(n+X)→1/2$ to obtain (1). Taking $A=1$ gives the lower order of (2) for growing $m$. For bounded $m$, identical true nulls give FDR $q$, completing the uniform claim by subsequences.

#pagebreak()
= 8   Scope and proof dependencies

The logarithmic dependence on family size in the general harmonic bound is reduced to its square root in the range of Theorem 1. At $log m$ of order $sqrt(D)$, the two terms of the upper bound are comparable. Beyond this scale the bound (4) for the distant rows costs more than the principal term. The proof gives no matching order throughout that larger range. In particular, the constants in (1) do not resolve the coefficient of $q D$ when the dimension is unrestricted.

The proof is analytic. Besides elementary probability it uses Nazarov's inequality and the Prékopa-Leindler inequality. The accompanying computations illustrate the lower example. They do not enter the proof.

== Research record

OpenAI Codex (GPT-6) developed the argument and drafted the text. A fresh Codex (GPT-6) reviewer received the theorem and proof alone. It checked the angular spread estimate, the interpolation, the summation and the lower construction. The review did not certify priority or the cited results. The human author selected the research direction and organized the work. Human expert review: None yet.

== References
#refs("en")

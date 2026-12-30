#import "layout.typ": *
#import "diagram.typ": flow, tags, quarters
#show: setup.with(title: "The Cost of Reusing Local Distances in Ordered Shortest-Path Recursion")

#first([The Cost of Reusing Local Distances \ in Ordered Shortest-Path Recursion], [
  How much can an ordered recursion save by keeping every previous search result? We study sparse directed graphs on which each stored real value can be reused for free. Each ordinary call passes the vertices lying on long paths of its returned shortest-path tree and supplies tentative prices in regions reached by a competitive entry. Fix $0<epsilon<1$ and $2 <= k <= R <= n^(1-epsilon)$, and let $C$ and $A$ count comparisons and additions. With one register per represented value, no substitute payments, and the prefix condition of Section 1, the hard distribution gives $(C+n)(A+n)=Omega_(epsilon)(n^2 log n)$. With up to $p$ registers per value, $log p=o(log log n)$, and the endpoint competition rule of Section 1, even allowing either rule or the specified payments $E$ per call, $C+A+E+n$ cannot be $O(n (log n)^(1\/2-c))$ for any fixed $c>0$. Both bounds concern always-correct algorithms in the comparison-addition model. They concern these search rules. Computing final distances alone can be easier.
])

== The cost of changing an entrance

A distance interval can be so wide that a tentative route into a region is visible long before the shortest route arrives. When the interval shrinks, a different entrance can become the cheapest available one. The same vertices are still there, but prices from the old entrance may cease to be useful.

#align(center, flow())
#note[*Figure 1.* With direct offers of 18 and then 12, a walk from the earlier entrance reaches $x_3$ too late to qualify. A table relative to $x_1$ cannot by itself supply the new prices. The numbers are illustrative. Reverse arcs are omitted.]

== What the bound adds

An earlier ordered-recursion bound #link("https://github.com/yeohj0710/ai-found-math/tree/main/studies/ordered-shortest-paths")[#text(weight: 650)[[1]]] charges separately for visits at different calls. Here we can instead count actual arithmetic even with unlimited sharing. Also, a short side branch of a large tree component may stop. The proof must account for this possibility before it can extract a comparison bound.

Our example leaves the final tree unchanged over the entire distribution. A traversal with the tree supplied takes linear time for the distance vector. The lower bound instead concerns the extra work of maintaining tentative prices before the final route is available at a boundary.

#pagebreak()
#sec(1, [The search conditions])

Fix $0<epsilon<1$, write $L=log_2 n$ and use base two for all logarithms unless indicated. Let $2<=k<=R<=n^(1-epsilon)$ be integers. The input is a directed graph with positive real lengths, distinct distances $d(v)$ from $s$, and a unique shortest-path tree $T$.

== Ordered calls

A finite ordered rooted tree has nonempty vertex sets $U_X$ as labels. The root contains everyone. The children of $X$ are disjoint subsets of $U_X$. Every distance in an earlier child is smaller than every distance in a later one. Each call is of one of these types.

- #label[Base.] The call determines the distance order of its vertices and has no children.
- #label[Ordinary.] Every vertex lying on some directed path of $k$ vertices in $T[U_X]$ belongs to a child. All other vertices may stop, even in the middle of the distance order. An ordinary call can have no children.

For fixed topology, identifiers, coins and supplied tree, the comparison transcript determines the entire hierarchy and base orders by termination, possibly implicitly. Free discrete data are fixed across both hidden permutations of Section 2. The tree and the true distances indexed by vertex may be supplied free. The order is not supplied. Only comparisons can pass information from real registers to discrete control, including address and literal selection. Real registers support copying, comparison and addition, with arbitrary mixed sums and fixed literals. Count all comparisons $C$ and additions $A$, including preprocessing.

== Entry walks and activity

In an ordinary call put $alpha=min_(v in U_X) d(v)$ and $beta=max_(v in U_X) d(v)$. An *entry walk* with head $x=u_1$ has the form
$ z,u_1,...,u_i, quad d(z)<alpha, quad d(u_j)>=alpha, quad 1<=i<=R. $
Its arrival price is $d(z)$ plus its length. Write $mu_(i)(v)$ for the minimum arrival price with at most $i$ arcs, taking an empty minimum as infinity. Direct offers are $pi=mu_1$. The reachable graph is induced by all vertices with finite $mu_R$, even outside $U_X$ and beyond $beta$. Its components ignore orientations.

#frame[
  A head $x$ is *active* if $k$ distinct vertices in $U_X$, including $x$, have entry walks of head $x$ such that every prefix ending at a vertex $v$ after crossing has arrival price $mu_(R)(v)<=beta$.
]

One competitive offer must have many consistent continuations. A union of unrelated small searches need not trigger this test.

== Numerical evidence

For each reachable component containing an active head, give prices at *any* $k$ distinct vertices of that component. They need not be the witnesses to activity. For each, use an entry walk to it. The value represented may be its full arrival price, its length from $z$, or just the length after the first arc. All tests below use *full arrival prices*, including $d(z)$ and the crossing arc.

- #label[One register.] At every prefix after crossing, the arrival price is at most the direct offer there. The represented value must occur in a register at some time.
- #label[Several registers.] Fix an integer $p>=2$ and put $h_star=min(R,ceil(64(p+1)log(2k)))$. At the final vertex $v$ require only an arrival price at most $mu_(h_star)(v)$. The value need only be expressible as a sum of at most $p$ registers that occur at any times. They need not coexist. The sum itself need never be formed.

#pagebreak()
== The two bounds

There is no charge for finding those registers, for reuse, for return volume or for depth. The walks and the choices of evidence need only exist. As an alternative, an ordinary call can pay $k f_X$, where $f_X$ counts components of $T[U_X]$ containing a directed $k$-vertex path, and need no prices. Let $E$ sum just these payments. Set $E=0$ for the purely numerical model.

#frame[
  #label[Theorem 1.] For all sufficiently large $n$ and every allowed $k,R$, one bounded-degree topology on $n$ vertices with a distribution of lengths forces, under the one-register rule with optional payments,
  $ (C+n)(A+E+n)=Omega_(epsilon)(n^2 L), quad C=Omega_(epsilon)(n L/k). $
  This gives worst-case expected cost $Omega_(epsilon)(n(sqrt(L)+L/k))$. On the promised family, for any integer $1<=r<=min(k,floor(L))$, one can attain $C=O(n L/r)$, $A=O(n r)$, $E=0$.
]

#frame[
  #label[Theorem 2.] Allow either numerical rule or payment, chosen independently at each ordinary call. For $p>=2$ with $log p=o(log L)$, a possibly different topology and distribution force
  $ C+A+E+n >= (c_epsilon n sqrt(L))/(2^(O(sqrt(log L log(2p))))). $
  This excludes every bound $O(n L^(1/2-c))$ for fixed $c>0$ on these costs.
]

Both results hold for each fixed always correct algorithm, including independent coins, except with probability $2^(-Omega_(epsilon)(min(n,(n/k)L)))$. Both graphs are simple, strongly connected and of bounded degree. Every vertex lies on a directed triangle. Each arc is uniquely shortest between its endpoints.

== Examples of the local rule

A sufficient implementation processes direct heads with offers at most $beta$ by size, contact or exhaustion. Suppose every reached vertex has a priced entry walk of at most $R$ arcs respecting direct offers. Reaching $k$ vertices by connected growth supports the component. A search can stop upon meeting a supported set, and can skip a head already in one. If exhaustion covers every vertex reachable from that head by the consistent walks of the activity test, an active head cannot exhaust small. This argument permits shared and precomputed searches.

A multisource calculation of all $mu_R$ up to $beta$ also qualifies under the several-register rule, even with short sums. Use the witnesses to activity themselves. Neither example is necessary. The hierarchy condition alone implies no such search requirement.

== Strategy

We use narrow intervals to count comparisons and wide intervals to find many changes of entrance. A packing argument limits how often different calls can count the same entrance. For several summands we additionally need a way to distinguish two routes from the contents of just one summand.

#pagebreak()
#set par(leading: .85em, spacing: .96em)
#sec(2, [The graph and its two hidden orders])

Let $N$ be the largest power of two at most $n/64$, $ell=log N$, and $H$ the largest power of two at most $epsilon ell/2$. Let $K$ be the least power of two at least $k$, so $k<=K<2k$. Take *anchors* $t=a K$ in $[0,N-2]$, numbering $M=floor((N-2)/K)+1=Theta(n/k)$.

Subtract $2N$ when describing all nominal distance keys. The source is $v_(-2N)$ on a spine through $v_(N-1)$, padded to the right to reach $n$ vertices. Keys are the indices. Use unit forward arcs and unit reverse arcs over every two steps. The *main spine* consists only of indices $0,...,N-1$. Gap $j$ lies between the keys at $j$ and $j+1$. Prescribed tree arc lengths are key differences.

== Hidden leaves

For each integer $h=ell-H-1,...,ell-2$, put $S=2^h$. Select the indices of residue $h-(ell-H-1)$ modulo $H$. In each aligned block of $4S$ main-spine positions, pair these indices in the first quarter with those in the third, by an independent uniform bijection.

#quarters()
#note[Positions are measured from the beginning of a block. Translating to any aligned block preserves the chosen residue, since $H$ divides $S$.]

For a pair $i arrow.r j_i$, attach a leaf $w_i$ to $v_i$ with key $j_i+3/5$. Add a return to $v_(i-1)$ of cost $10N$. A leaf here is a leaf of the shortest-path tree. There are $N/4$ leaves with distinct origins and distinct destinations. Each group has size $S/H$, an integer for large $n$, and $S<=j_i-i<4S$.

== A permutation of paths

At each $v_(-2N+1+a)$, $0<=a<M$, start a path of $k$ new vertices, called a tooth. Assign the teeth to the $M$ anchor gaps by an independent uniform permutation. At gap $t$, key number $r$ is $t+8/25+2r/(25k)$ for $1<=r<=k$. Add unit reverse arcs over every two steps along the path, counting its parent as position zero.

== Satellite entries

Take an integer $1<=D<=ell$ with $J=ceil(ell/D)<=floor(k/2)$. For Theorem 1 use $D=ceil(ell/floor(k/2))$. For Theorem 2 we set $D$ in Section 7. For $1<=j<=J$ put
$ L_j=K ceil(2^(min(j D,ell))/K)+j, quad delta_j=1+2^((j-1) D)/16. $

For each anchor $t$, create a satellite $y_(t j)$ for each $j$. At $i=t-L_j$ make it a child of $v_i$ with key $i+9/50$ and a return to $v_(i-1)$ of cost $10N$. All these indices $i$ are distinct, since $i equiv -j$ modulo $K$ and $j<=K$. Also $i> -2N$. Both the offsets and the arrival costs increase strictly with $j$.

#pagebreak()
#set par(leading: .65em, spacing: .76em)
== Two ways to use the same offers

Each anchor has a path region. Theorem 2 can add a separate grid region. Each region has a root entered from $v_t$ and ports numbered $1,...,J$. Satellite $y_(t j)$ has an arc to port $j$ of each region, with nominal arrival $t+delta_j$. The root has an exit of cost $40N$ to $v_(-2N+1+a)$ for $a=t/K$. The entrance from $v_t$, the satellite entries and this exit are the only exterior connections.

#label[The path region.] From $v_t$ go to the root $x_1$ and then through $x_2,...,x_(2k)$. Give $x_r$ key $t+r/(32(2k+1))$. Add unit reverse arcs over every two steps within this region. Port $j$ is $x_(J-j+1)$. From an older port the only way farther down the path goes through the newer, cheaper port.

#label[The grid region.] Section 7 gives the construction. All its vertices are forward reachable from the root. Every forward arc advances one layer. Every forward path, even including the entrance from $v_t$, costs less than $1/32$. Add a unit reverse arc along each internal two-step forward path without duplicates. Each vertex lies on an internal forward path of at least two arcs. There are at most $5k$ vertices, and the degree is bounded.

== Verification of the graph

We have $k M<=N+k$, $k=o(N)$ and at most $7k M$ vertices in regions, so there is room to pad to $n$. Distinct origins in each construction, distinct exit targets within each region type and the internal degree bounds give bounded degree. Each vertex is on a directed triangle. Overlapping directed triangles connect any forward path of at least two steps with its reverse arcs. Together with the returns and exits this gives strong connectivity.

Assign keys as specified, using forward distances from $v_t$ inside each region. Key differences never exceed arc lengths, and tight forward paths attain all the keys. All other ways into regions are strictly worse. In particular the true tree enters each region through $v_t$.

Every arc is uniquely shortest between its endpoints. For a forward arc in a region there is no other forward route advancing just one layer, and any reverse step costs more. A reverse arc changing layer by minus two has no alternative using just one reverse step and positive forward motion. Leaving the region costs more. The same two-step argument holds on a tooth with its parent and on the spine, since excursions returning at a different spine index need expensive returns or exits. Tree arcs with unique tree routes are immediate. A leaf return and a region exit are the sole ways out. A satellite return costs $10N$, its entry arcs each cost less than $4N$, and leaving a region costs $40N$. These inequalities settle its outgoing arcs as well.

== Perturbations and coefficient vectors

Break accidental ties. Conditional on the discrete permutations, independently perturb the lengths around a fixed tie-breaking choice, each uniformly in a small open interval. For fixed $n$ there are only finitely many required strict comparisons. Keep all positive nominal differences between simple path lengths positive and all errors on simple paths below $1/1000$, decreasing the intervals further as needed. Forward ties inside the grid can be resolved identically for all permutations, independently of both hidden orders. Thus the whole true tree topology is fixed and distances are distinct.

With permutations and coins fixed, expand every held value as a constant plus a nonnegative integral linear combination of arc lengths. This applies to the supplied keys as well. Almost surely an equality can only hold between expressions with the same coefficient vector. Any different vectors give an equality of probability zero by varying one coordinate where they differ. There are at most countably many finite histories, sums, literals chosen by discrete control and walks to consider. Each distinct nonzero coefficient vector at its first appearance comes from one of $O(n)$ supplied values or one addition. Copying and overwriting cannot increase this count.

#pagebreak()
#set par(leading: .87em, spacing: .98em)
#sec(3, [Wide intervals despite early stopping])

Fix the coins. First, two intact teeth in one call must both pass unless it is a base. Eventually some vertex of one separates from some vertex of the other, or a base orders them. Because their gaps are disjoint, this reveals their relative order. The transcript determines the tooth permutation, so has probability at most $1 slash M!$. At most $3^(c+1)$ transcripts have at most $c$ comparisons. As $log(M!)=Theta_(epsilon)((n/k)L)$, we obtain
$ C=Omega_(epsilon)((n/k)L) $
except with probability $2^(-Omega_(epsilon)((n/k)L))$.

== A leaf and its parent

Take any integer $32<=q<=H/8$. Put
$ u_0=2^(ell-H-1-q)>=N^(1-9epsilon/16)/2 . $
Then $u_0/(R+K)$ grows faster than any fixed power of $L$, uniformly. Ignore the at most $k$ origins with $i<k$. Follow $v_i,w_i$ through the calls as long as they are together.

In each such call the main spine present is an interval containing $[i,j_i]$. This holds initially. The interval has more than $k$ vertices. Each one lies on a directed $k$-vertex path in it, hence passes at every ordinary split. Ordered children cut the interval into consecutive pieces, possibly empty. If the pair stays together, all intermediate keys must stay with it. When a nonempty piece starts at $a>0$, the key at $a-1$ precedes the whole call. It went to an earlier child at the split that removed it.

A base with the pair gives the gap exactly, as the last spine vertex preceding the leaf. There are two other cases.

#label[Early stop.] If the leaf stops at an ordinary call $X$, with left main-spine index $a$, then $i-a+2<k$. Otherwise a $k$-vertex path ends at the leaf. Thus $a>0$. Record $X,[a,a+u)$ with $u=S$. The interval lies inside the call since the spine runs through $j_i$, and $a-1<=j_i<a+5u$.

#label[Separation.] If the leaf passes to a different child $X$, it is later than the child of $v_i$. Write $b$ for the number of main-spine vertices in $X$. If $b=0$, the last preceding spine index gives $j_i$ exactly. Otherwise, with $a$ the first main index in $X$,
$ i<a, quad a-1<=j_i<=a+b-1 . $
Indeed $v_(j_i)$ passed and cannot be later than $X$, and $v_(a-1)$ precedes the leaf. For $b>=S/2^q$, record $X,[a,a+u)$ with $u=min(b,S)$. Again $a-1<=j_i<a+5u$, using $j_i-i<4S$ when $b>S$.

#pagebreak()
== How many witnesses must be wide?

Call the recorded intervals *wide witnesses*. Each has $u>=u_0$, $2^(h-q)<=u<=2^h$ and $d(v_(a-1))<alpha<=d(v_a)$, using the same definition of $alpha$ for a base. In particular an early stop supplies a witness even though a side branch can leave before its parent.

For a fixed transcript, every nonignored origin without a wide witness has at most
$ b/H+2 <= (S/H) 2^(1-q) $
possible destinations in its permutation group, using $b=0$ for an exact answer. This follows from the residue and $u_0/H arrow.r infinity$. The transcript determines which lists are narrow and their bounds.

If fewer than $N/16$ origins are wide, at least $N/8$ have these narrow lists. In a group of size $m'$ with $z$ narrow lists, at most $(m')^(m') 2^((1-q)z)$ assignments remain, even allowing repetitions. Divide by $m'! >= (m'/e)^(m')$, which follows by integrating $ln x$ up to $m'$. Multiply over independent groups. The probability of this transcript is at most
$ exp(N/4) 2^((1-q) N/8). $
This ignores restrictions on all other input values. Multiply by at most $3^(q N/64+1)$ transcripts with $C<=q N/64$. For $q>=32$ the result is $2^(-Omega(q N))$. A union over the integers $q$ gives the following simultaneous implication except with probability $2^(-Omega(N))$.
#frame[$ C<=q N/64 quad ==> quad "at least" N/16 "wide witnesses". quad (1) $]

#sec(4, [A packing across distance scales])

Assume the conclusion of (1). Bin the witnesses by $b'=floor((log u)/D)$. Within a bin consider the intervals in order of nonincreasing length. Keep one if disjoint from the intervals already kept in that bin. Assign each rejected interval to a kept one meeting it.

For a kept interval $[a,a+u)$ all assigned destination indices, its own included, lie in $[a-u-1,a+6u)$. Indeed for a meeting interval of length $u'<=u$, its index satisfies $a'-1<=j_i<a'+5u'$. Only $D+q$ scales can occur in the bin, since $b' D<=h<(b'+1)D+q$. Each scale contributes distinct indices of one residue modulo $H$. Thus the total assigned is at most $(D+q)(7u/H+2)$. As $u_0/H arrow.r infinity$, the kept lengths satisfy
$ sum u >= c (N H)/(D+q) . quad (2) $
Here and below $c$ can denote different positive constants.

#pagebreak()
== Distinct entrances in the packed intervals

For each kept interval take the anchors $t$ with $Delta=t-a$ satisfying
$ u/4<=Delta<=u/2, quad abs(Delta-L_j)> R+4 quad (1<=j<=J). $
There are $Omega(u/k)$ of them. Removed lengths total $O(J(R+1))$. Rounding to multiples of $K$ costs $O(J+1)$ more anchors. Both losses are negligible by the estimate for $u_0$. Associate to each such anchor the index
$ j=min { i : L_i>Delta }, $
which exists because $L_J>N$.

Within a bin, disjointness prevents repeated anchors. Across bins we have
$ 2^((j-1)D)<=Delta<2^(j D)+2K, quad 2Delta<=u<=4Delta . $
For $j=1$ the first lower bound holds because $Delta$ is large. Since $Delta/K arrow.r infinity$, the possible logarithms of $u$ for a fixed pair $(t,j)$ span at most $D+O(1)$. The same pair is counted only $O(1)$ times, regardless of split balance or the number of nested calls.

At one node $X$ all witnesses start at the same $a$. At most one survives per bin. Their lengths sum to at most $3b$ for its main-spine length $b$. The top occupied bin contributes at most $b$, and the smaller bin upper endpoints sum to at most $2b$ by a geometric series. Base sets are disjoint, so all kept lengths at bases sum to $O(N)$.

#sec(5, [Isolation of a changing entrance])

Consider an ordinary call $X$ with a kept interval and an anchor selected above. Every vertex of either region at $t$ belongs to $U_X$. All ancestors of $X$ have the spine from $a$ to $t+1$. Induct from the root. For each region vertex the tree path from $v_a$ through $v_t$ to it is present and has more than $k$ vertices. Thus it passes. Its key is between $v_t$ and $v_(t+1)$, so it stays in their child.

Project a spine vertex of index $i$ to $max(0,i)$, each satellite or leaf to its parent's projection, and everything else to zero. Each arc increases the projection by at most one. Every vertex of key below $alpha$ has projection at most $a-1$. Every reachable vertex therefore has projection at most $a-1+R$.

For indices at least $j$, satellite parent indices are below $a-R-4$, so these satellites are strictly before the cut. For the others the parent indices exceed $a+R+4$, so the satellites are unreachable. The vertex $v_t$ is unreachable too, and the exit goes strictly before the cut. Even ignoring orientations, a reachable component meeting this region is confined to it.

#pagebreak()
== New values from the path region

An entry walk to this region must enter directly from a satellite of index at least $j$ and cannot leave. Port $j$ has the least arrival at entry. Its nominal price satisfies
$ t+1+2^((j-1)D)/16 <= t+1+Delta/16. $
The next older price, if any, exceeds it by at least $1/16$ before perturbation, hence by more than $1/16-2/1000$ after it. Thus a shortest forward path from port $j$ costing less than $1/32$ and using at most $R-1$ arcs gives an optimal entry price at its endpoint. These prices lie below $beta$, since $v_(a+u-1)$ belongs to the call. The strict margins absorb perturbations.

In the path region the port and its next $k-1$ vertices certify activity. Suppose the one-register rule holds. At most $J$ vertices of this component can be at or before the port. At least $k-J>=k/2$ different priced endpoints lie farther along. An older entry would have to pass port $j$, because the forward step is one and the other internal steps go backward. Its arrival there would exceed the direct offer. Every such priced walk thus starts with the arc into port $j$.

#frame[
  Different triples of anchor, index and downstream endpoint force different coefficient vectors, even across calls.
]

For the length after the first arc, outgoing minus incoming multiplicities identify the port and the endpoint. For a length including that arc they identify the satellite and endpoint, or the source and endpoint in the absolute case. In the absolute case the satellite entry arc identifies the port as well. These start types are disjoint. Repetitions in a walk do not change its net imbalance. By Section 2 the distinct values count against $A+O(n)$.

#sec(6, [Payments and the product bound])

Write $b$ for the main-spine length of an ordinary call with a kept witness. Whenever an anchor $t$ and $t+1$ are in the interval, the tooth assigned to gap $t$ is intact. Indeed its $k$-vertex path passes in full to the child union and its bracketing keys keep it together at every step. Its parent is strictly before the cut. The teeth give distinct components in $T[U_X]$. Since $b>=u_0$ and $u_0/K arrow.r infinity$, we have $k f_X=Omega(b)$. The geometric sum in Section 4 bounds the total kept length at paying calls by $O(E)$.

Paying full return sizes suffices since $k f_X<=abs(U_X)$. Alternatively, visit vertices of keys at least $alpha$, giving the top of every required component at least $rho k$ vertices in its connected part of the visited set, ignoring orientations, for fixed $rho>0$. The top is nearest the tree root. Each tooth has no exterior neighbor except its earlier parent. The visits thus cover $Omega_(rho)(b)$ vertices. This alternative needs visits paid separately at the calls using it. The numerical rules do not.

#pagebreak()
== The comparison and addition tradeoff

For Theorem 1 each kept length at a numerical call gives $Omega(u/k)$ pairs and at least $k/2$ values per pair with bounded pair multiplicity. Add the contributions of base and paying calls in (2). On the event (1) we obtain
$ C<=q N/64 quad ==> quad A+E+n>= c (N H)/(D+q). quad (3) $

Take $q=max(32,ceil(64C/N))$. If $q>H/8$ then $C=Omega(N H)$ and the product follows immediately. Otherwise $D=O(1+L/k)$. On the tooth ordering event, $D+q=O_(epsilon)(1+C/n)$. Equation (3) proves the product. A union of the failure events gives the stated probability. All estimates are uniform for fixed coins. Average over those coins to obtain the randomized conclusion and an input attaining at least the corresponding expected cost. The arithmetic-geometric mean inequality and the separate comparison bound give the rate. For large $n$ the additive linear term is absorbed.

== A matching construction on the promised family

Here the topology and indexing are known. Compute the true keys by tree traversal if necessary. Sort the teeth by initial keys in $O((n/k)L)$ comparisons to recover the assignment. Cut at $v_0$ and $v_N$. The initial and last parts have prescribed order and become bases. The root has no earlier key, hence no entry walk.

In the main part split the $N$ gaps by aligned subdivisions of arity at most $2^ceil(ell/r)$ down to one gap. Each node uses its left endpoint inclusive and right endpoint exclusive, omitting leaves already stopped. A leaf stops at its first ordinary node without its parent, where it is isolated in the returned tree. Everything else passes. Single-gap nodes are bases with known order and at most one leaf. A leaf's scale determines its separating level. First and third quarters agree on the bits before the block's leading varying bit and disagree on it. Until separation it follows its parent. A binary search among cuts at departure costs $O(1+ell/r)$ comparisons. Thus $C=O(n L/r)$.

For a main node starting at $a$, direct heads in its set can only be $v_a$, detached leaves, beginnings of teeth and ports offered from parent indices below $a$. A detached leaf has no continuation. A tooth supplies its $k$ true prices. All node vertices reachable by walks headed at $v_a$ are true descendants with their tree paths present. Such a walk cannot reach a negative parent or a leaf of an earlier vertex. If $v_a$ is active, take a tree prefix of $k$ descendants including $v_a$, with at most $k$ arcs counting the crossing.

In each region only the least directly offered index can be active. From an older one any continuation through that port loses to its direct offer. Fewer than $k$ vertices precede it. From the least offered index price $k$ vertices forward including the port. No later vertex on the path has a direct offer. This uses $O(k)$ additions per anchor per depth. Since $k M=O(n)$ and depth is $O(r)$, we obtain $A=O(n r)$.

#pagebreak()
#sec(7, [Several summands per tentative value])

Put $b_0=ceil(sqrt(L))$. If $k<b_0$, use the path-region graph. The tooth comparison bound alone suffices. Now assume $k>=b_0$. Choose
$ d_0=floor(sqrt((log b_0)/(log(2p)))), quad m=B^(d_0), $
where $B$ is the largest power of two satisfying
$ 2048 p d_0 (2p B)^(d_0+1)<=b_0 . $

Eventually $d_0>=1$ and $B>=2$ since $log p=o(log b_0)$. Testing $2B$ gives
$ log(b_0/m) <= (log b_0)/(d_0+1)+d_0 log(4p)+log(2048 p d_0)
  = O(sqrt(log b_0 log(2p))). $
Use $D=ceil(ell/m)$ for both regions, so $J<=m<=floor(k/2)$. Let $lambda$ be the largest power of two at most $b_0^(-1) k$.

== A layered grid

Use the least power of two $r_0>=p B$. There are $p d_0$ updates, each changing one coordinate to any allowed integer. The coordinates are updated in order for $p$ full sweeps. The states before and after each update belong to $lr({0,...,r_0-1})^(d_0)$. At the start and after each sweep put a *tagged arc* at each state, splitting it into an input and an output. A path passing that state must use the tag. Permitted external initial and final vectors are $p a,p z$ with $a,z in {0,...,B-1}^(d_0)$.

Use complete binary out-trees from old states and reversed binary in-trees to new states with $r_0$ leaves each. A matching arc connects the corresponding leaves for each transition. Its outgoing leaf specifies the new coordinate, its incoming leaf the old one. A transition uses $2log r_0+1$ arcs. Remove vertices and arcs lying on no forward path between permitted external states. Before pruning there are fewer than $4r_0$ tree vertices per old state per update and at most two copies of each layer state. Thus at most $12p d_0 r_0^(d_0+1)<=b_0/128$ vertices suffice.

== Identification by two tags

For the moment each forward arc has cost one. Add $(b-a')^2$ on a matching arc changing a coordinate from $a'$ to $b$. All paths between fixed external endpoints have the same base cost. In coordinate $j$ the increments $c_i$ sum to $p(z_j-a_j)$. Their sum of squares is minimized uniquely when all equal $z_j-a_j$, by summing $(c_i-(z_j-a_j))^2$. These choices stay between the endpoints and determine a unique forward path. Its tag at time $i$ has vector
$ (p-i)a+i z, quad i=0,...,p. quad (4) $
Any two tags at different times determine $a,z$. Subtract their equations and then solve for $a$.

#pagebreak()
#tags()
#note[*Figure 2.* For $p=3$, $a=1$, $z=4$, the successive tagged states of one coordinate are 3, 6, 9 and 12. The values 6 at time 1 and 12 at time 3 determine the increment 3 and both endpoints. Divisibility matters. With two sweeps, the optimal sequences $(0,0,0)$ and $(0,0,1)$ for unrestricted endpoints can share their first two states.]

== The second region

Use $lambda$ grids. From the region root a complete binary tree leads to $m$ ports, indexed by the initial vectors $a$. Choose $J$ different ones for the satellite entries. From each port a complete binary tree leads to the matching inputs in all grids. Identify leaves and inputs, with no extra edge when there is just one leaf. A path still passes the initial tag.

After the last tag of each permitted final state attach a complete binary tree with $W$ leaves, where $W$ is the least power of two at least $k/(lambda m)$. Its root is the vertex just after the last tag. Call all vertices of these terminal trees *bulk vertices*.

There are at least $k$ and fewer than $4k$ bulk vertices. Before the bulk there are at most
$ lambda b_0/128+2m+2m lambda < k/4 $
vertices, since $m<=b_0/2048$ and $lambda b_0<=k$. This fits Section 2. All forward arcs advance one layer. Rescale all forward costs by a common positive factor so every forward path, including the entrance from $v_t$, costs less than $1/32$. Add the unit two-step reverse arcs, the exit and the satellite entries as in Section 2. Internal forward indegree and outdegree are at most two, hence degree stays bounded. All vertices are on forward paths long enough for triangles. The perturbations preserve the unique forward optimum for each permitted pair.

== The local horizon

A forward route from a satellite through its port to a bulk vertex has at most
$ 1+log lambda+(p+1)+p d_(0)(2 log r_0+1)+log W $
arcs. This is at most $64(p+1)log(2k)$ since $d_0 log r_0<=log b_0$, $r_0>=2$, $lambda<=k$ and $W<2k$. It is also at most $k$ for all large $n$, uniformly for $k>=b_0$, since $p=b_0^(o(1))$. Thus it is at most $h_star$.

In a kept interval at a several-register call, Section 5 applies to this region of each selected anchor $(t,j)$. Port $j$ and the bulk certify activity. Optimal forward paths from that port fit the horizon and every prefix is optimal. Older offers and paths with a reverse arc cost more. The port's reachable component is confined to the region.

#pagebreak()
== A register that cannot serve a different pair

At least $3k/4$ represented vertices are in the bulk. Each terminal tree has fewer than $4k/(lambda m)$ vertices. Thus we have $Omega(lambda m)$ different pairs of a grid copy and a final vector. On the bulk, the short-walk minimum equals the minimum over all entry walks. Every qualifying walk therefore uses the current port and the unique forward optimum for the corresponding external pair. Even after dropping the first arc the length contains all $p+1$ tags.

#frame[
  Expand any certifying sum of at most $p$ held registers. Its nonnegative integral coefficient vectors add up to the exact arc multiplicities, by Section 2. Some summand contains two tagged arcs at different times. They identify the anchor, grid copy and, by (4), both the port and the final vector.
]

The same coefficient vector cannot serve in this role for a different tuple. A register may hold a disconnected sum, and the grouping into summands is unrestricted. At least $Omega(lambda m)$ different nonzero vectors are needed per distinct pair $(t,j)$ counted this way.

== Completion of Theorem 2

Take $q=m$, eventually in the range of (1). If $C>m N/64$, the result follows from the estimate for $m$. Otherwise (2) yields total kept length $Omega_(epsilon)(n m)$, since $H=Theta_(epsilon)(L)$, $m<=b_0$ and $D+q=O(L/m)$. Bases use $O(n)$. Consider the three possibilities for a constant fraction of the remaining total.

- Paid calls give $E=Omega_(epsilon)(n m)$.
- One-register calls give $A+O(n)=Omega_(epsilon)(n m)$ by the path region.
- Several-register calls have bounded pair multiplicity and give
  $ A+O(n) = Omega_(epsilon)(n m (lambda m)/k)
             = Omega_(epsilon)((n m^2)/b_0). $

The estimate for $m$ proves Theorem 2. The rule used can depend on the whole run. Neither the transcript argument nor the packing has to guess it.

== Why the full arrival test matters

Testing just a suffix against an absolute arrival bound would admit old prices. The farthest satellite, of index $J$, precedes every main cut in the matching hierarchy. Its port can reach the downstream vertices with cheap relative lengths, regardless of the distance to the port. Such values, for instance those at the port and the next $k-1$ vertices, could be stored once per region. The test in Section 1 includes the prefix and the crossing arc even when the register represents only the suffix.

#pagebreak()
#sec(8, [Scope and sources])

The lower bound permits arbitrary preprocessing in the stated model, counts all its comparisons and additions, charges no copies and leaves access to earlier numerical results free. The several-register bound also leaves the final addition of those pieces free. Its cost is a loss of $2^(O(sqrt(log L log(2p))))$ in the lower bound and a possibly smaller bound on the final arrival, obtained by comparing with walks of at most $h_star$ arcs, with no tests at earlier vertices. For $R>h_star$ neither walk condition implies the other in general.

Three restrictions are material. Child order is a discrete output, vertices on long tree paths must pass in ordinary calls, and every such call needs one of the local guarantees or the corresponding paid work. An algorithm that defers provisional distances can avoid these hypotheses. The supplied tree already suffices for a linear-time traversal to compute the final distances in this family.

== Earlier work

#num([1]) HyeongJun Yeo. #link("https://github.com/yeohj0710/ai-found-math/tree/main/studies/ordered-shortest-paths")[#emph[A Square-Root Log Barrier for Ordered Shortest-Path Recursion]]. Sections 2 to 5. Public research study, no peer review claimed.

The aligned hidden permutations and the separated-leaf argument originate there. In the present proof an early stop needs a separate witness and an interval packing limits repeated use of an entrance. The numerical lower bound does not assign a fresh cost to each occurrence of a returned vertex.

#num([2]) Adrian Kosowski, Przemysław Uznański and Laurent Viennot. #link("https://doi.org/10.1145/3293611.3331625")[#emph[Hardness of Exact Distance Queries in Sparse Graphs Through Hub Labeling]]. PODC 2019, peer-reviewed conference paper. Also #link("https://arxiv.org/abs/1902.07055v3")[arXiv:1902.07055v3].

Their layered grid and squared increments are the starting point of Section 7. We use several sweeps, divisible endpoints and the coefficients of arbitrary sums of registers.

#num([3]) Ran Duan, Xiao Mao, Xinkai Shu and Longhui Yin. #link("https://doi.org/10.4230/LIPIcs.ICALP.2026.81")[#emph[A Faster Directed Single-Source Shortest Path Algorithm]]. ICALP 2026, peer-reviewed conference paper. Algorithms 2 and 3 motivate the size, contact and ordered-return examples in Section 1.

#num([4]) Bin Cai. #link("https://arxiv.org/abs/2609.04825v1")[#emph[Beyond Distance Ordering: Resource Complexity and Universal Optimality of Exact Labeled Directed Shortest Paths]]. Preprint, arXiv:2609.04825v1. This studies comparisons and additions for the final labeled distances.

#num([5]) Valery (Binyamin) Grishin and Aryeh Lev Zabokritskiy (Yohananov). #link("https://arxiv.org/abs/2611.26453v2")[#emph[Improved Bounds for Directed SSSP in Sparse and Intermediate-Density Graphs]]. Preprint, arXiv:2611.26453v2.

#num([6]) Jerry Yao-Chieh Hu and Zhao Song. #link("https://arxiv.org/abs/2611.36521v1")[#emph[Fixed-Depth Bootstrapping for Directed Shortest Paths]]. Preprint, arXiv:2611.36521v1.

Items 5 and 6 report the sparse upper bound $O(n sqrt(log n)(log log n)^(1/4))$ in the comparison-addition model.

The proofs use no theorem from these sources. We make no claim that a particular implementation satisfies the numerical hypotheses just because it uses ordered recursion.

#import "layout.typ": *
#show: paper.with(title: "A Square-Root Log Barrier for Ordered Shortest-Path Recursion")
#opening([A Square-Root Log Barrier for \ Ordered Shortest-Path Recursion], [
  Consider comparison-addition algorithms for directed shortest paths with disjoint child returns in distance order. Each component of the returned shortest-path forest containing a directed path on $k$ vertices passes in full, unless a base call sorts its output. For $C$ real comparisons, total return size $M$ and $L=log_2 n$, we prove $(C+n)M=Omega(n^2 L)$. Even on bounded-degree digraphs with overlapping triangles, paying for returns or for the fresh connected searches of Section 7 forces $Omega(n sqrt(L))$ time. Searches may merge. On a supplied shortest-path tree the product bound is tight, and explicit hierarchy construction takes $Theta(n(sqrt(L)+L/k))$ time. Applications to four algorithms assume the return guarantees in the cited papers.
])

= Which choices force the exponent?

Reporting the distance to each vertex need not reveal the order of the distances. Yet when two vertices return in different children, their order is certified even if neither child sorts its answers.

A narrow interval for a vertex separated from its parent may reveal many bits. A wide interval may force many other vertices through another call. Our construction makes both costs visible on one input, without assuming independence between levels.

== Consequences for algorithm design

Write $L=log_2 n$. Let $D$ bound the number of edges on a path of recursive calls. Suppose a call must delegate each connected piece of its returned shortest-path forest that contains a directed path of $k$ vertices. A base call may instead give the order of its answers.

- For $1 <= D = o(L)$, the recursion needs $Omega(n L/D)$ comparisons in the worst case. This holds even for implicit sets and arbitrary reuse of past comparisons.
- At any depth, reading every returned vertex at every call forces $Omega(n sqrt(L))$ time. Section 7 also gives a sufficient search cost that permits different pieces to share discoveries.
- A separate $Omega((n/k) log(n/k))$ comparison cost persists at every depth. Here and below $2 <= k <= n^(1-epsilon)$ for fixed $0 < epsilon < 1$.

#v(4pt)
#block[
#set text(size: 10.25pt)
#table(
  columns: (2.05fr,1.13fr,1.13fr,1.19fr),
  fill: (_, y) => if y == 0 { shade } else { none },
  table.hline(stroke: .58pt + rule),
  [*Outer recursion*], [*Threshold*], [*Depth*], [*Comparisons*],
  [Duan et al. (2025)], [$L^(1/3)$], [$L^(1/3)$], [$n L^(2/3)$],
  [Duan et al. (2026)], [$sqrt(L/lambda)$], [$sqrt(L/lambda)$], [$n sqrt(L lambda)$],
  [Grishin and Zabokritskiy \ Hu and Song], [$sqrt(L) lambda^(-1/4)$], [$sqrt(L) lambda^(-1/4)$], [$n sqrt(L) lambda^(1/4)$],
  table.hline(stroke: .58pt + rule)
)
#note[Orders of growth on sparse inputs, with $lambda = log_2 L$. The last column gives lower bounds for the return specifications and schedules identified below.]
]

Sections 6 to 8 identify the relevant steps in four algorithms. The bounds concern their ordered returns. Computing distances alone need not reveal this order.


#pagebreak()
= The comparison and traversal bound

Give each reachable vertex its true key, the distance from the source with consistent tie breaking. On a chosen shortest-path tree $T$, keys increase strictly down tree paths. Our inputs already have distinct distances. A component of $T[U]$ means a connected component after forgetting edge directions. Each component has a unique vertex nearest the root in tree depth, called its top.

== An ordered hierarchy

Use a finite ordered tree with nonempty vertex sets as labels. The root label is $V$. Write $U_X$ for the set at a node $X$. Its children are disjoint subsets of $U_X$, ordered so that every key in an earlier child is smaller than every key in a later child. Unary steps may repeat a set. Use the following single requirement at every node, leaves included.

#block(inset: (left: 12pt, right: 5pt), stroke: (left: 1.5pt + accent))[
  #tag[Delegation.] Each component of $T[U_X]$ containing a directed path of $k$ vertices lies entirely in the union of the children.
]

Other vertices may stop in any positions between returned keys. The algorithm need not label them as a separate set. Write $f_X$ for the number of components in the rule, and put
$ M = sum_X abs(U_X), quad G = k sum_X f_X <= M. $
We count real comparisons in $C$. Real data are opaque, with addition and comparison. Once the topology, identifiers and coins are fixed, only ternary comparison outcomes can affect discrete control, addresses and the hierarchy, including the stated child order. The full discrete information must be determined by termination. The hierarchy may be implicit. Merely being able to order its sets after the fact is insufficient.

#boxthm([Theorem, tree case.], [
For fixed $0<epsilon<1$, all sufficiently large $n$ and any integer $2<=k<= n^(1-epsilon)$, there is a fixed rooted out-tree of outdegree at most two and a finite distribution of positive weights with distinct distances such that the following holds for each fixed always correct algorithm producing an ordered hierarchy. We have
$ (C+n)(G+n) >= c_epsilon n^2 L $
except with probability $exp(-Omega_epsilon(n))$. Separately, on the same distribution,
$ C >= c'_epsilon (n/k) L $
except with probability $exp(-Omega_epsilon((n/k)L))$. Probabilities include independent algorithmic randomness. Both statements hold even with the true keys supplied.
])

== From a product to a time bound

The first assertion also holds with $M$ in place of $G$. A depth bound $D$ gives $M<=n(D+1)$. If $D=o(L)$ the additive $n$ in the comparison term is absorbed. If time pays for $C$ and at least a constant times $G$ up to $O(n)$, the arithmetic-geometric mean inequality gives $Omega_epsilon(n sqrt(L))$ time. The same holds when it pays for $M$. Averaging gives the worst-case expected bounds, with the worst case taken over allowed inputs. All constants may depend on $epsilon$.

The class permits arbitrary branching, data-dependent cuts and unequal depths. It imposes no restriction on which pairs of real sums are compared. Any smaller local threshold implies the delegation requirement at $k$. The cost $G$ uses the fixed $k$ itself, so a fresh scan up to a smaller threshold alone need not cover it.


#pagebreak()
= One tree, two kinds of hidden order

All logarithms have base two. Write $N$ for the largest power of two at most $n/8$, $ell=log N$, and $H$ for the largest power of two at most $epsilon ell/2$. Thus $N=Theta(n)$ and $H=Theta_epsilon(L)$. Start with a unit path of $A=floor((N-2)/k)+1$ prefix vertices, then $N$ spine vertices $v_0,...,v_(N-1)$. The source is the first prefix vertex. The key of $v_i$ is $A+i$. Gap $j$ is the open interval between the keys of $v_j$ and $v_(j+1)$.

== Leaves at many distance scales

For each integer $h$ from $ell-H-1$ to $ell-2$, let $S=2^h$. Within $[0,N)$ use the positions congruent to $h-(ell-H-1)$ modulo $H$. In each aligned block of $4S$ positions, pair the selected positions in its first quarter with those in its third quarter by an independent uniform bijection. For a pair $i arrow.r j_i$, attach a single leaf $w_i$ to $v_i$ whose key is $A+j_i+1/2$. The group size is $R_h=S/H$, an integer for sufficiently large $n$. There are $N/(4H)$ origins per scale and $N/4$ leaves in total. The residue classes keep the origins distinct and
$ k < 2^h <= j_i-i < 2^(h+2). $

== Paths placed between spine keys

Attach one directed path of $k$ new vertices to each prefix vertex. Assign these paths to gaps $0,k,...,(A-1)k$ by an independent uniform permutation. In its assigned gap $t$ the path has successive keys $A+t+r/(3(k+1))$, $1<=r<=k$. They are strictly inside the gap and below its possible leaf. The edge weights are the positive key differences. The number of vertices used is $A+N+N/4+A k<=4N$ for large $n$. Pad to $n$ with a unit path after $v_(N-1)$. Throughout the proof *spine* means only $v_0,...,v_(N-1)$. No padding vertex is counted in a spine interval or its length. All choices have one topology and all distances are distinct.

#import "plot.typ": sketch
#align(center, sketch())
#note[*Figure 1.* The picture uses horizontal position for key order. The possible gaps narrow when a leaf separates from its origin. Every path whose two bracketing spine vertices stay in the later child must stay there as well. The two paths shown have different parents outside that child.]

== The cost independent of depth

Two intact attached paths in one set must both pass, by delegation. Finiteness forces some pair of their vertices, one from each, into different children. Their order gives the order of the two gaps. Thus a comparison transcript determines the permutation of all $A$ paths. It has probability at most $1/A!$ for fixed coins. There are at most $3^(u+1)$ transcripts of at most $u$ comparisons. Since $log(A!)=Theta_epsilon((n/k)L)$, this proves the second assertion for sufficiently small $c'_epsilon$.


#pagebreak()
= How a wide interval forces work

Fix the coins. The discrete transcript records all real comparison outcomes. For an origin $i$, follow $v_i$ and $w_i$ until they enter different children. While together, all spine vertices $v_i,...,v_(j_i)$ are present. Indeed they start together, and their path has at least $k$ vertices. Delegation passes the entire component, including the leaf. If the pair enters the same child, the intermediate keys force the path into it as well. This induction proves that a separation must occur.

== The list of possible gaps

Up to the separating split, each spine intersection on this path of calls is an interval. It starts as the whole spine. While the pair stays together this interval has at least $k$ vertices, so passes in full. Ordered children partition it into consecutive intervals, allowing children off the spine. This reasoning requires no convexity for arbitrary small sets elsewhere.

Let $Y$ be the child taking $w_i$, later than the child taking $v_i$. Let $b$ be its number of spine vertices. The last spine vertex in preceding children exists. Its index cannot exceed $j_i$, and $v_(j_i)$ passed and cannot be later than $Y$. For $b=0$ the preceding index gives $j_i$ exactly. Otherwise, if $a$ is the first spine index in $Y$,
$ a-1 <= j_i <= a+b-1, quad i < a. $
These are restrictions on every input with this transcript. No prefix vertex belongs to $Y$, since its key would precede that of $v_i$.

== Counting the leaves with a wide choice

Fix an integer $32 <= q <= H/8$. Call an origin at scale $h$ exceptional if $b>=2^(h-q)$. Otherwise its gap list, restricted to its permutation group, has at most
$ b/H+2 <= R_h 2^(1-q) $
members. Here $R_h 2^(-q)$ tends to infinity uniformly, since
$ b_0 := 2^(ell-H-1-q) >= (1/2) N^(1-9epsilon/16), quad b_0/(k+H^2) -> infinity. $

At a child $Y$ receiving exceptional origins we have $b>= b_0$. At scale $h$ their destinations are distinct, have one residue modulo $H$ and are within $2^(h+2)$ positions of $a$ because $i<a$. Thus their count is at most $min(b,2^(h+2))/H+2$. For $h<log b$ the powers $2^(h+2)$ sum to at most $8b$. For $h>=log b$ only $h<=log b+q$ can contribute, at most $q+1$ scales. Since $b>=2H^2$, the additive $2H$ costs at most $b/H$. In all, at most $(q+10)b/H$ exceptional origins use $Y$.

== The charge at that child

For every multiple $t$ of $k$ with $t,t+1$ in the interval of $Y$, the attached path in gap $t$ is still intact there. Induct down to $Y$. The path itself forces delegation at each prior node and the two bracketing keys keep it in their child. Its prefix parent is absent at $Y$. Thus it forms its own component. There are at least $(b-1)/k-1>=b/(2k)$ such paths, so $k f_Y >= b/2$. Summing over the *distinct* receiving children bounds the total number of exceptional origins by $2(q+10)G/H$.


#pagebreak()
= Completing the proof and attaining the bound

If $G <= N H/(16(q+10))$, at most $N/8$ origins are exceptional. At least $N/8$ other origins have short gap lists fixed by the transcript. In a group of size $R$ with $u$ such lists, at most $R^R 2^((1-q)u)$ assignments remain, even if repetitions are allowed in counting them. Divide by $R! >= (R/e)^R$ and multiply over the independent groups. Ignoring all restrictions on the attached paths only increases the probability. For this one transcript it is at most
$ exp(N/4) 2^((1-q)N/8). $
At most $3^(q N/64+1)$ transcripts use $C<=q N/64$ comparisons. Their combined probability under the displayed restriction on $G$ is at most $2^(-Omega(q N))$, since
$ 1/(4 ln 2)+(1-q)/8+(q log_2 3)/64 < -q/16 quad (q>=32). $
A union bound over the allowed integers $q$ gives failure probability $exp(-Omega(N))$.

Outside that event take $q=floor(N H/(16(G+N)))-10$. It never exceeds $H/8$. If $q<32$, then $G+N>N H/672$. Otherwise $G<=N H/(16(q+10))$ and $C>q N/64$, with $q=Omega(N H/(G+N))$. In both cases $(C+n)(G+n)=Omega(N^2 H)$. This proves the theorem for fixed coins. For an always correct randomized algorithm the support is finite, so almost every coin sequence terminates correctly throughout it. Average over those sequences.

== Sharpness on a supplied shortest-path tree

Here is an explicit construction costing $O(n(sqrt(L)+L/k))$. Put $d=min(k,ceil(sqrt(L)))$. Use unit-cost word indexing and round $L$ up for integer parameter choices. Compute the keys by tree traversal. Bottom up, give a vertex the value one plus the sum returned by its children. At $k$ or more, mark the vertex and return zero. Otherwise return the value. Disjoint sets of at least $k$ vertices pay for the marks, and every remaining unmarked component has size below $k$. Also mark every vertex with at least two child subtrees containing original marks. There are at most as many new marks as original marks, by counting branches in the union of paths to the marks. Now each unmarked component has at most two adjacent marks, one above and one below. Two below would have forced a marked branch point. Compute these adjacencies by traversals.

Sort the $t<=2n/k$ marks. Cut at the second and later mark keys, each cut placing equality on the right. Group consecutive buckets from the bottom in groups of at most $B=2^ceil(L/d)$, filling each group except possibly the last. This yields $h=ceil(log_B t)<=d$ ordinary subdivisions. At each step pass just the components containing a mark and split by the prescribed cuts. At a final bucket split the same way by comparison with its sole mark, separating equality. The terminal sets have no marks or are singletons, so no required component is left.

Whenever an unmarked vertex passes, it shares its bucket with an adjacent mark of its original unmarked component. Follow a path in the current component to the first mark. For each adjacency precompute the first subdivision separating their keys, testing the mark's successive buckets in $O(h+1)$ time. Find the vertex's departing child by binary search in $O(1+log B)$ time. Before that split it follows the mark. If the keys reach the same final bucket, only the terminal comparison remains. Thus at every passing step some adjacency supplies the choice, found in constant time. Marks follow their own prescribed paths. Scanning each level for components and listing the sets costs $O(n(h+1))$, also enough for fresh searches. Sorting costs $O(n(1+L/k))$. Hence $M=O(n d)$ and $C=O(n L/d)$, so even the product with volume has the stated order. The total time is $O(n(d+L/d))$, as claimed.


#pagebreak()
= Recognizing the hierarchy in an execution

Use the tree of completed *outer* recursive calls, including those returning only a partial answer. An interrupted local search used to prepare pivots is internal to its enclosing call. Let $T$ be the canonical shortest-path tree in that outer problem. With each bound $b$ and source set $S$ associate
$ T(b,S) = {v : "key"(v)<b " and the root path to " v " meets " S}. $
Ties, including ones created by degree reduction, use the same canonical order throughout. We use only the following properties of the outer algorithm.

+ The top call returns all vertices. A call entered with ceiling $B$ and sources $S$ returns $U=T(b,S)$ for some $b<=B$.
+ In a nonbase call let $P subset.eq S$ be the retained sources after pivot selection, before any groups shrink. The child returns are disjoint and strictly ordered by true key in execution order. Their union contains $T(b,P)$ and is contained in $U$. The top of every component of $T[U]$ with a directed $k$-vertex path has a retained ancestor, possibly itself.
+ A base call is childless and determines a true-key order of its returned vertices. The transcript determines the returns, their chronology and these base orders.

Here and throughout a vertex counts as its own ancestor and descendant. These conditions suffice even if the child union is interleaved with the rest of $U$. If $x$ lies in $U$, all descendants of $x$ with keys below $b$ lie there together with their paths from $x$. A component top belongs to $S$, since any strict witnessing ancestor would be in the same component. A retained ancestor puts the entire component in $T(b,P)$. Thus delegation follows. Give each base call singleton children in its known order and omit empty sets. This adds at most one level and $n$ occurrences, and no comparisons. All base calls together contribute at most $n$ to $G$ since their sets are disjoint.

== Why a large component keeps a source

Call a source complete if its current label is its canonical optimum. Suppose at entry each target in $T(B,S)$ has a complete ancestor in $S$. Then a component top $x$ of $T[U]$ is complete, since it has no strict ancestor in $S$. It suffices that discarding a complete source requires an exhausted search with fewer than $k$ vertices containing all its canonical descendants below $B$. This cannot happen for the top of a required component. The test concerns the search from $x$ itself. Membership in a union of many small searches alone gives no size bound.

== When fresh searches cost at least $G$

On an out-tree suppose a nonbase call starts an empty forest. Searches grow downward from sources. They add their discoveries to the forest on reaching size $k$ or first touching the forest, and only then. Sources already in the forest may be skipped. Other searches exhaust under the preceding rule. In the descendants of a required component top, some search must add to the forest, since the top cannot exhaust small. No outside search can enter this subtree, as no strict ancestor is a source. Its earliest addition therefore cannot be a contact and must reach $k$. Different tops have disjoint subtrees. This pays the charge if discoveries cost constant work each, charged separately across calls. Cross edges need a separate argument. The comparison bounds use no search charge.


#pagebreak()
= Sparse digraphs with overlapping triangles

On a general graph the search from a component top may stop almost at once by meeting an earlier search. Several tops may even share a single tree of discoveries. We now count each discovered vertex only once per call, regardless of how many searches use it.

== The search condition

Use the ordered calls of Section 2. Allow a childless base call to give its own order in lieu of delegation, as in Section 6. Every other call must delegate, including one that happens to have no children. For a nonbase call $X$ with a nonempty return, let $a_X$ be the smallest true key in $U_X$. Fix $0<rho<=1$.

#block(inset: (left: 12pt, right: 5pt), stroke: (left: 1.5pt + accent))[
  #tag[Search.] Among vertices touched at $X$ choose a set $D_X$ of true keys at least $a_X$. In the graph induced by $D_X$, ignoring orientations, each top subject to delegation must lie in a connected component of at least $rho k$ vertices.
]

Put $F=sum_X abs(D_X)$ over these calls. The set may include vertices beyond the returned cutoff. Touches outside it are unrestricted. A time bound using $F$ requires paying for distinct vertices separately across calls, up to a total additive linear term.

#boxthm([Theorem, digraph case.], [
With the parameters of Section 2, take any fixed $tau>0$. For every sufficiently large size $nu$ and $2<=k<=nu^(1-epsilon)$ there is a fixed simple digraph on $nu$ vertices with $16nu$ arcs and bounded degree. There is a finite distribution of positive weights with the following guarantees for each fixed algorithm. Section 2 holds with size $nu$ and $M$ in the product. Its failure bounds are $exp(-Omega_epsilon(nu))$ for the product and $exp(-Omega_epsilon((nu/k) log nu))$ for the separate comparison bound. Under the search condition we also have, simultaneously for every eligible choice of the sets $D_X$ in that run,
$ (C+nu)(F+nu) >= c_(epsilon,rho) nu^2 log nu $
except with probability $exp(-Omega_epsilon(nu))$. Even the exact keys and shortest-path tree may be supplied. Thus paying for comparisons and either volume or the stated searches forces $Omega_(epsilon,rho)(nu sqrt(log nu))$ worst-case expected time.
])

== Properties of these inputs

- The underlying graph has constant edge expansion. Every arc has its reverse and lies on at least two directed triangles with different third vertices. Each prefix and suffix of distance order stays strongly connected after deleting at most one vertex, whenever nonempty.
- Distances are distinct. Every arc is the unique shortest path between its endpoints. For a distance increase $Delta$ along that arc, possibly negative, its weight exceeds or equals $max(0,Delta)$ by less than $2tau$.
- On this single topology there are $2^(Omega(nu))$ distinct shortest-path trees in the support. The bounds persist under the port reductions specified below. These structural assertions concern the original graph.

#tag[Idea of the proof.] Each link used for expansion joins an original pair to a pair of smaller keys. These links disappear from the graph on keys at least $a_X$ at the calls used for counting. Other edges keep the remaining graph connected, but an incoming search must traverse the same sequence of positions that an outgoing search would need to reach it.

#pagebreak()
== The fixed graph

Write $nu=4n+1+u$, $0<=u<=3$. Build the tree of Section 3 on $n$ vertices, using $epsilon/2$ there so that $k<=n^(1-epsilon/2)$ for large $n$. Call the path of added padding vertices the tail. Apart from the last tail vertex there are $J=A+N/4<=n/8$ leaves. Match them by fixed identifiers to distinct tail vertices, possible since the tail has at least $4N$ vertices.

Index the originals $x_0,...,x_(n-1)$, root first. Make each an adjacent pair. Add guard pairs $z_0,...,z_(n-1)$. A link joins two pairs by all four edges between them. Use both directions of each edge. Link the original pairs along the tree and the $J$ leaf matches. Link successive guards. Include links $x_i z_i$ and form a clique on the members of $x_0,z_0$, a new source $s$ and $u$ new vertices.

== Cross links and the arc count

Choose four permutations of the indices so that for every set $I$ of $1<=r<=ceil(n/2)$ indices, the union of its images contains at least $r/32$ indices outside $I$. For independent uniform permutations the probability of some failure at size $r$ is at most
$ binom(n,r) binom(n,floor(r/32)) (33r/(32n))^(4r)
<= [e (32e)^(1/32) (33/32)^4 (r/n)^(3-1/32)]^r. $
Indeed all images would fit in $I$ enlarged by $floor(r/32)$ indices. Use sampling without replacement and $binom(n,v)<=(e n/v)^v$, whose right side increases up to $n$ with limit one at zero. The bracket at $r/n=1/2$ is below $0.46$. Thus for large $n$ it is at most $0.49$ throughout. The geometric sum is less than one.

Link $x_i$ to each image guard. This gives at most $5n$ cross links including the identity. For $0<=i<d$ join the first member of $z_i$ to the second of $z_(i+2)$. With $Z$ distinct cross links the arc count must satisfy
$ 4n+8(2n-2+J+Z)+8+u(u+9)+2d=16nu. $
Choose $d in {0,1,2,3}$ to make $Z$ integral, possible by parity. Then $Z=11n/2-J+O(1)$ lies between $5n$ and $6n$. Fill to $Z$ using cyclic offsets zero through five, skipping duplicates. Degrees stay bounded. Each link forms a four-clique with its pair edges. The source clique has size at least five. Each guard chord has both intervening guard vertices as common neighbors. This proves the triangle assertion.

== Expansion

In a set $W$ of at most $nu/2$ vertices let $f,a$ count full and partial cliques on $x_i,z_i$. Let $b$ count undirected boundary edges. We have $f<=ceil(n/2)$ and $b>=a$. At least $f/32-a$ distinct image cliques of full indices are empty, so $b>=f/32-a$ and $f<=64b$. Thus $abs(W)<=4f+3a+4<=259b+4<=263b$ for nonempty $W$, using connectivity.

#pagebreak()
== Distances and the random tree

Write $d(x)$ for the original key of $x$. Set $eta=1/(30(k+1))$. Give $s$ potential zero and the $u$ extra vertices potentials $j/5$ for $1<=j<=u$. On the first and second members of each pair use respectively
$ z_i : quad 1+i, quad 1+i+eta, quad quad x_i : quad 2n+d(x_i), quad 2n+d(x_i)+eta. $
Denote these values by $delta$. All are below $R=4n$. Original keys differ by at least $1/(6(k+1))$, so the two members of each pair are consecutive in this order.

In the tree $T$ use the $4+u$ arcs out of $s$. Go forward on each original tree link by a perfect matching, straight or crossed with equal probability, independently on all $n-1$ links and independently of Section 3. Use straight forward matchings on the guard path. Every nonsource has one parent and is reached. Below the source we have two copies of the original tree, two guard paths and the $u$ extra children. Thus $2^(n-1)$ trees occur.

No arc outside $T$ goes from an ancestor to a proper descendant. Unused forward arcs on matched links join distinct copies. Each leaf paired with a tail vertex is incomparable with it. Cross links, guard chords and pair edges join incomparable vertices. The remaining arcs point backward or join siblings.

== Weights without redundant arcs

For an arc with $Delta=delta("head")-delta("tail")$ set its weight to
$ w = cases(Delta & "on " T, max(0,Delta)+tau(1-Delta/(2R)) & "otherwise".) $
All tree arcs have $Delta>0$. On other arcs $abs(Delta)<R$, so the excess above $max(0,Delta)$ lies between $tau/2$ and $3tau/2$. Thus all weights are positive and the gap has the claimed bound. The reduced cost $w-Delta$ is zero on $T$ and strictly positive elsewhere. Telescoping proves that $delta$ gives the true distances and $T$ is the unique shortest-path tree.

For an arc outside $T$ any alternative path must use $q>=1$ arcs outside $T$. If the increases on its tree arcs sum to $t>=0$, the other increases sum to $Delta-t$. Thus the reduced cost of the path is at least
$ max(0,t-Delta)+q tau-tau (Delta-t)/(2R). $
This strictly exceeds the arc's own reduced cost $max(0,-Delta)+tau-tau Delta/(2R)$ whenever $q>=2$ or $t>0$. Otherwise simplicity forces the very same arc. For a tree arc the conclusion follows from uniqueness from $s$.

== Connectivity in distance order

In a prefix or suffix at most one pair is partial. Deleting one vertex still leaves a member of every full pair. In a prefix each remaining original reaches its root pair via earlier parents and each guard reaches $z_0$ via earlier guards. The initial pairs are linked, even if the deleted vertex is $s$. In a suffix follow later children to a leaf, use its link to the higher tail if needed, then follow the tail to its end. Each remaining guard has a link to an original. The source clique connects its remaining members in either case. All these edges are bidirectional.

#pagebreak()
== Projection onto one copy

Fix the matchings and coins. Represent the originals by the copy below the first member of $x_0$. This assignment is independent of the permutations of paths and leaves. In the following port implementation a vertex can also be replaced by a bounded-size directed cycle of zero-weight edges. Attach the arcs at their ports. Use a consistent canonical tree and order, increasing along tree paths and comparing numerical distances first. Require returns to contain the tree paths between any two of their vertices related by ancestry, as in Section 6. The transcript must determine the port layout.

In that case represent each chosen vertex by the port where its incoming tree arc arrives. Every shortest path to it projects to its unique original shortest path, passing through its ancestor representatives. No other representatives become ancestors. A projected tree path in a return lifts to a path in that return by the path requirement. Without ports each original tree edge already lifts directly.

Intersect returns with the representatives, drop empty sets and append ordered singleton children at bases. A projected component with a $k$-vertex path lies in one full component containing at least that long a path. Thus delegation holds. Section 3 gives the comparison bound independent of depth. The projected volume is at most $M+n<=2M$, proving the volume bound as well. All projection choices are fixed by the matchings and transcript.

== Why shared discoveries still cost enough

Take a later child $Y$ of Section 4 with $b>=8k$ projected spine vertices. It is an actual call. Its first true key exceeds that of the earlier representative $v_i$. Thus $U_Y$ and, for a nonbase call, $D_Y$ both miss the guards, source clique and original prefix. For each gap $t$ divisible by $k$ bracketed by spine vertices in $Y$, *both* copies of the attached path remain. Indeed each copy forces delegation by its own length, and the two spine representatives bracket both copies from the root down to $Y$. With ports this asserts membership of the incoming ports and hence their connecting tree paths.

#import "plot.typ": contact
#align(center, contact())
#note[*Figure 2.* One such path, shown without ports. Each line represents arcs in both directions. Earlier neighbors are excluded by the minimum key. In the remaining graph either copy can meet a search from elsewhere through the last pair.]

#pagebreak()
== Counting disjoint regions

The first represented vertex of this path, or its incoming port, is a component top. Its tree parent is in the absent prefix. The $k$ pairs of the path, including all their ports, form a region. In the graph on keys at least $a_Y$, every edge crossing the boundary in *either* direction has its internal endpoint at the last pair. All other external edges lead to the excluded prefix or guards. Inside the region each step changes position by at most one.

If $Y$ is nonbase, the connected piece of $D_Y$ containing the top either stays inside, using at least $rho k$ distinct vertices, or leaves by a path visiting all $k$ positions. The regions are disjoint even when all searches merge elsewhere. At least $b/(2k)$ paths are bracketed, so $abs(D_Y)>=rho b/2$. The base calls are disjoint and use at most $n$ representatives altogether. Summing over the distinct receiving children gives
$ sum_Y b_Y <= 2 F/rho+n. $

== The probability estimate

Set $W=F/rho+n$. For any $32<=q<=H/8$ every exceptional origin uses such a child, as $b_0/k$ tends to infinity. Section 4 now bounds the number of exceptional origins by $2(q+10)W/H$. This count and the short lists are fixed by the transcript once the matchings are fixed. Even if the choice of $D_X$ is not fixed by the transcript, the existence of a realization with $W<=N H/(16(q+10))$ forces at least $N/8$ short lists for that transcript.

Section 5 therefore applies with $W$ in place of $G$. Average over the independent matchings and coins. Since $nu=Theta(n)$ and $rho$ is fixed, this proves the claimed product with $F$. The same proof counts a port once per call if it lies in $D_X$. Boundedly many ports per vertex change the size only by a constant factor.

== What the two charges distinguish

Volume counts every occurrence of a returned vertex. The search charge counts only distinct vertices of the chosen sets in each call. It permits a search to stop on contact, any number of tops to share a component, and some discoveries to lie beyond the final cutoff. Neither cost follows just from a requirement to compute distances. An implementation that reuses entire results across calls may avoid paying for them again. The comparison bounds at prescribed depth or threshold require neither of these cost assumptions.

For example, if each call creates a new forest and writes each of its vertices at least once, the number of writes bounds $F$ whenever those vertices meet the search condition. One never has to charge $k$ new discoveries to a single search that stops at a contact. Conversely, a count of distinct vertices over the *whole execution* could never give the product argument above. It is at most $nu$ before port reduction, regardless of the depth.

== Related bounds

Grishin and Zabokritskiy #refn(6), Theorem 3.1, give a sparse $O(n sqrt(log n))$ guarantee when simple cycles below a growing length threshold in the underlying graph are vertex-disjoint. Here even triangles share an edge at every arc. Our bound concerns a fixed graph with random weights. Their Theorem 1.1 studies a random underlying graph with arbitrary weights.

Cai #refn(7) proves a tradeoff between comparisons and additions for labeled distances, and #refn(8) uses the best joint cost for a fixed topology as a benchmark. Our two resources measure the order exposed by a recursion and the work it performs on its intermediate sets. On our out-trees, a traversal computes all distances in linear time.

#pagebreak()
= Scope for directed shortest-path algorithms

We use the outer return guarantees stated in the four cited versions. The applications are conditional on these guarantees, including ordered, disjoint child returns. We do not need a charge for unsuccessful relaxations. The port argument of Section 7 applies to the degree reductions in #refn(1) (Section 2), #refn(2) (Section 2.1), #refn(3) (Section 5.1) and #refn(4) (proof of Theorem 3.32). In this section $n$ again denotes the full input size, before any port reduction.

== When a fresh forest meets the search condition

Suppose all source labels are below $B$ and every target in $T(B,S)$ has a complete source ancestor at entry, before selection. Labels dominate true keys and never increase. Consider a nonempty return $U=T(b,S)$. The least true source key is the minimum key $a$ in $U$ since some source lies below $b$. A source of least true key must itself be complete, having no strict source ancestor. Thus $a$ is also the least source label at entry.

Start with an empty forest. Process the sources in any order. Each search grows a connected set from a source. It adds that set on reaching $r$ distinct vertices or meeting the forest. Already included sources can be skipped. Other searches exhaust small, as in Section 6, with fewer than $r$ discoveries. Suppose $rho k<=r<=k$. A required top cannot exhaust small, so it is included. Every resulting connected component has at least $r$ vertices, because each new component starts that large and contacts can only merge components or enlarge them.

Use the forest vertices as $D_X$. For the key requirement it suffices that they all belong to $T(B,S)$. Alternatively suppose every vertex outside $T(B,S)$ of true key below $B$ is complete at entry. No vertex of true key below $a$ can then enter by an accepted relaxation from the growing set. Induct from its source. Tail labels are at least $a$, a candidate is no smaller, and such a head is complete and has smaller label. Under the same outside-completeness hypothesis, the search may instead admit a head even if the relaxation is rejected, provided the head's *current label* is at least $a$ when it is admitted. Testing the candidate alone is insufficient. For example, an outside head of true key one and label one could be probed with a candidate seven when $a=5$. A candidate test would retain it.

These observations also apply to a collection of connected groups of the stated sizes containing all required tops.

== Reading the rates on page 1

Choose an integer upper bound $k$ on the local threshold for all inputs of the given size and density, within a constant factor of the listed order. This fixes the hard distribution independently of any run. A smaller threshold still forces delegation at $k$. The forest argument uses also the lower bound $rho k$. With depth $O(1+L/t)$ where $t->infinity$ and $t<=L$, the projected volume is $O(n L/t)$. The two bounds give
$ Omega(n max(t,L/k)) $
expected comparisons on some input. Thus $o(n sqrt(L))$ comparisons require both depth and threshold to be $omega(sqrt(L))$. In each row on page 1 either term alone gives the indicated order.

These comparison lower bounds match the respective sparse time bounds reported in #refn(1) to #refn(4), subject to the specified return guarantees. They apply even when a program reuses search results or represents returns implicitly.

#pagebreak()
== Duan, Jiayi Mao, Xiao Mao, Shu and Yin (STOC 2025)

We use the numbering of #refn(1), arXiv v2. Algorithm 3, lines 4 and 10 to 12, selects pivots and accumulates recursive returns. Lemma 3.7 gives $U=T(b,S)$. In its proof, the equality establishing Remark 3.8 gives the $i$th child as the part of the pivot target in $[b_(i-1),b_i)$, using successive returned bounds. The starting bound is a lower bound on the entire pivot target. These intervals give the disjoint ordered union $T(b,P)$. The extra vertices from $W$ in line 22 may lie between them in key order. Algorithm 2 uses minimum extractions and retains an ordered prefix.

The pivot rule here uses relaxation rounds. The entry condition of Lemma 3.7 covers every incomplete vertex below $B$ by a complete source ancestor. For a component top $x$ of $T[U]$ it implies that $x$ is complete. Otherwise there would be a strict source ancestor. Every strict ancestor of $x$ is also complete by the same argument.

Algorithm 1, lines 12 to 16, either keeps every source or selects roots of tight trees with at least $k$ vertices after $k$ relaxation rounds. A tight edge realizes equality between the two labels after adding its weight. No strict ancestor of $x$ can enter the collected set. Indeed the earliest such arrival would have to be optimal since the ancestor is complete and all labels are feasible path lengths. Its predecessor would be another strict ancestor already reached, impossible as none is a source. Here we use the paper's consistent path tie rule. The tree paths are unique before port reduction. The canonical rule then excludes extra zero cycles.

Starting at $x$, every canonical descendant below $b$ within $k-1$ edges is reached with its optimum label. Induct along the path, using acceptance of equality at line 7. Line 15 includes every tight edge between collected vertices. In particular the canonical incoming edge of a reached descendant remains tight even when that descendant was also a starting source. Thus a component with a $k$-vertex path gives at least $k$ collected vertices below or at $x$ in its tight tree, even if that path starts lower down. Its root $x$ is retained. Line 14 of Algorithm 3 scans outgoing arcs of every vertex returned by a child. Each has an outgoing arc in our graphs, so these scans pay for $M$ up to the root. Lemma 3.12 uses $k asymp L^(1/3)$ and $t asymp L^(2/3)$.

== Duan, Xiao Mao, Shu and Yin (ICALP 2026)

Use the proceedings version #refn(2). The entry frontier in Lemmas 3 and 9, defined in Section 2.4 with empty processed set, gives every target a complete source ancestor before selection. Algorithm 2, lines 2 to 23, puts just the exhausted small roots in $Q$. The retained set is $S without Q$, the union of the original groups, including members temporarily hidden behind a representative. A complete top cannot exhaust small if it has a $k$-vertex path. On exhaustion the local minimum search reaches every canonical descendant below $B$, by induction along its path using Algorithm 1's equality rule. A forest hit or skipped root is retained.

Algorithm 3, lines 10 to 16 and 30, processes the children. Section 3.4, item 5, gives disjoint ordered returns. In Lemma 9 the first two loop invariants give a frontier for the original retained target and a lower bound on its residual labels. Observation 2(5) therefore puts all retained targets below the current cut into the accumulated child union. Each child returns below its own cut by Lemma 9. The successive cuts are nondecreasing by the frontier bound and minimum selection. Hence the union covers $T(b,P)$. It lies in the final return since line 38 only adds local vertices. In fact the first frontier invariant places the union inside the retained target, so it equals $T(b,P)$. Lemma 3 gives the top call.

Remark 5 places each retained group in a connected supporting tree inside $T(B,S)$. Lemma 12 with the local threshold as partition size gives at least that many vertices per tree. Their union meets the search condition. For fixed density 16 the stated degree parameter can be 4 for large $n$, so $t asymp sqrt(L log L)$ and $k=ceil(t/log t)$.


#pagebreak()
#tag[Boundary convention for #refn(2).] We use the exact return of Lemma 9 and the minimum-extraction order of Algorithm 4. A base return must separate the settled vertices from the residual queue after the last outgoing scan. A cutoff taken before that scan alone need not certify this, since the scan can insert a smaller key. Khobotov #refn(5) discusses this issue for the arXiv version. The conclusion concerns executions satisfying the stated guarantees. We do not assume the guarantees follow from every literal transcription of the pseudocode.

== Grishin and Zabokritskiy

In #refn(3) use the packed branch of Algorithm 1, line 20. The outer calls are ordinary calls of Algorithm 2. Its local capped invocations are excluded. At fixed density 16 the graph requires no padding, the simple graph has more than two active vertices, and the routing degree parameter in (29) is constant for large inputs. Lemma 8.1 then puts these inputs on the packed branch. In (31) the local coefficient $G_p$ has order $sqrt(log L)$, so the outer $T$ has order $sqrt(L)(log L)^(1/4)$, the retention limit $P$ has order $sqrt(L)/(log L)^(1/4)$, and the depth is $ceil((log N')/T)$ for routing size $N'$.

Theorem 4.1 gives the exact prefix. Condition (I1) gives complete source ancestors. In Section 5.2 the small completion from a complete source returns its canonical descendants below the bound as its own accepted output. By ($F'$) accepted vertices are retained during that search. So no required top can be in $Q$. The retained source set is $P_S=S without Q$. Appendix D, invariant (J1), identifies the child union as the prefix of this retained target. Equation (42) and the subsequent return argument give the individual child exactly the band from the old lower cut, inclusive, to its return cut, exclusive. This rules out duplication. Appendix D gives increasing base extractions as well.

Section 4.3 and ($F'$) give connected retained trees with size or contact stops. A rejected head may be retained outside the target. By (I2) and Lemma 4.2 such a head below $B$ is complete. The lower test in ($F'$) uses the minimum source label at entry, equal to $a$ above by (I1). This proves the search condition also for those heads.

== Hu and Song

In #refn(4), Algorithm 10, lines 16 and 17, calls Algorithm 9 at the outer tier. Line 5 of Algorithm 9 builds the forest with Algorithm 8. Follow only the recursive calls on line 15 of Algorithm 9 at that tier. Definition 3.9 gives complete ancestors and the priority of the forest and size stops over exhaustion. Lemma 3.12(a) puts every required descendant of a discarded complete source in its own attempt. This gives retention. Lemmas 3.11 and 3.13 place the discoveries inside the target and give connected supporting trees of at least the local threshold size. Thus the forest meets the search condition.

Lemma 3.21(a) gives the returned prefix. Steps 1 to 4 of its proof keep the union of child outputs equal to the growing prefix for the original $P^0=S without Q$. At the end of Step 2 each child source and every canonical descendant in its target lies outside the accumulated union. Step 3 returns exactly the remaining targets below the new cut, which is at least the previous cut. This proves disjointness as well as order. Step 4 adds the remaining local output. The level-zero argument gives ordered extractions. The outer optimum starts at the one source port, so canonical suffixes here are the source paths used in Section 6. In Theorem 3.32, the tests (13) pass for sufficiently large inputs, and $p asymp sqrt(L)(log L)^(1/4)$, $t=512p$, $k asymp L/p$.

== Limits of the conclusion

The table concerns the outer choices above. It does not give a lower bound on the cost of an individual queue operation, a capped search or every recursive shortest-path algorithm. Accelerating those operations alone cannot break the square-root exponent while keeping the ordered returns and the specified volume or search charges.


#pagebreak()
= References

#import "bibliography.typ": references
#references()

== Guide to the notation

#table(
  columns: (1fr, 4.4fr),
  table.hline(stroke: .65pt + rule),
  [$n$, $L$], [Original vertex count and $log_2 n$. A constant-factor change in size at bounded density preserves the orders of growth.],
  [$C$], [All comparisons of real quantities, including those in preprocessing.],
  [$M$], [Number of vertex occurrences in returned sets. A vertex contributes once for each call on its path.],
  [$G$], [Sum of $k$ per component containing a directed path on $k$ vertices, counted separately in each returned set.],
  [$F$, $D_X$], [Total size of the sets of discoveries chosen in Section 7, and one such set. Within a call a vertex counts at most once.],
  [$D$, $t$], [Depth bound in edges and logarithmic shrinkage parameter in the cited outer recursions.],
  [$S$, $P$, $U$], [Sources, initial retained sources and final return of a call. The child's position is taken from execution order.],
  [$B$, $b$], [Input ceiling and returned cut. The top-level ceiling is infinite.],
  table.hline(stroke: .65pt + rule),
)


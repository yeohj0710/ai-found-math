#import "layout.typ": setup, sec, label, frame, note, first, num, sea, amber, soft
#import "diagram.typ": bands
#let ko = false
#let title = "Steiner Hopsets on Unweighted Graphs with a Prescribed Number of Hops"
#show: setup.with(ko: ko, title: title)


#first(title,[
  We construct a connected unweighted graph of maximum degree three in which preserving exact distances within two hops needs $n^2$ edges up to a subpolynomial factor. The lower bound permits arbitrary auxiliary vertices and real prices. On this same graph we determine the edge exponent for every fixed hop limit $k>=2$. It is $1+1\/ceil(k\/2)$. The upper bound uses only original vertices. All walks of at most $k$ hops between the specified terminal lists must respect the lower bound on distance. A walk within $1\/4$ above the distance is required for only half or more of the ordered terminal pairs.
],ko:ko)

== Two sweeps of the same coordinates

#align(center)[#bands(ko:ko)]

#note[The upper bound groups consecutive changes from the same band. Reversing the second sweep places the two central changes in one group. For these four coordinates, two bands suffice to produce a three-hop route between the extreme layers.]

== Costs at a common vertex

Every short witness has a middle vertex. At any fixed position that vertex supplies one cost from each possible origin and one to each possible destination. If every available cross sum is at least the corresponding distance, only a limited number can also be within $1\/4$ above it, even for arbitrary real prices. We prove this by counting destination prefixes.

#note[The theorem concerns the size of a network serving many pairs. It gives no time bound for an unrestricted single-source algorithm.]

#pagebreak()

#sec(1, [The statement])

Write $L=log_2 n$ and $b_n=sqrt(L log_2 L)$. All logarithms are binary except $ln$. A hop is one arc or edge. For two disjoint terminal lists $s_a,t_z$ of the same size $m$, put $D(a,z)=op("dist")_G(s_a,t_z)$.

#label([Theorem.]) There is an absolute constant $c>0$. For each sufficiently large $n$ there is a connected simple undirected unweighted graph $G$ of maximum degree three on exactly $n$ vertices and two such terminal lists of size $m>=n\/2^(c b_n)$. The same graph and lists work for all integers $k>=2$. Write $r=ceil(k\/2)$.

#label([Lower bound.]) Let a finite network have these terminals, arbitrary auxiliary vertices and arbitrary real arc weights. An undirected edge counts as one edge and can be traversed in either direction. Suppose every walk of at most $k$ hops from $s_a$ to $t_z$ has length at least $D(a,z)$, and for each such pair there is one of length at most $D(a,z)+1\/4$ within that hop limit. Its total number of edges is at least 
$ n^(1+1\/r) / 2^(c b_n). $
 The same conclusion holds if the upper requirement is made for only half the pairs, retaining the lower requirement on all pairs.

#label([Upper bound.]) On the vertices of $G$ one can keep its edges and add edges of true metric length so that every pair of vertices has an exact shortest path of at most $k$ hops. The total number of edges is at most 
$ n^(1+1\/r) 2^(c b_n). $

In particular the lower bound applies to exact Steiner hopsets, where the original graph is retained and auxiliary vertices are permitted but no original distance can decrease. For fixed $k$ the same lower exponent holds for added edges alone since the original graph has $O(n)$ edges. Also $max D(a,z)<=2^(O(b_n))$, so for a sufficiently large absolute $c'$ the lower bound still applies with multiplicative stretch $1+2^(-c' b_n)$ and no underestimation. The bounds match in the exponent on this family. No upper bound for all graphs is asserted.

== Two-hop labels

For $k=2$, the result includes exact two-hop distance labels with arbitrary Steiner hubs. For each hub, one can store a real left price at any origins and a real right price at any destinations. Every available sum must dominate the distance, and some common hub must attain it. One arc per stored entry realizes these sums, so the number of entries must be at least $n^(2-o(1))$. Even if a single entry is shared between the two roles, two arcs per entry suffice. A quadratic upper bound holds on every graph by storing the full table. This counts entries. Choosing which hub attains the minimum is free.

#pagebreak()

#sec(2, [A counting lemma for coordinate prefixes])

Let $A,Z$ consist of words of length $d$ on an alphabet of size $B$, each set of size at most $m=B^d$. Let $E subset.eq A times Z$. For $1<=i<=d$, call the first $i-1$ letters the preceding prefix. Suppose that for every $i in {1, dots.c, d}$ and all subsets $A' subset.eq A, space Z' subset.eq Z$ with the words in $Z'$ sharing their first $i-1$ letters, the number of distinct 
$ (a,z_i), quad (a,z) in E inter (A' times Z') $
 is at most $P(abs(A')+abs(Z'))$, with $P>=1$. Then 
$ abs(E)<= (4 P)^d abs(A)+2 d P (2+ln m)abs(Z). quad (1) $

== Random sampling of destinations

To prove this, begin with the empty prefix. At a node with nonempty left and right sets $U,V$ and a common preceding prefix at step $i$, let $s_(a j)$ count the neighbors in $V$ of $a in U$ with letter $j$ at $i$. Let $N_t$ count the classes $(a,j)$ with $s_(a j)>=t$. Retain each word of $V$ independently with probability $1\/t$, for integer $t>=1$. A class of size at least $t$ is seen with probability at least $1-(1-1\/t)^t >= 1\/2$. By the hypothesis on subsets and linearity of expectation, 
$ N_t<= 2 P (abs(U)+abs(V)\/t). $
 Put $R=ceil(abs(V)\/abs(U))$. At most $4 P abs(U)$ classes have size at least $R$. The edges in smaller classes number at most 
$ sum_(1<=t<R) N_t <= 2 P (2+ln m)abs(V), $
 since $(R-1)abs(U)<abs(V)$ and the harmonic sum up to $m$ is at most $1+ln m$ by integration.

Discard these smaller classes. For each letter $j$ continue with the origins $a$ whose class $(a,j)$ was kept and the words of $V$ with next letter $j$. The relation at each child is the restriction of $E$ to its two sets. Skip empty nodes. At each depth the right sets are disjoint, while the sum of left sizes grows by at most a factor $4 P$ per step. After $d$ steps a nonempty right set is a singleton. Counting the remaining edges by the left sizes and adding all discards proves (1).

#pagebreak()

#sec(3, [A graph with independent matching lengths])

Take a sufficiently large integer $d$ and set 
$ b=ceil(d log(d+1)), quad B=2^b, quad W=2 B, quad m=B^d, quad h=log W, $
 
$ Q=B^2, quad sigma=d Q + 1, quad C=64 d^2 Q W^2. $
 Use layers $0,dots.c,2d$ of states in ${0,dots.c,W-1}^d$. The successive transitions change one coordinate in the order 
$ 1,2,dots.c,d, space d,d-1,dots.c,1. $
 In a change any new value, even the old one, is permitted. The graph is undirected. A forward transition increases the layer.

== Binary trees and matching paths

Split every state into an input and an output connected by a unit edge. For a transition, attach a complete binary tree with $W$ leaves to each old output, rooted at that output. Index the leaves by the new coordinate value. Attach such a tree to each new input with leaves indexed by the old coordinate value. Tree edges are unit edges. For each permitted change connect the two corresponding leaves by a matching path. Each leaf is used once. Its path consists of 
$ C+sigma Delta^2+xi $
 unit edges, with fresh internal vertices, where $Delta$ is the change of value. In the initial $d$ transitions give each matching path an independent uniform integer $xi in {0,dots.c,Q-1}$. In the remaining transitions use zero. A mark means the identity of a matching path in the initial sweep, including its layer. The graph is simple and has maximum degree three. It is connected because each state lies on some forward route from an initial to a final state and every initial state can reach every final one.

#frame[
  #label([Why separate the leaves?]) The two trees encode the old and new letter using paths of the same length. Even if an old state admits $W$ choices and a new state has $W$ predecessors, a root needs just two tree edges and the edge between input and output.
]

#pagebreak()

== Distance between two terminals

The input, output and attached trees of one state form its cluster. For $a,z in {0,dots.c,B-1}^d$ use the initial input of $2a$ and the final output of $2z$ as terminals. Consider a shortest path between any two cluster vertices. It is simple, and traverses every matching path that it uses completely. A walk of at most $2d$ transitions between their states always exists, as detailed in Section 6. Any prescribed state walk of $j<=2d$ transitions can be lifted between these vertices with length less than $(j+1)C$, since beyond the $j C$ it costs at most 
$ 2 d (sigma(W-1)^2+Q-1)+(2d+1)(2 h+1)<C. $
 The second term bounds travel in clusters. Thus every shortest path between cluster vertices minimizes the number of transitions.

In particular a terminal optimum is forward and uses $2d$ transitions. Write $y$ for its middle state. For a given $y$ the whole sequence of states and the shortest tree routes are fixed. Every forward terminal route using shortest tree routes has cluster cost $4d h+2d+1$, from two tree traversals per transition and one split per state. The sum of squared changes is 
$ sum_i ((2 a_i-y_i)^2+(2 z_i-y_i)^2) = 2 sum_i (a_i-z_i)^2 + 2 sum_i (y_i-a_i-z_i)^2. $
 The integer minimizer $y=a+z$ is legal and remains unique since all random increments on a route sum to less than $sigma$. Thus $D(a,z)$ is a fixed integer plus the sum of the $d$ independent-layer increments along a predetermined route. It is at most $D_0=(2d+1)C$.

== Recovering the mark

At transition $i$ of the initial sweep the mark records the old state and the new letter. They are 
$ (a_1+z_1,dots.c,a_(i-1)+z_(i-1),2a_i,dots.c,2 a_d), quad a_i + z_i. quad (2) $
 When the preceding prefix of $z$ is fixed this is in bijection with $(a,z_i)$. Subtract the known prefix to obtain the missing letters of $a$ and then subtract $a_i$. The entries of the middle state retain the initial letters through addition. Immediately overwriting a letter with its final value could lose the origin even with the known prefix.

#pagebreak()

#sec(4, [Tight distances in a rectangle])

There is a simultaneous choice of the increments with the following property. For any two sets of terminals $A,Z$ and any integer $0<=T<=D_0$, if $D(a,z)<=T$ for every pair in their product, the number of pairs with equality is at most 
$ F_0 (abs(A)+abs(Z)), quad F_0=(4P)^d+2d P(2+ln m), quad P=8d. quad (3) $

== One value forced per tight class

Indeed fix a transition $i$, nonempty sets $U,V$ of sizes $u,v$ with a common preceding prefix in $V$, and $T$. Expose all the increments outside that transition. For every pair in the product, the distance now has the form 
$ D(a,z)=c_(a z)+xi_(a,z_i) $
 by (2), with known $c_(a z)$ and independent increments for different occupied classes. If every distance is at most $T$, any class containing a pair attaining $T$ must have 
$ xi_(a,j)=T-max {c_(a z): z in V, space z_i=j}. $
 In particular the value is forced without specifying which pair is tight. There are at most $B u$ classes. For $s=P(u+v)$ the conditional probability of meeting the cap and having at least $s$ tight classes is at most 
$ binom(B u,s) Q^(-s)<= (e B u\/s)^s Q^(-s) <= B^(-s)=m^(-8(u+v)). $
 Here the bound is zero when $s>B u$, and otherwise $s! >= (s\/e)^s$ follows by integrating $ln x$. The estimate also holds without conditioning.

There are at most $m^(u+v)$ choices of the sets at these sizes, including all possible prefixes. The total failure probability is at most $d(D_0+1)sum_(u,v>=1) m^(-7(u+v))<1$ for large $d$, since $D_0=2^(O(b))=m^(o(1))$. Fix a good choice. The equality relation in any capped rectangle and each of its subrectangles now satisfy the hypotheses of (1) by (2). This proves (3).

#pagebreak()

== From integer caps to real prices

Here is the consequence for arbitrary real prices. On origin set $A$ and destination set $Z$ let $p_a+q_z >= D(a,z)$ throughout the product. Call a pair served if its sum is at most its distance plus $1\/4$. Write $S$ for the set of served pairs. Then 
$ abs(S) <= F(abs(A)+abs(Z)), quad F = 2(D_0+1)F_0=2^(O(b)). quad (4) $
 For fixed distance $T$, split the origins by $j=floor(4p_a)$. Match such a part to all destinations with $T-(j+1)\/4 < q_z <= T+(1-j)\/4$. This includes every served pair at distance $T$. All cross sums in that rectangle are below $T+1\/2$. Hence integer distances in it are at most $T$. Apply (3). Each origin occurs once and each destination at most twice for fixed $T$, by the half-open inequalities. Summing proves (4). The estimate on $F$ follows from $d log d = O(b)$.

== Endpoints of the price intervals

For a fixed origin in part $j$, its price lies in $[j\/4,(j+1)\/4)$. The lower restriction on the destination price follows from the strict upper endpoint of this interval and the requirement that every sum dominate the distance. The upper restriction allows the full error of $1\/4$.

#frame[
  #label([A negative origin price]) For $T=7$ and $p_a=-3\/8$ the index is $-2$. This part matches all $q_z$ in $(7+1\/4,7+3\/4]$. A sum at distance $7$ with the maximum permitted excess uses $q_z=7+5\/8$.
]

For each destination price, its eligible indices satisfy

$ 4(T-q_z) - 1 < j <= 4(T-q_z) + 1. $

This interval has length two and exactly one closed endpoint. It contains at most two integers even when an index is negative.

== Why all cross sums matter

Selecting rows and columns by price alone may mix pairs with distinct distances. The cap on every cross distance lets us count the pairs of distance $T$ using (3). No assumption that all pairs in that rectangle are served is necessary.

#pagebreak()

#sec(5, [A lower bound using a middle vertex])

Orient undirected edges both ways, drop isolated unused vertices and add a zero loop at each remaining vertex, so walks may be padded to exactly $k$ arcs. A padded walk becomes a walk of at most $k$ hops on removing the added loops. The new arc count $M$ is at most four times the old edge count, and $M >= m\/2$ since at least half the pairs have witnesses and the lists are disjoint. A missing terminal has no witnesses and may be ignored.

For any vertex $w$ and position $j$ from 0 to $k$, take the origins with a $j$-arc walk to $w$ and the destinations with a $(k-j)$-arc walk from it. Give them the respective minimum costs over walks with these exact arc counts. Minima exist on these sets by finiteness, even if weights have either sign. All cross sums dominate the required distance by concatenation. Every witness using $w$ at that position supplies a served pair for these prices. By (4), there are at most $2m F$ such pairs. This argument is also valid in a subnetwork.

== Removal of high-degree vertices

First take $2<=k<=2d$. Put 
$ H=ceil(32(k+1)F M\/m). $
 Delete vertices whose total in-degree plus out-degree exceeds $H$. There are at most $2M\/H$ of them. By the preceding bound over all positions, at most $4(k+1)M m F\/H<=m^2\/8$ pairs can lose a witness. At least $m^2\/4$ pairs still have one.

Count these witnesses at position $r=ceil(k\/2)$ in the remaining network. The sum over vertices of the numbers of possible origins at that position is at most $M H^(r-1)$, by counting walks from their initial arc onward. The corresponding sum of possible destinations is at most $M H^(k-r-1)$ by counting walks backwards, since $k-r>=1$. Now (4) gives 
$ m^2\/4<= 2F M H^(r-1), quad H<=34(k+1)F M\/m. $
 It follows that $M>=m^(1+1\/r)\/(272(k+1)F)$. If $k>2d$, the simple bound $M >= m\/2$ suffices because $m^(1\/r)<=B$. In all cases the original network has at least $m^(1+1\/r)\/2^(O(b))$ edges with an absolute implicit constant.

#pagebreak()

#sec(6, [An upper bound for every pair of graph vertices])

Fold the layer line at $d$, assigning depth $min(j,2d-j)$ to layer $j$. Crossing between depths $i-1$ and $i$ is a change in coordinate $i$. Consider two cluster vertices and their state vectors. Reverse the route if necessary to put their respective depths in order $p<=q$. A coordinate with different endpoint values must be crossed at least once. Conversely any layer walk with those crossings can be used, since on each required coordinate we can set its final value on one crossing and otherwise keep it unchanged.

Let $l$ be the minimum of $p$ and all $i-1$ for required coordinates $i$. Let $u$ be the maximum of $q$ and all required $i$. Set $u=d$ if the endpoints are on opposite sides of the fold. An endpoint at depth $d$ already forces that value. Every feasible walk must visit depths $l$ and $u$. A monotone trip in each of the three successive parts 
$ p arrow.r.long l arrow.r.long u arrow.r.long q $
 is feasible, with a change of side at $d$ exactly when needed. It uses $2(u-l)-(q-p)<=2d$ transitions. Visiting $u$ before $l$ needs at least $2(u-l)+(q-p)$. Equality in the shorter bound requires monotone motion on each part, since moving one step changes the depth by one. When $p=q$ both orders can minimize, and reversing interchanges them. This also proves the transition bound used in Section 3, independently of weights.

== Consecutive coordinate bands

Partition $1,dots.c,d$ into $R=min(r,d)$ consecutive nonempty bands of size at most $s=ceil(d\/R)$. In the coordinate sequence of any minimizing trip, at most $2R-1$ maximal consecutive parts lie in single bands. For the displayed order, the middle ascent takes at most $R$ parts. The descending parts use the disjoint coordinate ranges $[l+1,p]$ and $[q+1,u]$. If both are nonempty, they touch at most $R+1$ bands counted with multiplicity because at most one band meets both. Each of the two turns joins equal coordinate indices, merging two parts in total. If just one descent occurs, it adds at most $R-1$ after the merge. For $l=u$ there are no changes.

#pagebreak()

== Groups for the added edges

For each band take its enlargement by one coordinate on each side where possible. Group states in all layers by fixing all coordinates outside that enlarged band. A group includes all vertices in the corresponding clusters, and all internal vertices of matching paths for a coordinate in the enlarged band with these fixed outside values. Add every pair in each such group as an edge of true metric length, ignoring duplicates. For a given band each vertex is in at most one group. A group contains at most 
$ op("poly")(d,W) W^(s+2) $
 vertices. Indeed there are at most $(2d+1)W^(s+2)$ states there, each has $O(W)$ tree vertices and is the old state for at most $W$ matching paths of length $O(C)$.

For cluster endpoints the shortest route splits at the changes of band, assigning intervening cluster travel to either adjacent part. Each part is contained in a group. Each can be replaced by a single true-distance edge because every subpath of a shortest path is shortest. With no transitions both endpoints are in one cluster.

== Endpoints inside matching paths

For endpoints in matching path interiors, a shortest path either stays inside one such path or starts or ends with partial matching paths adjacent to a shortest segment between cluster vertices. If that segment has transitions, the coordinate of a partial path at either end differs by at most one from the adjacent transition coordinate. This follows because both touch the same layer, and successive coordinate indices differ by at most one. The enlarged bands therefore cover those partial paths with the adjacent parts. If the cluster segment has no transitions, both partial paths, when present, touch the same state and concern equal or neighboring coordinates. One enlarged band suffices. The case of just one partial path is included. Thus at most $2R-1<=k$ hops suffice throughout the constructed graph.

The total size, before padding and writing $n_0$ for its vertex count, is at most 
$ n_0 R op("poly")(d,W) W^(s+2)<= n_0 thin m^(1\/r) 2^(O(b)). $
 For $r<=d$ use $W^(d\/r)=2^(d\/r)m^(1\/r)$ and round up once. For $r>d$ use $s=1$. The original edges may also be included.

#pagebreak()

#sec(7, [Size and padding])

There are $(2d+1)W^d$ clusters of at most $4 W$ vertices each, and $2d W^(d+1)$ matching paths of length at most $2 C$. For definiteness the total number of vertices is at most 
$ N_d=1024 d^3 W^(d+5). $
 Given sufficiently large $n$, take $d$ largest with $N_d<=n$. For the choice in Section 3, $b(d+1)-b(d)=O(log(d+1))$ by the mean value theorem, where $b(d)$ denotes the value at dimension $d$. Thus 
$ d b=log m<=L<log N_(d+1)=d b+O(b), quad b=O(sqrt(L log L)). $
 In particular $m>=n\/2^(O(b_n))$.

== Additional vertices

To reach exactly $n$ attach a path of new unit edges at a spare initial input of degree one. This cannot change old distances and respects the degree bound. Add true-distance edges from that attachment vertex to every vertex. They suffice in two hops for pairs between the new path and the old graph. For pairs on the path connect a median to all vertices of the path and repeat separately on the two remaining subpaths. Each pair separates at a median between them or has one endpoint there. This gives at most two hops and $O(n log n)$ edges by summing over the halving depths. These sizes and the estimates in Sections 5 and 6 prove the theorem. All constants may be chosen independently of $k$. $square.stroked$

== Consequences at fixed hop limits

#table(columns:(1fr,1fr,1fr,1fr),align:center+horizon,inset:(y:8pt,x:4pt),stroke:white,
  fill: (_,j) => if j==0 {rgb("#dcefeb")} else {rgb("#f3f7f8")},
  [Hop limit $k$], [$2$], [$3,4$], [$5,6$],
  [Exponent], [$2$], [$3\/2$], [$4\/3$])

#note[In every column the error in the exponent is at most a constant times $sqrt((log L)\/L)$. The graph is the same throughout the table. The extra edges may depend on the hop limit.]

#pagebreak()

#sec(8,[Context and references])

The proof is self-contained. The following papers give the definitions, the construction that inspired the graph, and related bounds.

The two-hop model in [1] permits arbitrary hubs and real entries. The coordinate construction and the squared change cost in Section 3 build on [2], which proves a near-quadratic total bound for hubs at graph vertices. We retain its reverse sweep and squared costs, change the cluster and length parameters, and add independent increments in the initial sweep. These increments and the prefix count allow arbitrary hubs. The product metrics in [3] impose different conditions.

The size question here concerns one family and gives matching exponents at fixed hop limits. The lower bound in [4] addresses exact hopsets without auxiliary vertices. Corollary 4.1 of [5] permits auxiliary vertices and forces a polynomial hop count at a sufficiently small edge budget. Our estimate becomes weaker for large hop limits and does not give a polynomial lower bound on the number of hops for a near-linear edge budget.

== Sources

#num(1) Edith Cohen, Eran Halperin, Haim Kaplan and Uri Zwick. #link("https://doi.org/10.1137/S0097539702403098")[_Reachability and Distance Queries via 2-Hop Labels._] Peer-reviewed article, SIAM Journal on Computing 32 (2003), 1338–1355. See Definition 3.3.

#num(2) Adrian Kosowski, Przemysław Uznański and Laurent Viennot. #link("https://doi.org/10.1145/3293611.3331625")[_Hardness of Exact Distance Queries in Sparse Graphs Through Hub Labeling._] Peer-reviewed PODC 2019 paper. #link("https://arxiv.org/abs/1902.07055v3")[arXiv:1902.07055v3].

#num(3) Sichen Wang. #link("https://arxiv.org/abs/2611.01106v1")[_The Value of Steiner Hubs in Two-Hop Distance Labeling._] Preprint, arXiv:2611.01106v1.

#num(4) Greg Bodwin and Gary Hoppenworth. #link("https://arxiv.org/abs/2304.02193v3")[_Folklore Sampling is Optimal for Exact Hopsets: Confirming the $sqrt(n)$ Barrier._] Peer-reviewed FOCS 2023 paper. Linked author version, arXiv:2304.02193v3.

#num(5) Aaron Bernstein, Henry Fleischmann, Bernhard Haeupler, Gary Hoppenworth and Thatchaphol Saranurak. #link("https://arxiv.org/abs/2611.07043v1")[_Polynomial Lower Bounds for Steiner Shortcuts via Test Functions._] Preprint, arXiv:2611.07043v1.

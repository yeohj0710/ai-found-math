#import "typeset.typ": *
#import "pairing.typ": pairing
#import "references.typ": refn, references
#let title = [Reducing directed low-diameter decompositions to two Hamiltonian cycles]
#show: body => book("en", title, [Directed low-diameter decompositions], body)
#front(false, title)

How many arcs must we delete from a union of two directed Hamiltonian cycles to bound the weak diameter of each remaining strongly connected component, measured before deletion? A uniform bound for *all* cycle pairs in Section 2, at one radius per size, controls the deletion probability of each arc in every weighted digraph. Separately, we prove logarithmic loss for products of arbitrarily many asymmetric cycles and a symmetric metric.

= 1. The comparison

Let $G$ be a finite directed multigraph with finite lengths $ell_e >= 0$. Write $d$ for its directed shortest-path distance, zero on the diagonal and infinite for unreachable pairs. For $D>0$ a deletion is *valid* if $d(x,y) <= D$ for all ordered pairs within each remaining strongly connected component. We always measure distance in the input. Write $L(n)$ for the infimum of constants $C$ such that on every $n$-vertex input at every $D$ there is a random valid deletion $F$ satisfying
$ Pr(e in F) <= min{1,C ell_e / D} quad "for each arc" e. $
Use natural logarithms. An oriented graph has no loops, parallel arcs or opposite arcs.

#result[
  #labeltext[Theorem 1.] For each integer $r>=2$, let $T(r)$ be the maximum, over the cycle pairs of Section 2, of the minimum valid deletion count at radius $r$ divided by $8r^2$. Use zero for the empty class. For integers $n>=2$ and $r>=n^24$,
  $ L(n) <= 8192 max{1,T(r)}, quad T(r) <= L(4r^3). $
  Moreover $T(r)=Omega(log r)$ for all sufficiently large integers $r$.
]

Taking $r=n^24$ shows that $L(n)=O(log n)$ is equivalent to $T(r)=O(log r)$. The equivalence also holds for $o(log n log log n)$ and $o(log r log log r)$ since the changes of size are fixed powers. No monotonicity of $T$ is required.

The known general upper bound is $O(log n log log n)$ #refn(1) #refn(2). Improving this bound on the specified cycle pairs remains open here. The product result concerns distances that add across coordinates. A union of cycles need not have this property.

#pagebreak()
= 2. The two cycles

Put $m=2r^3$. Index the $4r^3$ vertices by $(i,b)$ with $i$ modulo $m$ and $b in {0,1}$. Choose any fixed-point-free involution $sigma$ of the indices. Use two cyclic lists of consecutive pairs, each in increasing cyclic order of $i$,
$ "first" quad (i,0),(i,1) quad quad "second" quad (i,1),(sigma(i),0). $
In each list draw unit arcs between consecutive vertices, including the closing arc. Both lists visit every vertex once, and every arc changes the bit. Keep only choices giving disjoint arc sets with an oriented union. These are the tests defining $T(r)$. Their $8r^3$ arcs give $T(r)<= L(4r^3)$ by taking the expected size of a valid deletion under any admissible loss and then the infimum.

== From a regular graph to the two lists

Take a strongly connected oriented graph $H$ with $r^3$ vertices, two incoming and two outgoing unit arcs per vertex. List the tails along an Euler tour as $v_0,...,v_(m-1)$. Such a tour exists. Following unused outgoing arcs until stuck closes a tour by balance. If unused arcs remain, a path from the tour to such an arc gives a first unused arc leaving a visited vertex. Repeat from that vertex and splice the closed tours until no arc remains.

Each tail occurs twice since its vertex has two outgoing arcs. Pair its indices by $sigma$ and project $(i,b)$ to $v_i$. For $j=sigma(i)$ the four vertices over $v_i$ form a directed cycle.
#align(center,pairing)
#caption[Figure 1. The horizontal red arcs belong to the first list. Blue arcs belong to the second. The shaded region projects to one vertex. Only some of the external arcs are shown.]

Every external arc projects to $v_i -> v_(i+1)$ for some $i$, including $(sigma(i),0) -> (i+1,1)$. There are no opposite external arcs by orientation of $H$. The two kinds have different tail bits. Internal arcs form disjoint four-cycles. Thus this test is admissible.

#pagebreak()
= 3. Prices and layers

Write $B=max{1,T(r)}$ and $A=8B$. Choose a valid deletion $Z$ in the test of Section 2 with $|Z|<=8r^2 B$. Mark every vertex of $H$ whose internal four-cycle lost an arc. Delete both outgoing arcs of each marked vertex and each $v_i -> v_(i+1)$ whose first-list representative $(i,1) -> (i+1,0)$ was deleted. This costs at most $2|Z|<=2r^2 A$.

Every nonsingleton residual component of $H$ contains only unmarked vertices. Every path within it lifts to a path between any chosen copies of its endpoints via intact four-cycles and first-list representatives. Thus those copies are mutually reachable after deletion. Their distances before deletion are at most $r$. Projecting the witnessing walks and skipping stationary steps gives the same bound in $H$. A singleton has diameter zero. We have proved the regular-graph bound to be used in Section 5.

== Reduction to arbitrary prices

Fix integers $n>=2$ and $r>=n^24$. Deleting all arcs of length at least $D/n$ is valid since a simple path has at most $n-1$ arcs. This gives loss at most $n$, enough for $n=2$ or $A>=n$. For inputs of size at most one simply keep all arcs. Hence assume $n>=3$ and $1<=A<n$.

Keep loops throughout. Represent each nonloop parallel class by a shortest arc. This preserves distances. Delete a whole class exactly when deleting its representative. Commit to deleting representatives of length at least $D$. Removing them can only increase distances. For the rest of the argument let $G$ denote the remaining simple digraph. If it has no arcs we are done. Write $x_e=ell_e/D<1$. Fix arbitrary prices $c_e>=0$ of sum one. Set
$ w_e=ceil(n^12 c_e), quad M=sum_e w_e, quad W=sum_e w_e x_e, quad X=sum_e c_e x_e. $
There are at most $n^2$ arcs, so $M<=2n^12$ and $W<=n^12 X+n^2$.

== Balancing the copies

In each of $lambda=r+1$ cyclic layers numbered from zero take one copy of each vertex and $w_e$ internal channels for arc $e$. Write $o_v,i_v$ for these out- and indegrees. Add $(i_v-o_v)_+$ outgoing and $(o_v-i_v)_+$ incoming stubs, where $z_+=max{z,0}$. Pair outgoing stubs to incoming ones in the next layer, using the same pairing at each step. Totals agree. These at most $M$ new channels per layer all advance one layer.

#pagebreak()
= 4. A graph of the exact size

Number the vertices $1,...,n$. From each $v$ add one channel to its cyclic successor in the next layer and add one more from 1 to 1 in the next layer, throughout. The common in- and outdegree $d_v$ satisfies $sum_v d_v<=2M+n+1<=5n^12$. The channels give strong connectivity. Follow successors to 1, wait there any number of layers and follow successors to the target. Call all channels that advance a layer *connecting*.

== Arrays and channels

Replace each copy of $v$ by a square array of side $k_v=max{3,d_v}$. Direct every row cyclically by increasing column and every column cyclically by increasing row. On each of the first $d_v$ rows subdivide the arc from column 0 to column 1 by a new vertex called a port. Assign the incoming channels bijectively to the ports and do the same separately for the outgoing channels.

For each internal channel of type $e$ use $b=max{1,ceil(r x_e)}$ private blocks in a chain. For a connecting channel use $b=1$. A block has arcs to increments by 1 and 2 modulo 5, except for $0->1$. Join the tail port to the first entry 1, each exit 0 to the next entry and the last exit to the head port. The path $1->2->3->4->0$ visits every block vertex. Each internal passage takes at least $b>=r x_e$ unit steps.

These joins supply exactly the missing incidences at ports and block vertices. All degrees in each direction are two. Arrays and channels preserve strong connectivity. Since $k_v>=3$, the row and column arcs have no opposites. The blocks are oriented and private. Each port has one incoming and one outgoing join. The entry and exit vertices are distinct. Thus the graph is oriented.

== Size before joining copies

Count connecting blocks with their tail layer. Since $sum_v k_v<=8n^12$, the array vertices per layer number at most $64n^24$ plus at most $5n^12$ ports. There are at most $r W+5 n^12$ blocks per layer by $b<=r x_e+1$ internally and the degree sum. Thus the size $N_0$ satisfies
$ N_0 <= lambda(64n^24+30n^12+5r W) <= lambda r(94+5W) <= 208 r^2 n^12 <= r^3/4. $
Here $W<= M$, $lambda<=2r$ and $r>=n^24$.

#pagebreak()
= 5. Distances and failures

Take $h=floor(r^3/N_0)$ disjoint copies. If the residue is 1 to 4, reduce $h$ by one. Since $r^3/N_0>=4$ and $N_0>=5$, we have $h>=r^3/(2N_0)$ and $m'=r^3-h N_0$ is zero or at least five. For positive $m'$ add a separate oriented graph with arcs to increments by 1 and 2 modulo $m'$. It has the same degrees and is strongly connected.

In each copy designate the first join of the extra channel from 1 in layer 0 to 1 in layer 1. In the extra graph, if present, designate any arc. Arrange the graphs cyclically, remove these arcs and join each designated tail to the next designated head. Degrees are unchanged. The graphs are disjoint and each designated head differs from its own tail, so no parallel or opposite arcs arise. In each graph each vertex can still reach the designated tail and is reachable from the designated head, by simple paths avoiding the removed arc. The resulting graph is strongly connected and has exactly $r^3$ vertices.

== Projection of short walks

Put all extra vertices in layer 0. Layer indices stay fixed or advance by one modulo $lambda$. All replacement joins stay in layer 0. A connecting channel advances only on its last join. A walk of at most $r$ steps between ports in one layer cannot advance at all. It cannot enter a connecting channel, another copy or the extra graph, since the next port would require a last join advancing the layer. Thus it projects, ignoring array movements, to a walk in $G$ of normalized length at most one. This uses distances before deletion.

== Ports after deletion

By Section 3 choose a valid deletion $Z$ of size at most $2r^2 A$. For an array with $f$ deleted internal arcs, including row subdivisions, declare all ports bad if $f>=k_v$. Otherwise declare bad just the ports on rows with a deleted row arc. At most $f$ ports are bad. If there are good ports then $f<k_v$, so some column is intact. All intact rows meet it. Hence the good ports are mutually reachable.

An internal channel fails if a join or block arc of the channel was deleted or an endpoint port is bad. There are at most $2|Z|$ failures across all copies and layers. A bad port affects at most two channels. The other failures use deletions private to channels and separate from the array deletions.

#pagebreak()
= 6. From counts to probabilities

For each of the $h lambda$ choices of copy and layer, delete an arc $e$ in $G$ exactly when all its channels there fail. This includes $w_e=0$. Inside a nonsingleton residual strongly connected component, paths lift along surviving channels. At each intermediate vertex one can switch between good ports. The same connectivity lets us use any fixed good ports at the endpoints in both directions. Such ports exist because each of these vertices has a surviving incident arc in the component. Thus the chosen ports have original unit distance at most $r$ both ways. Section 5 gives distance at most $D$ in $G$. Singletons already satisfy validity.

The sum of the integer prices of all these deletions is at most the failure count. One choice $F$ therefore satisfies
$ sum_(e in F) w_e <= (2|Z|)/(h lambda) <= (4A r^2)/(h lambda)
  <= (8A N_0)/(r lambda) <= 8A(94+5W). $
By $w_e>=n^12 c_e$, $W<=n^12 X+n^2$ and $8(94/n^2+5)<=256$,
$ sum_(e in F) c_e <= 256A(X+n^(-10)). $

== Separation and conditioning

Let $p_e=256A(x_e+n^(-10))$. Add the nonnegative orthant to the convex hull of the indicator vectors of valid deletions in $G$. This set is closed by compactness of the hull. If $p$ lies outside it, take a nearest point $q$ in the set, which exists by restricting to a sufficiently large closed ball. Differentiating squared distance along segments from $q$ gives, for every $y$ in the set,
$ ⟨ q-p,y ⟩ >= ⟨ q-p,q ⟩ > ⟨ q-p,p ⟩. $
The positive coordinate rays imply $q-p>=0$. Normalizing this nonzero vector to sum one gives prices contradicting the preceding bound. Therefore some distribution on valid deletions has marginals at most $p_e$.

The probability of deleting *any* arc with $x_e<n^(-10)$ is at most $512A n^(-8)<512n^(-7)<1/2$. Condition on no such deletion. These arcs, including zero lengths, now survive. Every other arc of $G$ is deleted with probability at most $2p_e<=1024A x_e$. Restore parallel classes as in Section 3. This preserves reachability of surviving arcs and the bound for longer arcs. Committed classes have length at least $D$. Loops survive. Input distances can only be smaller. This proves $L(n)<=1024A=8192B$.

#pagebreak()
= 7. A lower bound at every large radius

The comparison holds for every $r>=n^24$, so it transfers lower bounds to every sufficiently large integer radius. We give the constants for completeness.

#result[
  #labeltext[Proposition.] For all sufficiently large integers $r$,
  $ T(r) >= (log r)/(8192 times 48 times 2048 log 32). $
]

== A bounded-degree graph

Fix $n>=16$. Take 16 independent uniform permutations of the vertices. For a set of size $s<=n/2$, count images of its members under these permutations with multiplicities. If fewer than $s$ images are outside, then at least $15s$ specified positions can be chosen with images inside. For any given $15s$ positions the probability is at most $(s/n)^(15s)$ by sampling without replacement within each permutation and independence across permutations. For each $1<=s<=n/2$ the probability of a violating set of size $s$ is bounded by
$ binom(n,s) binom(16s,s) (s/n)^(15s)
  <= [16 exp(2)(s/n)^14]^s <= 100^(-s). $
Here $binom(a,b)<=(exp(1)a/b)^b$ follows by bounding the $b$-th term in $(1+b/a)^a<=exp(b)$. Summing the probabilities gives less than one.

Fix a choice with no violating set. Join each vertex to its images by undirected edges, discard loops and merge repetitions. Each boundary edge is counted from the inside at most 16 times, so at least $s/16$ edges leave each such set. The degree is at most 32.

== The cost of small components

Replace each edge by two opposite unit arcs and let $D=(log n)/(2log 32)$. Every ball of radius $D$ has size at most $sum_(j=0)^floor(D) 32^j <= (32/31)sqrt(n)<=n/2$. Every component after a valid deletion lies in such a ball. Summing its boundary estimate over all components counts each crossing edge twice, so at least $n/32$ undirected edges cross. Each such edge loses at least one orientation.

There are at most $32n$ arcs. A loss $C$ gives expected count at most $32n C/D$. Hence $L(n)>=D/1024$. Now choose $n=floor(r^(1/24))$. For $r>=16^24$, $n>=16$ and $log n>=(log r)/48$. Section 6 gives the stated lower bound for $max{1,T(r)}$. Once this bound exceeds one it holds for $T(r)$ itself. This completes Theorem 1. #endmark

#pagebreak()
= 8. Ordered partitions

We now give a sufficient condition for logarithmic loss, applicable to products. The parameters in this part are independent of $T(r)$ and of the reduction constants. An ordered partition $P$ gives ranks, allowing ties. For a finite list with weights $w_P>=0$, possibly empty, write
$ b(x,y)=sum_P w_P bold(1)_[P(x)>P(y)], quad s(x,y)=b(x,y)+b(y,x). $
If $P(x)>P(y)$, then $P(x)>P(z)$ or $P(z)>P(y)$ for every $z$. Thus $b$ obeys the directed triangle inequality. The quantity $s$ is the total weight separating the pair.

#result[
  #labeltext[Theorem 2.] Let $n>=2$, $K>0$, $T>=1$ and $D>0$. Assume $b(u,v)<=ell_e$ for every arc $e=(u,v)$ and
  $ s(x,y)>=D/K quad "if" quad d(x,y)<=D/(4T) " and " d(y,x)>D/2. $
  Then there is a random valid deletion with loss at most $3K log n+8T H_n$, where $H_n=sum_(j=1)^n 1/j$. Lists may be supplied separately in each original strongly connected component with the same constants.
]

*Proof.* Work in one component at a time using the input $n$. Paths between vertices of a component stay inside it. Keep arcs between components. Call an unordered pair required if the separation hypothesis applies in either direction.

Select partitions independently with probabilities $1-exp(-t w_P)$, where $t=2K(log n)/D$. For each required pair still tied in every selected partition, add a partition from those separating the pair, drawn proportionally to weight. Its total available weight is at least $D/K$. There are at most $n(n-1)/2$ pairs. Each is unresolved after the first selection with probability $exp(-t s(x,y))<=n^(-2)$.

Delete all arcs descending in any selected or added partition. For an arc $(u,v)$ the first selection costs probability at most $t b(u,v)$. An added partition for a given unresolved pair makes this arc descend with conditional probability at most $K b(u,v)/D$. Thus the probability due to additions is at most
$ (n(n-1))/(2 n^2) K b(u,v)/D <= K(log n)b(u,v)/D, $
since $log 2>1/2$. Define cells by equality of all selected and added ranks. Every surviving arc is nondecreasing in every rank. Each residual strongly connected component therefore lies in one cell.

#pagebreak()
= 9. Centers and the product criterion

In each cell take a uniform random permutation of its vertices and independently a common uniform radius $R$ in $[D/(8T), D/(4T)]$. Each vertex $v$ takes the earliest center $z$ with $d(v,z)<=R$. It has at least itself available. Delete an internal arc if its head takes a strictly earlier center than its tail.

Each final component lies in one cell and uses a common center $z$ since center indices are nondecreasing along surviving internal arcs. For members $u,v$ we have $d(u,z)<=D/(4T)$ and $d(z,v)<=D/2$. Indeed $d(v,z)<=D/(4T)$ and no required pair shares a cell. Hence $d(u,v)<=3D/4$.

For a fixed internal arc $(u,v)$ order potential centers by $d(v,z)$, breaking ties deterministically. A deletion with the $j$-th center $z$ chosen by $v$ requires $d(v,z)<=R<d(u,z)$, an interval of length at most $ell_e$ by the triangle inequality. The center must precede the previous $j-1$ centers in the permutation. This has probability $1/j$ independently of the radius. Summation gives at most $8T H_n ell_e/D$ conditionally on the cells. Adding the first stage proves Theorem 2. #endmark

== Sums of directed distances

Within each original component let $q(x,y)=m(x,y)+phi(y)-phi(x)$ be nonnegative and obey the triangle inequality, where $m$ is symmetric, nonnegative and zero on the diagonal. Suppose finitely many maps $p_i$ into finite directed distance spaces $(V_i,d_i)$ give, with $A,B>=1$,
$ Q(x,y)=q(x,y)+sum_i d_(i)(p_i x,p_i y), quad
  Q(u,v)<= A ell_e, quad d(x,y)<=B Q(x,y). $
The first bound is for arcs and the second for all pairs. Assume each coordinate has a list with $b_i<=d_i$ and $2s_(i)(a,b)>=d_(i)(a,b)+d_(i)(b,a)$.

Pull all lists back. For consecutive distinct values of $phi$ add a threshold partition with the lower side ranked later and weight equal to the gap. These give backward weight $(phi(y)-phi(x))_+<=q(x,y)$ and separation $|phi(x)-phi(y)|$. Divide all weights by $A$. Then $b(u,v)<=ell_e$. Since $q(x,y)<=A d(x,y)$ along shortest paths and $q(y,x)=q(x,y)+2(phi(x)-phi(y))$, the coordinate bounds give
$ d(y,x)<= B(q(x,y)+2A s(x,y))<= A B(d(x,y)+2 s(x,y)). $
Thus $K=8A B$ and $T=A B$ work. The loss is at most $A B(24 log n+8H_n)$.

#pagebreak()
= 10. Orders on an asymmetric cycle

Take a strongly connected cycle on at least three vertices, with arbitrary nonnegative lengths in each direction. Assign each missing orientation its input distance. Distances are unchanged since these added arcs expand to paths of the same length. Call the direction of smaller total length clockwise. Write $a_0<=b_0$ for the clockwise and counterclockwise totals. If $a_0=0$ all distances vanish and an empty list suffices.

== A break and a shifted grid

Choose a break link proportionally to clockwise length. List vertices clockwise from just after the break to just before it. Lay out the nonbreak links in list order as consecutive half-open intervals of their counterclockwise lengths. Mark links whose intervals contain a point of $U+a_0 ZZ$ for an independent uniform $U$ in $[0,a_0)$. Separate consecutive vertices in this list exactly at marks. Give the resulting ordered partitions weights equal to their probabilities times $a_0$. The support is finite.

Only the break can make a clockwise descent. A counterclockwise descent needs a mark on that link. An interval of length $t$ is hit with probability $min{1,t/a_0}$ by reduction modulo $a_0$. Thus the backward weights on arcs are at most their lengths. The triangle inequality gives $b<=d$ for all pairs.

== Separation of a pair

For distinct $x,y$ let $a,b'$ be the clockwise and counterclockwise lengths summed over the clockwise section from $x$ to $y$. Simple paths take one of two directions. Therefore
$ d(x,y)+d(y,x) &= min{a,b_0-b'}+min{a_0-a,b'} \
 &= min{a_0,a+b',a_0+b_0-a-b'}. $
Put $p=a/a_0$, $q=b'/a_0$, $z=(b_0-b')/a_0$. When the break is outside the section, the interval between the two vertices in the layout has length $b'$. Otherwise its length is $b_0-b'$. The separation probability is exactly
$ (1-p) min{1,q}+p min{1,z}, quad q+z>=1. $

If $p+q<=1$ this is at least $p+q-2p q>=(p+q)/2$, using $min{1,z}>=1-q$ and $4p q<=(p+q)^2<=p+q$. Exchanging endpoints treats $1-p+z<=1$. Otherwise $min{1,q}>=1-p$ and $min{1,z}>=p$, giving at least $(1-p)^2+p^2>=1/2$. Multiplying by $a_0$ proves $2s(x,y)>=d(x,y)+d(y,x)$ in every case. The diagonal is immediate.

#pagebreak()
= 11. Products, scope and references

A two-way link of lengths $a,b$ uses the two strict orders of its endpoints, each descending on the arc whose length is its weight. A singleton needs no list. To join two pieces at a single vertex, project each point to itself in its own piece and to the common vertex in the other. The distance is the sum of the two projected distances. Across pieces every path uses the common vertex. Within a piece one may remove excursions of nonnegative length. Pulling back both lists and concatenating proves both inequalities of Section 9 for the union. This works inductively for any finite sequence of such attachments.

#result[
  #labeltext[Corollary.] Cartesian products of any number of these directed cycles, links and their one-vertex gluings with a finite symmetric metric admit loss at most $24 log n+8H_n$. This includes subspaces with the restricted distance.
]

Indeed, product arcs change one coordinate and inherit its length. Projecting paths and concatenating shortest coordinate paths gives equality of the product distance with the sum. In Section 9 take $A=B=1$, $phi=0$ and use the symmetric distance as $m$. Restrict the maps for a subspace, realized for example by its complete distance digraph. An induced subgraph may change distances. Disconnected inputs can be treated componentwise using Theorem 2. No orientations are required beyond strong connectivity of each cycle used as a piece.

== Related work and scope

Bringmann et al. #refn(1), Theorem 2.1 and Lemma 2.2, give the general upper bound and a cost-to-marginals principle. Li et al. #refn(2), Theorem 2.1, also give the general order of loss. Galby et al. #refn(4), p. 2, discuss a degree-two reduction for a different cycle problem. Theorem 1 gives a single-radius reduction for diameter, without an efficient sampler. Neither proof needs the finite checks.

Theorem 5.5 of Salmasi et al. #refn(3) already gives logarithmic loss for cycle products with Theorem 2. Indeed, rescale their mixture $h$ of zero-one directed distances so $d/C<=h<=d$ for a constant $C>=1$. For each term identify mutual zeros and order the classes topologically by the zero relation, transitive by the triangle inequality. Keep the term's weight. Then $b<=h$ and $2s(x,y)>=h(x,y)+h(y,x)$. Summing over coordinates gives Theorem 2 with $K=4C$, $T=1$. Section 10 supplies direct orders with $2s(x,y)>=d(x,y)+d(y,x)$ and $b<=d$. This factor two concerns roundtrips only.

== References
#references

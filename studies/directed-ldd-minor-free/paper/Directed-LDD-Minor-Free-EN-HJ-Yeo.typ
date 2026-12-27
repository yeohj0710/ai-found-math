#import "typeset.typ": *
#import "bridge.typ": bridge
#import "references.typ": refn, papers
#let paper-title = "Logarithmic loss for directed low-diameter decompositions of minor-free graphs"
#show: book.with("en",paper-title,[Directed decompositions of minor-free graphs])
#front(false,[Logarithmic loss for directed low-diameter\ decompositions of minor-free graphs])

Two consecutive vertices on a directed cycle of $n$ unit arcs are at distance one in one direction and $n-1$ in the other. Even when an entire group is close to a common center, travel back from the center can be costly. We show that a separator made of directed shortest paths allows a different use of a center. It only needs to reach many vertices and be reachable from many vertices. The two groups may have very little overlap.

#result[
  #labeltext[Theorem 1.] Fix a graph $J$. Let $G$ be a digraph on $n>=2$ vertices whose underlying undirected graph excludes $J$ as a minor. For every choice of nonnegative finite arc lengths and every $D>0$, there is a random set $F$ of arcs such that

  + every strongly connected component of $G-F$ has weak diameter at most $D$ in $G$,
  + for each arc $e$ of length $ell_e$, $Pr(e in F) <= C_J (log n) ell_e / D$.

  A polynomial-time sampler exists for fixed $J$. On a given plane embedding the loss is at most $12+336 log n$ and the sampling time is $O((n+m)log^3 (2+n))$ for $m$ arcs.
]

All logarithms are natural. Weak diameter is the maximum original directed distance over all ordered pairs in the component. Witnessing paths can leave the component. A loss $beta$ means the upper bound $min(1,beta ell_e/D)$ on each marginal. We allow loops, parallel arcs and zero lengths. For zero or one vertex take $F$ empty. Running times count exact arithmetic operations, comparisons and uniform real draws.

The underlying graph forgets directions, drops loops and merges duplicate links. A minor is obtained by deleting vertices or edges and contracting edges. For the unrestricted directed problem the general loss bound of Bringmann, Fischer, Haeupler and Latypov #refn(1) is $O(log n log log n)$. Our result removes the second factor for each fixed excluded minor. The unrestricted question remains open in this work.

== The constant for a fixed minor

Let $k=k(J)>=1$ be the almost-embedding parameter of the structure theorem in Section 5. With $b=(4k+3)(k+2)$ our construction gives loss $12(1+(2k+8b+8) log n)$. Thus one can take $C_J=12(1/(log 2)+2k+8b+8)$. For Euler genus $g$ the direct bound is $12(1+(16g+28) log n)$.

== Outline

Sections 1 and 2 turn a separator into a cut or a center. Section 3 gives the sampler. Sections 4 to 6 prove the structural input, using the graph minor structure theorem in the form of #refn(6), Theorem 19. Sections 7 and 8 give a second bound that depends more slowly on the number of paths. Section 9 discusses earlier work and the scope of the result.

#pagebreak()
= 1. The separator test

In a strongly connected induced subgraph $H$ with at least two vertices, give the vertices an arbitrary probability measure $mu$. Vertices of measure zero are allowed. Write $d_H$ for shortest-path distance, with distance zero to oneself and infinity for unreachable pairs. Set $r=D/12$.

#result[
  #labeltext[The two alternatives.] For $0<epsilon<=1/2$, seek either

  + *separation*, two sets $P,Q$ of measure at least $epsilon$ each with $d_H (x,y)>=r$ for all $x in P$, $y in Q$, or
  + *a center*, a vertex $z$ whose closed in-ball and out-ball of radius $4r$ each have measure at least $epsilon$.
]

Use the following hypothesis with integers $a,b>=0$. A set $A$ of at most $a$ vertices can be removed in a separator test. For every connected induced subgraph of the underlying graph of $H-A$ of measure greater than $1/2$, and for any rooted spanning tree of that subgraph, there are at most $b$ ancestor-descendant paths in the tree whose removal leaves connected components of measure at most $1/2$. A path may be a singleton. All masses refer to the original $mu$ in this step. The test itself deletes no arcs of the output graph.

#labeltext[Lemma 2.] Under this hypothesis one of the two alternatives holds with
$ epsilon = 1/(2a+8b+8). $
If $a=0$, one can use $epsilon=1/(8b+4)$.

== Eligible endpoints

Start with all vertices eligible as endpoints of short paths. For each $z in A$, consider the sets of vertices reaching $z$ or reached from $z$ at distance strictly less than $r$ in $H$. Return a center if both have mass at least $epsilon$. Otherwise exclude a smaller set from eligibility. This removes $z$ as an endpoint. Every path of length less than $r$ between still eligible endpoints avoids $A$. The excluded mass is at most $a epsilon$.

Here is a useful way to finish the test. Suppose an auxiliary graph contains all the eligible endpoints and all paths in $H$ of length less than $r$ between them. Suppose each of its strongly connected components has mass at most $1/2$ and eligible mass is at least $1/2+2 epsilon$. Order the components topologically, so that arcs go forward between components. Take the shortest prefix containing eligible mass at least $epsilon$. Its eligible mass is less than $1/2+epsilon$, by the bound on the last component. Take eligible vertices after the prefix as $P$ and eligible vertices in it as $Q$. No short path goes from $P$ to $Q$.

Apply this argument to $H-A$ if its components satisfy the mass bound. Otherwise let $C$ be the unique strongly connected component of mass greater than $1/2$, with all its induced arcs. It retains eligible mass greater than $1/2-a epsilon >= epsilon$. If eligible mass at least $epsilon$ comes before $C$ or after $C$ in the topological order, use that group and the eligible part of $C$ in reverse topological order for separation. Otherwise discard the eligible endpoints outside $C$, of mass at most $2 epsilon$. When $a=0$, this step discards nothing since $C=H$.

#pagebreak()
= 2. One index on each directed path

Every path shorter than $r$ in $H$ between remaining endpoints lies in $C$. It avoids $A$, and a path between vertices of one strongly connected component cannot leave that component. Choose a shortest-path out-tree in $C$ rooted at any vertex. To handle zero lengths, minimize first length and then hop count, choosing a last arc realizing these minima at every nonroot. Following parents decreases hop count strictly.

Apply the hypothesis to this tree. Each chosen path, taken from ancestor to descendant, is a shortest directed path in $C$. Process the paths one by one. Only endpoint eligibility changes. All distances used in processing are in the same $C$.

== A short section of a long path

For the current path starting at $s$, put $f(x)=d_C (s,x)$. Let $c$ be the least value for which eligible vertices at $f<=c$ have mass at least $epsilon$. If eligible vertices at $f>=c+r$ have mass at least $epsilon$, the two sets give separation by the triangle inequality and path containment in $C$. Otherwise exclude eligible endpoints outside $[c,c+r)$, of mass less than $2 epsilon$.

On a path of length less than $r$ between remaining endpoints $x,y$, every vertex $p$ satisfies $f(p) >= f(y)-d_C (p,y)>c-r$ and $f(p)<=f(x)+d_C (x,p)<c+2r$. On the chosen separator path the values of $f$ are cumulative lengths. Thus the vertices with $c-r<f<c+2r$ form a consecutive list $p_1, dots, p_h$, possibly empty, of forward length less than $3r$.

== A prefix and a suffix

Let $L_i$ be the eligible vertices reaching some $p_t$ with $t<=i$ at distance less than $r$. Let $R_i$ be the eligible vertices reached from some $p_j$ with $j>=i$ at distance less than $r$. Set $L_0=R_(h+1)=emptyset$. Take the first $i$ with $mu(L_i)>=epsilon$, or $h+1$ if none exists. When $i<=h$ and $mu(R_i)>=epsilon$, return $p_i$ as a center.

#align(center,bridge)
#caption[*Figure 1.* For $x in L_i$ follow a short path to $p_t$ and then the separator to $p_i$. For $y in R_i$ go from $p_i$ to $p_j$ and then to $y$. Each trip has length less than $4r$.]

Otherwise exclude $L_(i-1)$ and $R_i$, each of mass less than $epsilon$. A short path meeting the separator would meet some $p_t$, excluding its start if $t<i$ and its end if $t>=i$. After all tests the eligible mass is at least $1-(a+2+4b)epsilon=1/2+2 epsilon$. For $a=0$ use $1-4b epsilon=1/2+2 epsilon$. This justifies every quantile. Eligible vertices avoid the tested paths by considering length-zero walks. Apply the topological argument to $C$ with the paths removed. This proves Lemma 2. #endmark

#pagebreak()
= 3. From the test to a random deletion

#labeltext[Theorem 3.] Suppose the two alternatives hold with parameter $epsilon$ on each strongly connected induced subgraph with at least two vertices, for uniform vertex mass. Then the loss is at most
$ 12(1 + (log n)/epsilon). $

Start with the strongly connected components of the input. Stop at singletons and treat the other components independently. In a current component $H$ on $N$ vertices, use the alternatives in Section 1 with $r=D/12$. For a set of vertices $P$, write $d_H (P,x)=min_(p in P) d_H (p,x)$.

== A separated pair of sets

Draw $t$ uniformly in $[0,r)$. Delete the arcs leaving $S={x:d_H (P,x)<=t}$. This set contains $P$ and misses $Q$. No remaining strongly connected component crosses its boundary. Recurse separately on both sides. Both have size at most $(1-epsilon)N$.

An arc $e=(u,v)$ can be cut only for $d_H (P,u)<=t<d_H (P,v)$. The interval has length at most $ell_e$ by the triangle inequality. Its conditional probability of deletion is at most $ell_e/r$.

== A center with two large balls

Use a single uniform $t$ in $[4r,6r]$. Put
$ O={x:d_H (z,x)<=t}, quad I={x:d_H (x,z)<=t}. $
Delete all arcs leaving $O$ and all arcs entering $I$. The remaining strongly connected components lie in individual membership classes of $I,O$. Stop on $I ∩ O$, since each ordered pair there has distance at most $2t<=D$ via $z$ in $H$. Every other class misses one of the large balls and has size at most $(1-epsilon)N$. Recurse separately on these classes.

The events for an arc $(u,v)$ are $d_H (z,u)<=t<d_H (z,v)$ and $d_H (v,z)<=t<d_H (u,z)$. Each has probability at most $ell_e/(2r)$. The same one-step bound follows, even for zero-length arcs.

== Total probability

At each recursion pass to strongly connected components of the induced classes. No arc deleted so far is internal to a continuing class. Thus all subproblems are induced in $G$ and all distance certificates hold there. A given arc is active in at most one subproblem at each level. Since $1-epsilon<=exp(-epsilon)$, it has at most $1+(log n)/epsilon$ active steps. Use fresh random draws, condition on earlier choices and sum the one-step bounds. This proves Theorem 3. #endmark

== Sampling without a structure decomposition

At a node enumerate pairs $a',b'$ of nonnegative integers in order of $2a'+8b'$. Try each first set of at most $a'$ vertices. If there is a strongly connected component of more than half the vertices left, choose one shortest-path out-tree of it and try lists of at most $b'$ tree paths. Accept when deleting the tested paths leaves strongly connected components of size at most half the original node size. With no heavy component accept immediately. Lemma 2 only used this test on the chosen tree. Use $1/(2a'+8b'+8)$ at a successful node.

By Lemma 5, for fixed $J$ the search succeeds by $2k+8(4k+3)(k+2)$, without knowing $k$. Each path is specified by two vertices. The search, distance computations and tests take polynomial time per node for fixed $J$. The recursion depth is logarithmic and subproblems at a level are vertex-disjoint.

#pagebreak()
= 4. Rooted forests on surfaces

The following version of a surface decomposition uses a prescribed forest. We give the details because its root paths will come from a directed shortest-path tree. The dual construction follows the approach of Dujmović, Morin and Wood #refn(6), in particular their proof of Theorem 12.

A tree decomposition assigns a vertex set, called a bag, to each node of a tree. Every edge has both ends together in some bag. For each vertex the nodes whose bags contain it form a nonempty connected subtree.

#result[
  #labeltext[Lemma 4.] Let $L$ be a connected simple undirected graph embedded on a surface of Euler genus at most $g$. Let $R$ be a spanning forest with $p>=1$ rooted components. There is a tree decomposition of $L$ whose bags are unions of at most $2(g+p-1)+3$ paths of $R$ from component roots to vertices.
]

One vertex needs just one bag. Otherwise use a cellular embedding of no higher Euler genus. To obtain it take a closed regular neighborhood of the connected drawing and cap its boundary circles with disks. This does not increase Euler genus, since the former complementary surfaces have total Euler characteristic at most the number of boundary circles. The faces correspond to the boundary walks. Put a new vertex in each face and join it to each successive boundary vertex occurrence. Use separate spokes at repeated occurrences. This gives triangular faces, allowing parallel links. Add one incident spoke per new vertex to $R$ to make a spanning forest $R'$ with the same roots.

The dual links of the edges outside $R'$ form a connected graph on the faces. Indeed the full dual is connected. For each nontrivial dual cut its primal boundary links form a nonempty even-degree subgraph by the cyclic order around each vertex. They cannot all belong to the forest. Choose a spanning tree $U$ of this connected dual subgraph. Let $E_0$ be the primal edges outside $R'$ whose duals are outside $U$. Euler's formula $v-e+f=2-g'$ at Euler genus $g'<=g$ gives
$ abs(E_0)= e-(v-p)-(f-1)=g'+p-1. $

Use $U$ as decomposition tree. At a face take the union of root paths in $R'$ to its three vertices and to both ends of every edge in $E_0$. This covers vertices and edges. Fix a vertex and consider its descendant subtree in $R'$, including itself. If the subtree meets an endpoint of $E_0$, the vertex occurs in every bag. Otherwise its bags are exactly the faces incident to the subtree.

Follow the boundary of a small closed neighborhood of this drawn subtree, a disk. The cyclic walk visits every incident face. Each transition crosses a link incident to the subtree, outside its tree edges. A chord can be crossed twice, once at each end. No link of $E_0$ occurs. The only possible transition outside $U$ is through the parent link at the top, crossed at most once. Breaking the walk there if necessary proves connectedness. Finally omit the added face vertices. Their paths used just one extra terminal spoke, so the asserted path bound follows. #endmark

#pagebreak()
= 5. A central bag of the minor structure

Select a centroid in a finite tree with nonnegative node weights by moving into a component heavier than half the total as long as one exists. Immediate reversal is impossible. Deleting the resulting node leaves components of weight at most half. In a tree decomposition, assign each vertex's mass to any containing bag and choose such a centroid. Any graph component missing the centroid bag has all its assigned mass on one side, since the union of the subtrees of its vertices is connected.

This already handles Euler genus $g$. Apply Lemma 4 to the underlying graph of a heavy connected subgraph and its prescribed tree. A centroid bag gives Section 1 with $a=0$, $b=2g+3$. In particular, the plane case uses $epsilon=1/28$. A tree decomposition of width $w$ (bags of size at most $w+1$) similarly gives $a=0$, $b=w+1$ using singletons. Both properties pass to induced subgraphs.

== Time on a plane embedding

Take a shortest-path tree with lengths $(ell_e,1)$. Face walks, spokes and the dual tree take linear work. For the centroid assign each vertex to an incident triangular face. Restrict cyclic edge orders to connected subproblems and use all arcs for distances.

With $N$ vertices and $M$ arcs, multi-source Dijkstra in either direction with an indexed binary heap takes $O((N+M) log(2+N))$ time. Binary search for the prefix takes $O(log(2+N))$ runs by monotonicity. Each other test needs $O(1)$ runs, sorting and linear traversals. Use three paths per node and $O(log n)$ levels.

== The structural input

The torso at a bag $X$ consists of the induced edges on $X$ together with all clique edges on each intersection with a neighboring bag. We use the graph minor structure theorem of Robertson and Seymour as stated in #refn(6), Theorem 19, with the definitions in Sections 2 and 5 there. For fixed $J$ there is an integer $k=k(J)>=1$ such that any graph excluding $J$ admits a tree decomposition with the following description of every torso.

Remove a set $A$ of at most $k$ vertices called apices. What remains is a subgraph of $B ∪ V_1 ∪ dots ∪ V_s$, with $s<=k$. The graph $B$ embeds in a surface of Euler genus at most $k$. The pairwise vertex-disjoint graphs $V_i$, called vortices, meet $B$ on the vertices of pairwise disjoint facial cycles $F_i$. For each vortex there are bags $Y_x$ indexed by the vertices $x$ of $F_i$, with $x in Y_x$ and $abs(Y_x)<=k+1$. Each vortex edge lies in a bag. For each vortex vertex the indices of its bags induce a nonempty connected subgraph of $F_i$.

== Compression of a prescribed tree

Choose a centroid bag $X$ of this decomposition for the given vertex probability, and use its apices as $A$. Each component outside $X$ has mass at most half. Its neighbors in $X$ form a clique in the torso. Indeed their subtrees extend from the centroid node into the same component of the tree minus that node and contain the same adjacent node.

Take any connected induced subgraph $C$ avoiding $A$ of mass greater than half, now viewed as undirected. Put $Z=X ∩ V(C)$, which must be nonempty. Each component $K$ of $C-Z$ has mass at most half and has a nonempty set of neighbors in $Z$ forming a clique in the torso restricted to $Z$. Denote this restricted torso by $Q$.

For the given rooted tree $T$ of $C$ make a forest on $Z$. For each $z in Z$ with a strict ancestor in $Z$ use the nearest such ancestor as parent. This link is in $Q$ since any intervening vertices are in one component of $C-Z$. Descendant paths of this forest lift to ancestor-descendant paths of $T$.

#pagebreak()
= 6. Covering a bag by tree paths

If the root of $T$ belongs to $Z$, the forest just constructed has that single root. Otherwise all its roots touch the same component of $C-Z$ containing the original root. Thus these roots form a clique in $Q$. Join them by a star centered at one of them, rooting the resulting compressed tree there.

#labeltext[Lemma 5.] Section 1 holds for the underlying graph with
$ a=k, quad b=(4k+3)(k+2). $

Keep in $B$ the vertices of $Z$ that lie in $B$ and every vertex of the facial cycles $F_i$, with the induced edges. Put a new center in each of these faces and add spokes to its cycle vertices. The cycles bound disks used for the spokes. If necessary use the cellular embedding obtained by capping the boundary walks. Call the retained vertices of $B$ outside all the cycles ordinary.

Represent each ordinary vertex of $Z$ by itself, and each vortex vertex of $Z$ by one of its bag indices, using itself for a cycle vertex. The images lie in one connected component $L$ of the drawing. Indeed $Q$ contains the compressed tree, and its edges either remain edges or have both images on one cycle. A used cycle lies wholly in $L$ with its center.

In $L$ make each cycle vertex a child of its center. Each ordinary vertex takes its compressed parent if present. This link is in $B$ because an ordinary vertex lies in no vortex. These choices give a rooted forest with at most $k+1$ roots, since only the compressed root can be a root besides the centers. A root path contains at most one cycle vertex. Its ordinary portion follows the compressed tree.

Apply Lemma 4 with $g=k$, $p<=k+1$. Within every resulting bag keep ordinary vertices, replace a cycle vertex $x$ by $Y_x ∩ Z$ and omit the centers. This is a tree decomposition of $Q$. Edges in $B$ have their endpoints covered since each cycle vertex belongs to its own bag. A vortex edge has a common index. For a vortex vertex, the subtrees at its bag indices have connected union because these indices form a connected set on the cycle and subtrees at consecutive indices meet. Ordinary vertices retain their subtrees.

A root path meeting a cycle vertex requires at most $k+1$ singleton paths for that vertex's bag and one lifted path for its ordinary portion. This portion cannot contain a star link between ordinary vertices, since such a link starts at the compressed root. A path with no cycle vertex can use at most one star link, at its start. The initial vertex and the remaining lifted path suffice. Thus at most $k+2$ paths of $T$ cover the contribution of any forest path. Each bag is covered by at most $b$ paths.

Assign the mass at each $z in Z$ to a containing bag. Assign each $K$'s full mass to a bag containing all its neighbors in $Z$. This bag exists since the neighbors form a clique. Pairwise intersecting subtrees have a common node, as the deepest of their top vertices in any rooting belongs to all of them.

Delete a centroid bag. A remaining component meeting $Z$ has its surviving vertices of $Z$ connected in the residual torso by replacing excursions through the $K$'s by clique edges. Each attached $K$ has its mass assigned on the same side, so the component has at most half the mass of $C$. A component missing $Z$ lies in one $K$. Deleting all covering paths only shrinks components. This proves Lemma 5, and Theorem 1 follows from Lemma 2 and Theorem 3. #endmark

#pagebreak()
= 7. Dependence on small masses

The uniform sampler spends a factor proportional to $1/epsilon$. Allowing the test to use arbitrary vertex masses gives a smaller dependence in an existence theorem. The argument adapts the price and entropy approach in #refn(1).

#result[
  #labeltext[Theorem 6.] Suppose both parameters $D,epsilon$ are fixed and one of the two alternatives in Section 1 holds in every nontrivial strongly connected induced subgraph for every probability measure. Then the loss is at most
  $ 576(1+log n)(1+log(1+log(1/epsilon))). $
]

Take arbitrary nonnegative prices $c_e$. In a current subgraph $H$ put $w_e=c_e ell_e$ and $W=sum_e w_e$. Give each endpoint half of $w_e$, giving both halves to the same vertex for a loop. Write $a_v$ for the resulting mass at $v$. When $W>0$ take $mu(v)=a_v/W$. Set
$ h(x)=-x log x-(1-x)log(1-x), quad psi=576/D (1+log(1+log(1/epsilon))), $
using $0 log 0=0$.

Suppose the price of the outgoing boundary of every set $S$ is at least $psi W h(mu(S))$. The same holds for incoming boundaries by taking complements. We show that every set $X$ of mass at least $epsilon$ reaches mass greater than $3/4$ within distance $D/36$, in either orientation.

For the outgoing orientation write $f(v)=d_H (X,v)$, $S_t={v:f(v)<=t}$, $F(t)=mu(S_t)$ and
$ L(t)= F(t)+1/W sum_(e=(u,v)) c_e min(ell_e,max(0,t-f(u))). $
An unreachable tail contributes zero. Each nonzero summand has its tail in $S_t$ and the tail holds at least half this arc's mass. Hence $F<=L<=3F$, and also $L<=2$. This nondecreasing function has finitely many affine pieces and jumps. Away from their endpoints,
$ L'(t)>= c(partial^+ S_t)/W >= psi h(F(t)). $
Here $partial^+ S_t$ is the outgoing boundary. Each arc on it has $f(u)<=t<f(v)<=f(u)+ell_e$, so contributes its full price to the derivative before normalization.

For $0<F<=3/4$, $h(F)>= F(1+log(1/F))/5$ as $log(4/3)>1/4$. It follows that
$ L' >= psi/15 L (1+max(0,log(1/L))). $
Use $U(s)=-log(1+log(1/s))$ for $0<s<=1$ and $U(s)=log s$ for $1<=s<=2$. As long as $F<=3/4$, $U(L(t))$ grows at rate at least $psi/15$ between jumps. Jumps increase it. Its available range from $L(0)>=epsilon$ is at most $log 2 + log(1+log(1/epsilon))$, strictly less than $psi D/(36 times 15)$. This proves the growth claim. Reversing arcs preserves the endpoint masses.

#pagebreak()
= 8. Paying for cuts and obtaining marginals

Under the boundary assumption, separation is impossible. Growing forward from $P$ and backward from $Q$ gives intersecting sets, hence a path of length at most $D/18$. For a center $z$, grow forward from its out-ball and backward from its in-ball. At radius $D/3+D/36<3D/8$ both balls about $z$ have mass greater than $3/4$. Their intersection has mass greater than $1/2$.

== A potential for priced length

Use
$ Phi(H)= W + sum_(v:a_v>0) a_v log(W/a_v), $
with value zero for $W=0$. As a function of the vertex mass vector this is coordinatewise nondecreasing. At positive coordinates the derivative with respect to $a_v$ is $1+log(W/a_v)$, and continuity covers the boundary. For a partition into classes of masses $p_i$ under $mu$, summing the potential on each class with the parent's vertex masses gives
$ Phi(H) - W sum_(i:p_i>0) p_i log(1/p_i). $
Recomputing on the induced subgraphs can only reduce this sum. The formula follows by expanding the logarithms, with zero classes omitted.

Pass to strongly connected components for free and stop at singletons. If $W=0$, delete all positive-length arcs at zero price. All remaining paths have length zero. When $W>0$ and a set violates the boundary assumption, delete its outgoing boundary and recurse on the two sides. The violating set has mass strictly between zero and one, and the cost is less than $psi$ times the decrease of potential.

When the boundary assumption holds, use the center just found. Take a uniform radius in $[3D/8,D/2]$ and cut the two boundaries of Section 3. The expected price is at most $16W/D$ by the same interval calculation, so some choice costs at most this much. Finalize the intersection, of weak diameter at most $D$, and recurse on the other classes. Omitting the intersection saves at least $W/2$ in potential by its inherited mass. Again the price is at most $psi$ times the decrease.

== One distribution for all arcs

All continuing classes are smaller and induced. The costs telescope to at most $psi W(1+log n)$ for the original $W$, by the entropy bound $log n$ on $n$ points. This holds for each choice of prices.

Let $K$ be the convex hull of incidence vectors of admissible deletions plus the nonnegative orthant. It is closed since the hull is compact. Put $p_e=psi(1+log n)ell_e$. If $p$ were outside $K$, a nearest point $v$ would give $c=v-p$ satisfying $c dot y >= c dot v > c dot p$ for every $y in K$, by minimizing squared distance along segments. The coordinate rays imply $c>=0$. This contradicts the deletion just obtained for those prices. Thus $p in K$, which gives a convex combination with the required marginals. This proves Theorem 6. #endmark

#pagebreak()
= 9. Scope and related work

For a fixed excluded minor the loss is logarithmic by Lemmas 2 and 5 and Theorem 3. For Euler genus $g$, Theorem 6 also gives loss
$ 576(1+log n)(1+log(1+log(16g+28))). $
For treewidth $w$ replace $16g+28$ by $8w+12$. The theorem applies without any structural restriction at $epsilon=1/n$, since some atom has mass at least $1/n$. This recovers the general asymptotic bound of #refn(1), Theorem 2.1, also obtained with a faster algorithm in #refn(2). It leaves open an unrestricted $O(log n)$ loss or a general improvement of the second factor.

An and Filtser #refn(3) obtain a loss linear in pathwidth and discuss prior bounds for planar digraphs. Kawarabayashi and Sidiropoulos #refn(4), Theorem 1.4, obtain $O(log^2 n)$ for planar quasipartitions, which constrain every surviving directed path. Here paths between different components can be arbitrarily long. The three-path planar separator also appears in Chekuri and Jain #refn(5), Corollary 3.8. Our use of a prefix and a suffix seeks a single cut or center per subproblem.

Abraham and Gavoille #refn(7) give shortest-path separators for excluded minors. Włodarczyk #refn(8), Theorem 41, gives a near-linear hierarchical construction using a polylogarithmic number of paths from supplied trees. Our structural argument uses a given tree after deleting a bounded set and adapts the surface decompositions in #refn(6). The polynomial enumeration in this paper provides no near-linear bound for general excluded minors.

== Finite checks

The accompanying code uses rational probabilities to integrate 11,329 intervals of possible radii in 4,189 small sampler instances. It also checks 51 examples of the mass and endpoint tests. It enumerates candidate paths and does not construct the minor structure decomposition. The proofs are independent of these tests. No human expert review has been completed.

== References
#papers(false)

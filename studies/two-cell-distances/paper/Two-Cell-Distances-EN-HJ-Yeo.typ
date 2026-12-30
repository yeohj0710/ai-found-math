#import "layout.typ": setup, sec, label, frame, note, first, num, sea, amber, soft
#import "diagram.typ": tags, constraint, crossing
#let ko = false
#let title = "Two-Cell Decoding of Exact Distances in Sparse Graphs"
#show: setup.with(ko: ko, title: title)


#first(title, [
How much information can one recover from two real values? On a graph of bounded degree, even a choice of any two cells and a smooth function from a fixed countable menu can require $n^2 \/ 2^(O(sqrt(log n)))$ cells for exact distances. Storage can be arbitrary. For each fixed $0<tau<1$, $c>=0$ and positive integer $D$, a distribution on polynomially bounded positive integer lengths forces at least $n^(2-tau)$ cells with probability at least $1-1\/n$, for each fixed menu of at most $n^c$ polynomial tests per request of total degree at most $D$. The menu is fixed before the random lengths are drawn. A test must stay nonzero as a polynomial in the answer once the two selected values are inserted. We use the same obstruction to study temporary distance labels in ordered single-source search.
])

== Three marks on one path

Give each requested path three distinguished edges. Any two of the marks identify its endpoints. In the example below, both paths use middle state 3. Seeing that state and start 4 forces finish 2.

#tags()
#note[Figure 1. Two of the one-coordinate calculations in the construction. State numbers are shown inside the circles. The actual graph replaces every change of coordinate by two trees and a matching.]

== The role of the storage model

The two values may have been produced by unrelated calculations. They may contribute with opposite signs. We prove a linearization statement without assuming that the procedure producing the cells is even continuous. A counting argument then limits how many different triples the cells can jointly support.

#pagebreak()

#sec(1, [Results and the model])

All logarithms have base two. A dictionary is a finite list of real cells. Its contents may be chosen by any means, even separately for each input. An answer is #label([available]) if some two cells, possibly the same, give that answer under one of a fixed countable family of smooth real functions on open subsets of the plane. Zero- and one-argument functions are allowed too. Smooth means infinitely continuously differentiable. The family may depend on the graph topology and the question. It is fixed before the variable weights are chosen.

Cell indices and the function can depend arbitrarily on the entire input. The functions need only work at the selected points. They need not even be correct on adjacent inputs. A countable collection of branches is allowed, including a separate branch for an equality. In particular a single winning pair in an arbitrarily large minimum suffices. There is no bound on discrete information or on computation used to select it. Every real input used as a numerical parameter of a branch must be among the two cells, apart from fixed constants or explicitly exempt weights. A bit interleaving encoding with unrestricted digit extraction as a real-valued decoder is outside this definition.

This includes any answer algebraic over two cells and a fixed countable field. Clear denominators in an algebraic relation to get a polynomial in the two cells and the answer, nonzero as a polynomial in the answer at these parameter values. The branch obtained below is a smooth extension from a simple root of a differentiated relation. No smooth global radical at a singular point is claimed. At a root of multiplicity $t$ differentiate $t$−1 times in the answer. Its derivative there is now nonzero, so locally the root is a smooth function of the two parameters for this differentiated equation. For each polynomial its simple-root locus has a countable cover by such charts. Indeed each point has an ambient open box with this property, and a countable basis of rational boxes gives a countable subcover by retaining one chart for each contained basis box. There are countably many polynomials. We give the elementary local graph argument in Section 2. In particular the model allows subtraction, division where defined, and roots, as well as smooth operations such as exponentiation.

#pagebreak()

== What two stored values can reveal

#frame[#label([Theorem 1 (distances).]) For every sufficiently large $n$ and every $η$ > 0 choose a connected simple undirected topology on $n$ vertices, of maximum degree at most eight, and an open product box of lengths in (1,1+$η$) as below. For every subsequently fixed countable decoder family, there are lengths in this box for which exact availability of all distances requires at least 
$ frac(n^2, 2^(O(sqrt(log n)))) $
 cells. Every edge is on a triangle and uniquely shortest between its endpoints. More precisely the topology and open product of length intervals can be chosen independently of the decoder family. For every fixed family the bound holds on a dense residual subset of the box of marked lengths after fixing all the other lengths anywhere in their intervals. These other lengths may be used freely as constants in the decoders. A residual subset here contains the complement of a countable union of closed sets with empty interior, relative to the open box. Bidirecting the edges with equal lengths gives the same result for directed distances.]

The hard pairs are fixed in advance. On the same generic inputs, any $Q$ of those pairs need $Omega(Q \/ log^2(2+n))$ cells for $Q$ positive. In particular the lower bound is robust to omissions. It also bounds the total number of real entries in exact two-hop labelings allowing arbitrary hubs, since an attaining hub supplies two entries whose sum is the distance. There is no restriction on how many entries one examines to find the hub. This is a bound in real cells with an output condition, not a bit lower bound or a time lower bound for unrestricted all-pairs algorithms.

#label([Theorem 2 (ordered search, informal).]) On sparse directed graphs, even with the source distances supplied, ordered recursive searches with the local price requirement of Section 5 take $n(log n)^(1\/2-o(1))$ work in lower-bound order. One may decode each local price from any two real values ever held in the computation. The cells need never coexist. The result tolerates a choice of threshold in a factor-two range at each call, independent horizons and paid omissions. It gives no such lower bound for returning just the source distances.

#label([Theorem 3 (integer lengths, informal).]) Sections 10 and 11 give a bound of $n^(2-tau)$ real cells for any fixed $0<tau<1$ on graphs with polynomially bounded integer lengths. Here each request may choose among polynomially many algebraic tests of bounded degree. For sums the hard weights can be constructed deterministically.

We first pass from arbitrary storage to a linear problem. Next we prove a bound for sparse rows in the spans of pairs of vectors. The dependence on the number of rows #label([in a single group]) will matter for Theorem 2.

#pagebreak()

#sec(2, [Reduction to linear combinations])

We record elementary smooth facts for completeness. A scalar smooth equation $g(u,v)=0$ with one real $v$ and $g_v != 0$ at a solution gives a smooth local graph $v=h(u)$. Take a small box with derivative of constant sign bounded away from zero, and shrink the $u$-box to keep opposite signs on the two $v$-faces. Existence and uniqueness follow by continuity and monotonicity. The mean value estimate in $v$ and bounded first derivatives in $u$ give a local Lipschitz bound on $h$. Applying the differentiability expansion to the equation gives $D h= -g_u \/ g_v$ along the graph. Repeated differentiation gives smoothness. For $r$ equations in $m$ variables with a nonsingular $r times r$ minor of the Jacobian at a common zero, solve for those $r$ variables as follows. Solve one at a nonzero pivot and substitute. Row elimination shows the remaining minor after removing the pivot is invertible. Induction parametrizes the local zero set by the remaining variables, with tangent space the kernel of the equation derivatives. This last assertion follows by differentiation and dimension, since the remaining variables themselves are chart coordinates.

#label([Scalar critical values.]) For a smooth real function on an open subset of $RR^s$, the image of the set where its differential vanishes can be covered by intervals of arbitrarily small total length. We include the scalar case of Sard'$s$ argument. For $s$ = 0 the assertion is immediate. For $s$ positive divide the critical points according to whether some derivative of order 2 through $s$ is nonzero. At such a point let $j$ be the least such order. A derivative of order $j$−1 vanishes there with nonzero gradient. The subset with these vanishing lower derivatives lies locally on its smooth zero graph. The function restricted to this graph is critical at the points in question. Induction applies on its charts of dimension $s$−1. Use a countable cover as in Section 1 for each choice of derivative. Countable unions preserve the assertion by assigning summable length budgets.

At the remaining critical points all derivatives of orders 1 through $s$ vanish. Work on any closed cube contained in the domain. Subdivide each side into $m$ equal pieces. In every small cube meeting this set, expand at one such point along a line segment to any other point of the cube. Integrating the bounded derivative of order $s$+1 successively gives oscillation at most $C m^(-s-1)$ there, with $C$ independent of $m$. The total covering length is $O(1\/m)$. A countable cover of the domain by closed cubes finishes the proof.

#pagebreak()

== Linearization without a storage rule

#frame[#label([Lemma 1.]) Let $x in RR^a$ vary in an open box. Prescribe countably many finite systems of affine answers $A x+b$, and countably many smooth maps $F$ on open sets of real cell vectors $z$ for each such system. On a common dense residual subset of the box, every realization 
$ F(z)=A x+b $
 satisfies $op("im") A subset.eq op("im") D F(z)$. No map from $x$ to $z$ is assumed.]

_Proof._ Fix $F$ and a nonzero column $c$ of $A$ corresponding to $x_j=t$. The bad solutions where $c$ is outside the derivative image form a countable union of compact sets in $(x,z)$. In fact, exhaust the open domains by compact boxes, impose the equations, and fix the rank $r$ by vanishing of the minors of size $r$+1 in $D F$ and a minor of size $r$ with absolute value at least $1\/m$. Also require a minor of size $r$+1 of $[D F quad c]$ of absolute value at least $1\/m$. Range over the minors and positive integers $m$, with empty minor one. This covers all bad solutions.

Hold the other coordinates of $x$ fixed, writing the target as $c t+b'$. Choose a linear functional $h$ with $h(c)=1$. Set 
$ f(z)=h(F(z)-b'), quad G(z)=F(z)-b'-c f(z). $
 A solution gives $t=f(z)$ and $G(z)=0$. At a bad solution, $D f$ vanishes on $op("ker") D G$. Indeed a nonzero value on a vector in this kernel would put $c$ in the image of $D F$. Choose equations of $G$ with independent differentials spanning the row space of $D G$ there. The zero set of these equations locally forms a chart with tangent space $op("ker") D G$ at this point. Thus $f$ restricted to the chart is critical there. This includes the empty set of chosen equations. For each choice of equations and rank take countably many such charts on the open set of independence. All bad solutions of that choice and rank give critical points on them.

The scalar result shows that the exceptional $t$ in this section contain no interval of positive length. Consequently the projection to $x$ of each compact set above has empty interior, and is closed. Take the union over columns and prescribed maps. Its complement is dense. In any open subbox one can successively choose nested closed balls of positive radii tending to zero, each inside its predecessor and disjoint from the next closed exceptional set. Their common point avoids them all. This proves the lemma. $□$

For a fixed finite selection of answers and a fixed choice of cells and branches per answer, take $F$ to have those output coordinates. Each row of $D F(z)$ is supported on at most two cell positions. There are countably many choices even allowing any finite dictionary size. Lemma 1 gives $A=D F(z) B$ by solving for one column of $B$ at a time. Thus each row of $A$ is a linear combination of at most two rows of $B$. This argument holds simultaneously over all choices. It never differentiates storage, an address computation, a test or a choice among minima.

#pagebreak()

#sec(3, [A bound for three marked coordinates])

#frame[#label([Lemma 2.]) Over any field, partition the coordinates into groups. Each target row has exactly three nonzero coordinates in total, all in one group. No pair of coordinates occurs together in two target rows. There are at most $M$ rows in each group, with $M >= 1$. If all $Q$ rows belong individually to the spans of at most two out of $S$ dictionary vectors, then 
$ Q=O(S log^2(2+M)). $
 ]

_Proof._ We may assume $Q,S>0$. Add one zero vector. Use a multigraph with vectors as vertices and one edge per chosen representation $y_e=a_e x_u+b_e x_v$. Both coefficients can be taken nonzero, using the extra zero vertex for any one-vector representation. Color the edge by the group of its three coordinates.

In a connected component with $v$ vertices, at most $v$ colors occur. One row of each color gives linearly independent rows in a space spanned by $v$ vectors. Fix a spanning tree. For each present color project all vectors to its coordinates. Identify proportional nonzero vectors, and identify all zeros with one another, separately from the nonzero vectors. Every edge of any other color now has coincident ends because its coefficients are nonzero. Keep just edges of the chosen color, allowing loops. Their graph on the resulting classes is connected, since the image of the spanning tree connects the classes using only that color between distinct classes. Its vertex count is at most one plus the number of tree edges of that color. Summed over colors this gives at most $2v-1$ vertices. Choose one representative per class and absorb the nonzero rescalings into the two coefficients, also retaining nonzero coefficients for zero endpoints. The edge equations still hold in the projected coordinates. This accounts for sharing across all the groups without a factor for their number.

#pagebreak()

== Counting edges in a small ball

Consider one projected graph of at most $M$ edges. While an edge remains, pick a vertex incident to one and take balls of successive integer radii in the remaining graph. For a ball of radius $r$ let $I_r$ count internal edges and $J_r$ all edges with at least one endpoint in it, counting each edge once. We have $I_1 >= 1$, $I_(r+1) >= J_r$. Some $r=O(log(2+M))$ has $J_r <= 2 I_r$, since otherwise the internal count more than doubles. A radius-zero ball may also qualify. Delete the ball and all incident edges, charging their count to twice the number of internal edges.

On the ball take a tree rooted at its center $o$ of depth at most $r$. Solving each tree equation downwards gives 
$ x_u=c_u x_o+w_u, quad c_u != 0, quad |op("supp") w_u| <= 3r. $
 At the root take $c_o=1,w_o=0$. Each step adds at most the three positions of its edge. If $a_e c_u+b_e c_v=0$ on every internal edge, each target support lies in the union of the two endpoint supports of $w$. Otherwise solve one noncancelling equation for $x_o$, whose support then has size at most $6r+3$. Every $x_u$ now has support of size at most $9r+3$, and their endpoint supports cover each target.

In either case assign one fixed set of at most $9r+3$ coordinates to each vertex of the ball. For each internal edge at least two of its three coordinates occur together at one endpoint. Charge that pair at that endpoint. No pair can be charged twice. This gives at most $binom(9r+3,2)$ charges per vertex, including loops. The deleted balls have disjoint vertices. Summing and using the projected vertex counts proves the assertion. $□$

#constraint(ko: ko)
#note[Figure 2. The target has marks 1, 3 and 4. Charge the pair 1 and 4 at the first endpoint. The same pair cannot pay for another target.]

Three positions matter. For two positions the $2r$ unit vectors in two blocks give $r^2$ distinct pair sums. For three positions, allowing three probes would likewise make the marked rows alone easy. Neither observation resolves the full distance problem for three probes.

#pagebreak()

#sec(4, [Sparse graphs with many identifiable paths])

For an integer $d >= 1$, put $B=2^d, w=2B, m=B^d$. There are $2d+1$ successive layers of states in ${0,dots.c,w-1}^d$. Each step replaces one coordinate by any allowed value. Use the coordinates in order for two full sweeps. Split every state into input and output joined by an edge. Mark these split edges in the initial, middle and final state layers.

From each old state output use a complete binary tree with $w$ leaves indexed by the new coordinate. Into each new state input use a reversed tree with $w$ leaves indexed by the old coordinate. Connect the matching leaves by one edge per replacement. The roots are the output and input themselves. All steps therefore have the same depth. A forward route between external endpoints has 
$ H=2d(2 log w+2)+1 $
 edges including the splits. The graph has maximum degree three and at most $12d w^(d+1)$ vertices, from at most $2(2d+1) w^d$ split vertices and fewer than $4w$ tree vertices per old state per step. Every state can be reached from some initial state and continued to some final state. Any initial state can reach any final one. This also connects the underlying undirected graph.

For Theorem 1 forget orientations. The designated requests are from initial input $2a$ to final output $2z$, for $a,z in {0,dots.c,B-1}^d$. Set lengths provisionally to one, adding $theta Delta^2$ to a matching edge changing its coordinate by $Delta$. Take positive $θ$ so small that every edge has excess less than $min(eta\/2,1\/4)$ and every forward route has total excess less than $1\/2$. A route with a backward step has at least $H+2$ edges by the unit layers. For one coordinate the two changes sum to $2(z_i-a_i)$, and the sum of their squares is uniquely minimized at equal changes. These values are integral and the intermediate state $a+z$ is legal. A sequence of states fixes the matching edges and the paths through the trees. Hence the optimal route is unique. Its three marked positions name 
$ 2a, quad a+z, quad 2z. $
 The layer is part of a mark. Any two positions identify the requested pair.

#pagebreak()

== Triangles and exact size

Add a new common neighbor to both endpoints of every original edge, retaining that edge. The resulting graph has at most $64d w^(d+1)$ vertices since the original degree is at most three. For an exact vertex budget choose $d$ largest with $64d w^(d+1) <= n$. To fill the remaining places, start with an edge from an original vertex to a new one and repeatedly add a common neighbor to the last two vertices, keeping the newest two for the next step. Maximum degree stays at most eight, and every edge lies on a triangle. Give new edges lengths just above one. Move all lengths into an open product box within $(1,1+min(eta,1\/2))$, preserving every strict terminal optimum in the original graph. This is possible by finiteness of simple paths and continuity, even for edges provisionally at one. Adding each successive common neighbor leaves all previous distances unchanged since two edges cost more than the edge already present. Every single edge is uniquely shortest for the same reason and simplicity.

Fix the unmarked lengths. Every designated distance is affine in the marked ones with exactly three unit coefficients. Use Lemmas 1 and 2 with one group and $M=m^2$, allowing any subset of the requests. Maximality of $d$ gives 
$ d^2<=log n<log(64(d+1))+(d+2)^2=d^2+O(d). $
 Consequently $m^2 \/ log^2(2+m^2) >= n^2 \/ 2^(O(sqrt(log n)))$. This proves Theorem 1.

== An example of the separation

For the lower path at the start of Figure 1, $a=0$ and $z=3$. If the middle coordinate is $b$, the squared-change part of its length is proportional to
$ b^2+(6-b)^2=18+2(b-3)^2. $
The other path has $a=2$ and $z=1$, so the corresponding expression is
$ (4-b)^2+(2-b)^2=2+2(b-3)^2. $
Both minima are at 3, and each alternative integer increases the sum of squares by at least two. Small changes in the marked edge lengths preserve both choices. The resulting distances can vary in three marked coordinates each, with just one coordinate shared.

#pagebreak()

#sec(5, [The directed search condition])

Fix $0<epsilon<1$, $L=log n$, and an integer $2<=K<=n^(1-epsilon)$. Consider a directed graph with positive real lengths, distinct true distances $d$ from a source $s$ and unique shortest-path tree $T$. The graph, identifiers and $T$ are fixed discrete inputs. The arc lengths and even all the true distances indexed by vertex may be supplied. Apart from this fixed discrete input, independent coins and a transcript of $C$ ternary answers, no information from the weights determines the discrete hierarchy described next. The tests yielding these answers may be arbitrary. In particular ordinary comparisons qualify. No order advice is supplied.

The hierarchy is a finite rooted ordered tree of nonempty vertex sets. The root contains everyone. At a node $X$ with set $U$, its children are disjoint subsets of $U$ ordered by $d$, with all distances in an earlier child smaller than all those in a later child. A base has no children and reveals the order of all of $U$. At any other node, called ordinary, use integers 
$ max(2,ceil(K/2))<=k<=K, quad k<=R<=n^(1-epsilon). $
 Every vertex on some directed path of $k$ vertices in $T[U]$ must belong to a child. Other vertices may stop anywhere. Ordinary nodes need not have children. Only the hierarchy, node types and base orders need be determined by the transcript with the fixed data and coins. All local choices below, even $k$ and $R$, may be existential.

At an ordinary node let $alpha=min_U d, beta=max_U d$. An entry walk is 
$ z,u_1,dots.c,u_i, quad d(z)<alpha, quad d(u_j)>=alpha, quad 1<=i<=R. $
 Its head is $u_1$, its arrival is $d(z)$ plus its length. Let $mu_(h)(v)$ be the minimum arrival at $v$ over such walks with at most $h$ arcs, infinite if none exists. Use the graph induced by vertices with finite $mu_R$, taking connected components after forgetting orientation. This graph is not restricted to $U$. A head $x$ is active if $k$ distinct vertices in $U$, including $x$, have entry walks headed by $x$ whose every prefix after crossing has arrival $mu_(R)(v)<=beta$ at its last vertex $v$.

#pagebreak()

== Allowances and charges

In each component with an active head, choose $k$ distinct vertices of the component. For each either pay one or make available a price for an entry walk ending there. Its #label([full arrival]) must be at most 
$ mu_(h)(v),quad h=min(R,ceil(32 log(2k))). $
 The value made available may be this arrival, the length starting at $z$, or the remaining length after the crossing arc. The endpoint need not be an activity witness. A call may instead skip only the numerical and per-endpoint obligations and pay $k f_X$, where $f_X$ counts components of $T[U]$ containing a $k$-vertex directed path. The passage requirement and the ordering rules hold even at a fully paid call. Let $E$ be the sum of all payments. Full enumeration of $U$ would cost at least $k f_X$. Exact short-horizon searches returning $mu_R$ up to $β$ can use the activity witnesses without payments.

Use the decoding model of Section 1 with a common countable menu across coin outcomes. Let $S$ be the number of real values ever supplied or made available as cells, counting each distinct value just once. This includes any supplied edge lengths or true distances when used as cell parameters. Fixed literals can instead be part of the decoder menu. We charge neither the selection of pairs nor the decoding. A price need never be materialized. For the time consequence, include preprocessing, allow $O(n)$ initial cells, and require a step to generate at most a bounded number of additional cells or test results, or to cover a bounded number of payment units. For example the restriction on cells holds with comparison and addition, even allowing other constant-output arithmetic.

#frame[#label([Theorem 2.]) For all sufficiently large $n$ there is a single simple strongly connected topology of bounded degree on $n$ vertices on which, for each fixed countable decoder menu, a finite distribution of positive lengths with fixed $T$ gives 
$ n+C+S+E >= frac(c_epsilon n sqrt(L),2^(O(sqrt(log L)))) $
 except with probability at most $2^(-Omega_(epsilon)(min(n,(n\/K)L)))$ for any always correct algorithm, including its independent coins. Every vertex belongs to a directed triangle and every arc is uniquely shortest between its own endpoints. Hence the worst-case expected time in the stated model excludes $O(n L^(1\/2-c))$ for any fixed $c>0$. ]

#pagebreak()

#sec(6, [A family with many local searches])

Write $N$ for the largest power of two at most $n\/64$, $ell=log N$, $P$ for the least power of two at least $K$, and $H$ for the largest power of two at most $epsilon ell\/2$. The $H$ in this section is unrelated to the grid depth. Use spine vertices $v_i$ in order from source $v_(-2N)$ through $v_(N-1)$, later padding on the right to reach exactly $n$ vertices. Nominal keys are nominal source distances with $2N$ subtracted. Write $kappa(x)=d(x)-2N$ for the actual distance after perturbation. In comparisons with a cut use $kappa$, with the cuts $alpha,beta$ and the arrivals shifted by the same $2N$. Nominal keys estimate gaps only. Lengths of individual arcs are never shifted. A spine vertex has key $i$. Use unit forward arcs and unit reverse arcs over each two steps. The main spine has indices from 0 to $N-1$. Gap $j$ is strictly between spine keys $j$ and $j$+1. Unless otherwise specified, a tree arc is priced by the positive difference of its keys.

#label([Teeth.]) The anchors are $t=a P$ with $0<=t<=N-2$, numbering $M=Theta(n\/K)$. Start a separate path of $K$ new vertices from each $v_(-2N+1+a)$ for $0<=a<M$. Assign the paths to the $M$ anchor gaps by a uniform permutation. At gap $t$ give position $r$ the key $t+8\/25+2r\/(25K)$, $1<=r<=K$. Add unit reverse arcs over every two steps along each path, counting its parent as position zero.

#label([Leaves.]) For each $h=ell-H-1,dots.c,ell-2$ set $u_h=2^h$. In each aligned block of $4u_h$ consecutive main indices, pair the indices congruent to $h-(ell-H-1)$ modulo $H$ in its first quarter to the indices of the same residue in its third quarter by a uniform bijection. All choices are independent, including of the teeth. For large $n$ each group has size $u_h \/ H$. There are $N\/4$ pairs with distinct origins and distinct destinations since the $H$ residues differ. For a pair $(i,j_i)$ attach a leaf $w_i$ to $v_i$ with key $j_i+3\/5$ and return arc of cost $10N$ to $v_(i-1)$. We have $u_h<=j_i-i<4u_h$. Only the arc lengths depend on these assignments.

For $b=ceil(sqrt(L))$ and $K<b$ this graph with padding already suffices. Otherwise choose $d$ largest with 
$ 4096d(2 dot 2^d)^(d+1)<=b, quad w=2 dot 2^d, quad m=2^(d^2), quad D=ceil(ell\/m), quad J=ceil(ell\/D). $
 Here and below the dimension $d$ is distinguished from the distance function $d(v)$ by its argument. Eventually $d$ exists and grows, $J<=m<=b\/4096$, and $m>=b\/2^(O(sqrt(log b)))$ by testing $d+1$. Let $λ$ be the largest power of two at most $K\/b$.

#pagebreak()

== The grid copies

#label([A region at each anchor.]) Use $λ$ disjoint copies of the directed grid of Section 4 with the given $d$. Keep just the vertices and arcs on forward paths between permitted external states, whose vectors have even coordinates. This keeps all the optimal paths. Direct the tree edges as in the forward construction, and distinguish one group of marked arcs per grid copy at each anchor. Initially give every forward grid arc cost one plus the squared change on a matching arc, with no change term elsewhere.

From $v_t$ enter a region root, then use a complete binary tree to $m$ ports indexed by permitted initial states. From each port a complete binary tree leads to that initial input in the $λ$ copies. Identify the leaves with these inputs, with a trivial tree identifying the port and input. At each permitted final output in each copy, attach a complete binary tree rooted at that output with $W$ leaves, $W$ the least power of two at least $K\/(lambda m)$. Call all vertices of these last trees the bulk. All routes into a bulk tree go through its final mark when coming forward from a port.

The bulk has at least $K$ and fewer than $4 K$ vertices. The number outside it in the region is at most 
$ 12 lambda d w^(d+1)+2m+2m lambda<K/16. $
 Here $lambda b<=K$ and $m<=b\/4096$. All forward arcs advance one layer and have positive cost. Use unit initial prices on the additional tree arcs and the entrance. Scale the forward costs including the entrance down together so every forward path costs less than $1\/32$. Give each forward two-arc path with all three vertices inside the region a reverse arc of cost one, without duplicates. In particular this rule excludes the entrance from the spine. Give the root an exit costing $40 N$ to $v_(-2N+1+a)$ for $t=a P$.

#label([Entries.]) For $1<=j<=J$ let 
$ L_j=P ceil(2^(min(j D,ell))/P)+j,quad delta_j=1+2^((j-1)D)/16. $
 Choose $J$ distinct ports per region and number them 1 through $J$. Attach a satellite $y_(t j)$ of key $i+9\/50$ to $v_i$ with $i=t-L_j$. Give it a return of cost $10N$ to $v_(i-1)$ and an arc to port $j$ of cost $L_j+delta_j-9\/50$. Its nominal arrival is $2N+t+delta_j$, or $t+delta_j$ in shifted units. The parent indices are distinct since $i equiv -j mod P$ and $J<P$, and exceed $-2N$. The offsets $L_j$ increase strictly.

#pagebreak()

== Degree and path checks

We have $K M<=N+K$, $K=o(N)$, at most $5 K M$ vertices in regions and at most $K M$ satellites. This leaves room for padding. The trees, the matchings and the distinct attachment positions give bounded degrees, including after adding two-step reversals. All vertices of a region belong to forward paths of at least two internal steps. On any such path the overlapping triangles connect it in both directions. The same applies to the spine and teeth. The region entrances and exits and the leaf and satellite triangles give strong connectivity and a triangle through each vertex.

Region keys are given by entering from $v_t$ and taking minimum-cost forward paths. All other incoming routes cost strictly more. Indeed for the proposed keys every arc costs at least its head key minus its tail key, all the nonforward alternatives into these regions have strict slack, and paths of equality exist from the source. Every region key lies between $t$ and $t+1\/32$. Resolve any forward ties by small perturbations common to all permutations. All tree paths are then unique. Every internal forward arc is uniquely shortest for its endpoints by the layer change and the cost of any reversal or exit. For a reverse arc, changing layer by minus two using just one reversal permits no forward steps. Two reversals already cost more. This same reasoning applies to the teeth with their parents and to the spine, where excursions to a different spine vertex require an expensive return or exit. A leaf return and a region exit are forced for leaving those sets. A satellite entry costs less than $4N$, its return $10N$, and a detour through its region would pay $40 N$. These checks also show simplicity.

Use open boxes of sufficiently small positive lengths around the tie-resolved choices, preserving all the strict inequalities, all prescribed key orders and the unique optimum of each permitted external pair. More explicitly, preserve strict nominal simple-path length differences, keep simple-path errors from nominal below $1\/1000$, and preserve any smaller separations used for key order. There are only finitely many paths and permutations. The order of any nominally tied region vertices and their tree choices can be fixed independently of both permutations. The same topology and tree work throughout.

For each permutation choice, fix the unmarked lengths and then select marked lengths as in Lemma 1 for all possible collections of the relevant affine answers. There are only finitely many walks within the horizon. A source prefix is a fixed tree path. Thus there are countably many systems with decoder choices, including any finite dictionary size. Choose one such good input per permutation choice. Only the permutations are random in this finite input distribution.

#pagebreak()

#sec(7, [Intervals forced by a short transcript])

Fix the coins. A transcript determines the order of the teeth. As long as two entire teeth are together, each passes in full to the union of the children at an ordinary split, since $k<=K$. Finiteness gives either a base revealing their order or a separation ordering a vertex of one against a vertex of the other. Their gaps are disjoint. Thus a transcript has probability at most $1\/M!$, and at most $3^(c+1)$ transcripts have $C<=c$. The last half of the factors in the factorial show that, except with probability $2^(-Omega_(epsilon)((n\/K)L))$, 
$ C=Omega_(epsilon)(n L/K). $
 This suffices for $K<b$. Henceforth $K>=b$.

Put $q=m$ and $u_0=2^(ell-H-1-q)$. Eventually $32<=q<=H\/8$. Then $u_0>=N^(1-9epsilon\/16)\/2$, so $u_0\/(n^(1-epsilon)+P)$ dominates every fixed power of $L$. Ignore the at most $K$ origins with $i<K$. For each other origin of scale $h$ follow $v_i,w_i$ while together.

The main indices present in each such call form an interval containing $[i,j_i]$. Indeed this is true at the root. Its length exceeds $K$, so every main vertex there must pass at each ordinary split. Child pieces of this interval are consecutive by order, and while the pair stays together every intervening key must follow. Whenever the interval or a nonempty immediate child piece starts at $a>0$, the key at $a-1$ precedes the whole corresponding call. This vertex was sent to an earlier child when it left the interval.

A joint base reveals $j_i$ exactly by the last main vertex before the leaf. If the leaf stops in an ordinary call $X$ with main left end a, then $i-a+2<k$, since a longer path ending at the leaf would force it to pass. Hence $a>0$. Record $X,[a,a+u)$ with $u=u_h$. This interval lies in $X$ and $a-1<=j_i<a+5u$.

#pagebreak()

== When the leaf passes separately

Otherwise the leaf goes to a later child $X$ than its parent. If $X$ has no main index, the last main index in preceding children gives $j_i$ exactly. If its main interval is $[a,a+l)$, then 
$ i<a,quad a-1<=j_i<=a+l-1. $
 Indeed the spine passed in full and $v_(j_i)$ cannot be in a later child than the leaf. If $l>=u_h\/2^q$, record $X,[a,a+u)$ with $u=min(l,u_h)$. Again $a-1<=j_i<a+5u$, using $j_i-i<4u_h$ when $l>u_h$.

Every recorded interval has $u_h\/2^q<=u<=u_h$, $u>=u_0$, and $d(v_(a-1))<min_(U_X)d<=d(v_a)$. The recording decision depends only on the transcript and the fixed data. Each nonignored origin without an interval has at most $(u_h\/H)2^(1-q)$ possible destinations, by counting its residue positions in a list of length at most $u_h\/2^q+1$ and using $u_0\/H -> infinity$.

If fewer than $N\/16$ intervals were recorded, at least $N\/8$ origins have these short lists for this transcript. A group of size $g$ with $z$ short lists admits at most $g^g 2^((1-q)z)$ choices even allowing repetitions. Divide by $g!>=(g\/e)^g$, obtained by integrating $ln x$ to $g$, and multiply over independent groups. The probability of this transcript is at most $exp(N\/4)2^((1-q)N\/8)$. Summing over at most $3^(q N\/64+1)$ transcripts gives, except with probability $2^(-Omega(q N))$, 
$ C>q N/64 quad "or at least" space N/16 space "recorded intervals." $
 We can assume the second case since the first suffices.

#sec(8, [Packing the intervals])

Bin the recorded intervals by $floor((log u)\/D)$. In each bin consider them in order of nonincreasing length, keeping one if disjoint from those kept so far in its bin. Assign each rejected interval to a kept one it met. All destination indices assigned to a kept $[a,a+u)$, its own included, are in $[a-u-1,a+6u)$ by the destination bound and the order of lengths. At most $D+q$ scales $h$ can occur in a bin since $log u<=h<=log u+q$. At each scale the destinations are distinct in one residue modulo $H$. Thus at most $(D+q)(7u\/H+2)$ records are assigned to this interval. Since $u_0 >> H$, $H=Theta_(epsilon)(L)$, $D+q=O(L\/m)$, the kept intervals satisfy 
$ sum u=Omega(N H/(D+q))=Omega_(epsilon)(n m). quad (1) $

For a fixed call all recorded intervals begin at its same main left endpoint. At most one per bin is kept, and their lengths sum to at most three times its main length $l$. The top occupied bin contributes at most $l$ and the smaller bin ceilings sum to at most $2l$. Bases are disjoint, so their total contribution is $O(N)$.

#pagebreak()

== Paid calls and interior anchors

For an ordinary call with a kept interval the main part has length $l>=u_0$. For every anchor gap with both bracketing spine vertices in that part, the assigned tooth is intact. Induct down the hierarchy from the root using the passage of all $K$ vertices to the child union and their order between the two bracketing vertices. Its parent is outside the call since its key is below the cut. These teeth give distinct components counted in $f_X$, so $k f_X=Omega(l)$ since $k>=K\/2$ and $P<2K$. Thus fully paid calls contribute $O(E)$ to (1). If this already covers a constant fraction we are done. Otherwise the kept intervals at calls subject to endpoint requirements have total length $Omega_(epsilon)(n m)$.

At each such interval select all anchors with 
$ u/4<=Delta=t-a<=u/2,quad |Delta-L_i|>n^(1-epsilon)+4 quad (1<=i<=J). $
 There are $Omega(u\/K)$ of them since $u_0$ dominates $J(n^(1-epsilon)+P+4)$. Associate to each the index $j=min{i:L_i>Delta}$, which exists as $L_J>N$. Every pair $(t,j)$ arises a bounded number of times. Within a bin this follows by disjointness. Across bins use 
$ 2^((j-1)D)<=Delta<2^(j D)+2 P,quad 2 Delta<=u<=4 Delta. $
 The lower bound holds also when $j=1$, and $Delta >> P$. Thus possible logarithms of $u$ span at most $D+O(1)$. Retain one occurrence of each pair. There are $Omega_(epsilon)(n m\/K)$ pairs left.

#sec(9, [Local prices as rows])

Fix a retained pair at its call. The entire region at $t$ belongs to that call. In every ancestor the segment of the spine from a to $t+1$ is present. Starting at the root, the tree path from $v_a$ through $v_t$ to each region vertex contains more than $K$ vertices. By induction it is present at the ancestor, forcing passage. All region keys lie between those of $v_t,v_(t+1)$, so these vertices stay with them.

Project each spine vertex of index $i$ to $max(0,i)$, each leaf or satellite to its parent'$s$ projection, and everything else to zero. Each arc increases projection by at most one. A spine vertex with $kappa$ below the cut $α$ has index less than $a$, since perturbation preserves the order. A leaf or satellite costs more than its parent, and $a>=1$. Hence every vertex with $kappa$ below the cut projects to at most $a-1$. Thus finite-$mu_R$ vertices project to at most $a-1+R$. In particular $v_t$ is unreachable. Satellites at $t$ of index below $j$ have parent index greater than $a+R+4$ and are unreachable. Those of index at least $j$ have parent index less than $a-R-4$ and lie strictly before the cut. The exit goes strictly before the cut too. The reachable component of port $j$ is therefore confined to its region, even ignoring orientations. An entry walk to this region must enter directly via a satellite of index at least $j$ and cannot leave.

#pagebreak()

== A competitive entrance

The cheapest entry is to port $j$ with nominal shifted price 
$ t+delta_j<=t+1+Delta/16. $
 Any older entry costs at least $1\/16$ more. Forward paths from port $j$ to any bulk vertex cost less than $1\/32$, and a reverse step alone costs one before perturbation. The strict gaps persist. Among entry walks of at most $R$ arcs, the best forward routes from this port into the bulk attain the minimum as soon as they fit, as verified below. The same holds at each prefix. Indeed a strictly cheaper prefix of at most $R$ arcs must also enter at port $j$ and use only forward arcs by the two cost gaps. It has exactly the same number of arcs since every forward step advances a layer. Replacing the prefix would therefore preserve the horizon and contradict forward optimality. Removing the horizon altogether would allow a cheaper route along the main spine. Their arrivals are below $β$ since $v_(a+u-1)$ is present. The number of arcs including the crossing is at most 
$ 1+log lambda+2d(2 log w+2)+1+log W. $
 As $d log w<= log b$, $lambda<=K, W<2K, K<=2k$, this is at most $32 log(2k)$ and eventually at most $k$ uniformly for $K>=b$. Thus it is within $h$. Port $j$ and the bulk give the activity witnesses and all these vertices belong to the same reachable component.

Different retained pairs at a single call have distinct anchors, since they have the same a. Their components are disjoint. If at least $K\/8$ endpoints are paid at a given pair, charge that pair to those payments. If a constant fraction of retained pairs are paid this way then $E=Omega_(epsilon)(n m)$. Otherwise $Omega_(epsilon)(n m\/K)$ pairs remain with at least $K\/4$ available bulk endpoints each, using $k>=K\/2$ and the bound $K\/16$ outside the bulk. Each final tree has fewer than $4K\/(lambda m)$ vertices. So for each such pair at least $lambda m\/16$ different combinations of grid copy and final vector have an available endpoint. Take one per combination.

#crossing(ko: ko)
#note[Figure 3. Two entries cross the cut. A path using the cheaper one stays competitive all the way to the final trees of the region.]

#pagebreak()

== The marked part of each price

The full-arrival test forces the unique optimum on these endpoints, since the optimum already fits within $h$. Even the remaining length after the crossing contains the three marked edges of the optimum in that grid copy. The prefix to its satellite is along the spine and the satellite arc, and contains no marks. With all unmarked lengths fixed, every selected answer has exactly three unit coefficients in its marked variables. Each group is one anchor and grid copy. The initial vector specifies its port index among the chosen ports. The argument of Section 4 shows that any two marked coordinates determine the pair of external vectors, so no coordinate pair repeats anywhere in this list. There are at most $m^2$ rows in each group, regardless of $K$ and of the number of calls.

Apply Lemmas 1 and 2 on the simultaneously good input. The number of available real cells satisfies 
$ S=Omega_(epsilon)(frac(n m,K) frac(lambda m,log^2(2+m^2)))=Omega_(epsilon)(frac(n m^2,b log^2(2+m))). $
 The second estimate uses $lambda>K\/(2b)$. This and the earlier alternatives prove the claimed rate because $m>=b\/2^(O(sqrt(log b)))$. The exceptional probabilities from the transcript counts suffice. The distribution is independent of the coins and the argument holds for each fixed choice on which the algorithm is correct on its finite support. Average over coins and then choose an input with at least the resulting mean. Since the displayed rate grows faster than $n$, the initial linear allowance is absorbed. This proves Theorem 2.

== Why the price test includes short alternatives

Requiring only that each prefix beat a one-arc offer would permit a different strategy on these grids. Route every bulk request through the same middle state of its grid, for instance the zero vector. Store the cost to that state from each offered port and the cost from there to each bulk endpoint. Their sum supplies a route, and after the entered port no further port occurs on a forward route. There is no direct offer to disqualify an expensive detour there.

With two cells that detour could erase the identifying choice. The comparison with short competing walks in Section 5 excludes it. The condition concerns the full arrival even if the decoder only represents the remaining length.

#pagebreak()

#sec(10, [Polynomially bounded integer lengths])

Here is a finite variant. Fix $0<tau<1$, a constant $c>=0$, a positive integer $D$ and a fixed $eta>0$. For each request allow a menu of at most $n^c$ real polynomials $P(u,v,Y)$ of total degree at most $D$. A pair of real cells $u$,$v$ makes the answer $y$ available if some menu choice satisfies 
$ P(u,v,y)=0,quad P(u,v,Y) equiv.not 0 quad "as a polynomial in" space Y. $
 Repeated cells and arbitrary choices among roots are allowed. The menu is fixed before the marked weights. It may use the unmarked weights. Bounding the menu matters because integer answers alone permit a countable list of constant decoders.

#frame[#label([Theorem 3.]) For all large enough $n$ there is a distribution on positive integer lengths for the topology of Theorem 1, chosen independently of the menus. The lengths have $O_(tau,c,D,eta)(log n)$ bits and largest-to-smallest ratio below $1+eta$. For any subsequently fixed menus, with probability at least $1-1\/n$, every dictionary making all distances available has at least $n^(2-tau)$ arbitrary real cells. In the same event availability of any $Q$ designated requests requires $Omega_(tau)(Q\/n^(tau\/2))$ cells. With only the sum decoder there is also a deterministic construction in polynomial time for fixed parameters. In particular this last bound applies to the total number of real entries of any exact Steiner two-hop labeling on these integer graphs. ]

We prove two auxiliary statements. One limits the number of equations to check simultaneously. The other replaces the exceptional sets of Section 2 by zero sets of bounded-degree polynomials in this finite setting.

#pagebreak()

== Local linear consistency

Let 
$ r_0=1+ceil(4\/tau),quad h_0=4r_0+2. $
 Let $A$ have $Q<=n^2$ rows, each having exactly three nonzero entries, with no repeated coordinate pair. Suppose a matrix $J$ with $S$ columns has at most two nonzeros per row and for every subset $I$ of at most $h_0$ rows there is a matrix $B_I$ satisfying 
$ A_I=J_I B_I. quad (2) $
 Only $J$ must be common. Then $Q=O_(tau)(n^(tau\/2) S)$.

Indeed, a zero row of $J$ is impossible by (2). Form the graph of Lemma 2 without projection, adding the dummy vector zero when needed. Every system of at most $h_0$ edges can be solved for its endpoint vectors with that dummy fixed to zero. In the ball argument allow $J_r<=n^(tau\/2) I_r$, where these counts refer to incident and internal edges. Such a radius $r<=r_0$ exists since $I_1 >= 1$, $I_(r+1) >= J_r$, and there are at most $n^2$ edges.

On a rooted tree of the ball express every endpoint formally as $c_v X+w_v$ with $X$ the unknown root. The expressions depend only on their root paths. For an edge on which the $X$ coefficient cancels, the residual equality holds by (2) on this edge and the two paths. If some edge does not cancel, fix one such edge and let it determine $X$. Its equation gives the same support bound as in Lemma 2. For any other edge, take both edges and all four root paths. There are at most $4r+2$ equations. Any solution supplied by (2) must have that same root, so the other equation also holds with the formal vectors evaluated there. The pair charge from Lemma 2 now bounds the internal edges by $O_(tau)(1)$ per ball vertex. Paying $n^(tau\/2)$ times this count proves the claim.

#pagebreak()

== A uniform exceptional polynomial

#frame[#label([Lemma 3.]) Fix the numbers of variables and equations and an upper bound on degree. For a list $g$ of real polynomials in parameter variables $t$ and cell variables $z$ within those bounds, there is a nonzero polynomial $p$ in $t$ of degree bounded in terms of those bounds alone such that 
$ g(t,z)=0,quad p(t)!=0 quad ==> quad op("im") g_(t)(t,z) subset.eq op("im") g_(z)(t,z). quad (3) $
 Subscripts denote matrices of formal partial derivatives. No bound on the sizes or arithmetic nature of the coefficients is assumed. ]

_Proof._ Failure with $g_z$ of rank $r$ implies that all its minors of size $r$+1 vanish but some size $r$+1 minor $Δ$ of $[g_z quad g_t]$ does not. For each of the finitely many choices of $r$ and $Δ$ form a list $f$ consisting of $g$, those vanishing minors and $1-u Delta$ in an extra variable $u$. We show that a nonzero polynomial in $t$ alone of uniformly bounded degree is a polynomial combination of $f$. Multiplying the resulting polynomials proves (3).

First take the coefficients of $g$ in any countable field $k$ of characteristic zero, with $t$ now independent indeterminates. In the ring of polynomials in $z,u$ over the rational function field $k(t)$, the combinations of $f$ include 1. Suppose otherwise. The proper ideal they generate lies in a maximal proper ideal. To see this, enumerate this countable ring and successively adjoin an element to the ideal whenever it stays proper. The union stays proper since an expression for 1 is finite. Any element left out generates 1 together with this union, proving maximality. Reducing modulo it gives a field extending $k(t)$, since every nonzero class has an inverse and the nonzero constants are invertible. In that field $f$ has a common zero.

#pagebreak()

== Differentiation and specialization

At such a zero each partial derivative in $t$ on $k(t)$ extends to a derivation on the field generated by the solution. A derivation is additive and satisfies the product rule. Adjoin the finitely many coordinates in turn. At a transcendental adjunction give the new generator derivative zero and use polynomial and quotient rules. At an algebraic adjunction with generator $y$ and minimal polynomial $P$, set 
$ D y=-(D P)(y) \/ P'(y) $
 where DP acts on coefficients. The denominator is nonzero since in characteristic zero the formal derivative of a nonconstant irreducible polynomial is nonzero of smaller degree. This choice makes the derivative of the defining relation vanish. Every polynomial relation is a multiple of the minimal one by division, so differentiation is well defined after evaluation at $y$. The product rule gives the inverse rule and hence the extension to the field. Now differentiating $g(t,z)=0$ with respect to each parameter puts every column of $g_t$ in the image of $g_z$. This contradicts the minor conditions imposed by $f$. Thus 1 is a combination. Clear its finitely many denominators in $t$ to obtain the required nonzero polynomial, so far without a uniform degree bound.

For uniformity suppose there are real lists of the fixed size and degrees indexed by $j=1,2,dots.c$ for which no such nonzero polynomial of degree at most $j$ is a combination over the reals. Pad each coefficient tuple with zeros to use the same monomial list. Pass to a subsequence along which every rational-coefficient polynomial in this tuple is eventually zero or eventually nonzero. To do so enumerate the countably many polynomials, retain an infinite subsequence with constant zero status at each successive step, then take a diagonal subsequence with increasing original indices.

Use a formal coefficient tuple and quotient its rational polynomial ring by the ideal of polynomials eventually zero on this subsequence. The quotient is an integral domain. Indeed two polynomials outside the ideal are both eventually nonzero, hence so is their product. Its fraction field $k$ is countable of characteristic zero. The preceding argument over $k$ gives a finite identity 
$ p(t)=sum_i H_(i)(t,z,u) f_i,quad p!=0. $
 All coefficients in it are represented by rational functions of the formal tuple with denominators eventually nonzero. On specializing to the subsequence, every coefficient equality holds eventually after clearing these denominators, by the definition of the ideal. Some nonzero coefficient of $p$ remains nonzero eventually for the same reason. This yields a polynomial combination of fixed bounded degree in $t$ on the left for arbitrarily large $j$, a contradiction. This proves the lemma. $□$

#pagebreak()

#sec(11, [A finite distribution and explicit sums])

Use the graph of Section 4. Give each edge a common integer base price $B_0$. Add $Delta^2$ to every matching edge with coordinate change $Δ$. Take $B_0$ large enough that excess on any forward route is below $B_0\/4$ and each individual excess, with one extra unit of slack, is below $min(eta,1\/2)B_0$. For example take $8(H+1)(w^2+1)$ times a fixed integer at least $max(1,1\/eta)$, with $H$ the grid depth. Next multiply all prices by a positive integer $F$, and add to each marked edge an independent uniform integer from 1 through $U$, with $F>4 U$. The three marked increments of any forward path sum to less than $F$. Original strict optimum gaps between forward routes were at least one before scaling. A backward step is still too expensive, and triangle additions still preserve old distances. The ratio condition holds. Each designated answer is an affine function of the marked increments $t$ with exactly the same three unit coefficients.

For any list of up to $h_0$ distinct designated requests, fix one polynomial per request, the pattern of its two cell positions and a differentiation order from 0 through $D$−1 for each polynomial. Use the derivative of that order in $Y$ as the equation for that request, substituting the affine target for $Y$. There are at most $2h_0$ cell variables after renaming, and at most $3h_0$ marked increments. Apply Lemma 3 to this system $g$. A nonzero polynomial of degree $d$ on the grid of independent uniform increments vanishes with probability at most $d\/U$. Indeed view it as a polynomial of degree $l$ in the last variable. By induction its leading coefficient vanishes with probability at most $(d-l)\/U$. Otherwise there are at most $l$ roots by division. The constant case starts the induction.

There are at most $C_(tau,D) n^((2+c)h_0)$ systems, counting ordered requests, menu choices, differentiation orders and partitions of the cell slots. This count is independent of the size of the dictionary thanks to renaming. Set 
$ U=ceil(n^((2+c)h_0+3)),quad F=5 U. $
 The uniform degree bound and a union bound give failure probability below $1\/n$ for all large $n$. Each length has $O_(tau,c,D,eta)(log n)$ bits.

#pagebreak()

== A common derivative matrix

On a good input, for any dictionary and available designated answers choose witnesses. At each one differentiate its polynomial in $Y$ to one order below the multiplicity of the chosen root. Its value is zero and the new derivative in $Y$ is nonzero. Do this once per answer. Let $E$ be the matrix of the chosen equations' derivatives in the cell variables and $Λ$ the diagonal matrix of their nonzero derivatives in $Y$, all evaluated at this realization. In the parameter variables their derivative matrix is $Lambda A$, with $A$ the marked incidence matrix. On every subset of at most $h_0$ equations, (3) gives (2) with the same two-sparse matrix $J=-Lambda^(-1) E$. Variables absent locally can be restored with zero columns. The local consistency bound now proves the assertion for $Q$ answers. For all designated answers use $Q=n^2\/2^(O(sqrt(log n)))$ and absorb the constants and subpolynomial factor into $n^(tau\/2)$. This proves the probability statement in Theorem 3.

== Deterministic weights for sums

Here the equation matrix $J$ has two unit entries per row, or a two in one position. Write $h=h_0$. For any at most $h$ rows the condition $op("im") A_I subset.eq.not op("im") J_I$ gives an integer vector $q$ with 
$ q^top J_I=0,quad q^top A_I!=0,quad |q_i|<=2^h h!. $
 Indeed take $r$ independent columns of $J_I$ spanning its image, extend by one column of $A_I$ outside that image, and choose $r$+1 rows with nonzero determinant there. Expand along the last column. The signed cofactors, zero off these rows, have the required properties by the determinant formula. This also works with $r$ zero.

Number the marked edges 1 through $T$. Choose positive integer increments $t_i$ so no nonzero linear combination of at most $3h$ distinct ones with integer coefficients of magnitude at most $M=h 2^h h!$ vanishes. Greedily avoid every forbidden value when choosing $t_i$, taking the least allowed positive integer. Each choice of the at most $3h$ indices and nonzero coefficients including the current one forbids at most one integer. There are at most $(1+2M T)^(3h)$ choices by padding ordered lists. Thus each increment is at most $U=1+(1+2 M T)^(3h)$ and they can be constructed in polynomial time for fixed $h$. Take $F=(3M+5) U$.

If sums realize these requests but the local image condition fails, multiply the numerical equations by $q^top$. The unperturbed contribution is a multiple of $F$. The increment contribution is nonzero by construction and has absolute value at most $3 M U<F$ since every row contains three marks. Their sum cannot be zero. Thus (2) holds for every small subset, finishing the deterministic claim.

#pagebreak()

#sec(12, [Sources and scope])

== Context and dependencies

The graph uses the coordinate construction of [1]. For each request, three split edges with independent lengths turn a forward path into a row of a matrix. The problem of summing two labels at arbitrary hubs is also studied for product metrics in [2]. Our sparse examples do not resolve the product-metric problem.

The aligned leaves and the separated-order argument use ideas of [3]. We count distinct stored values across calls whose entrance changes with the left boundary. We make no assumption that every single-source algorithm must use this type of search.

The scalar argument in Section 2 is the smooth real-valued case of [4]. We included proofs of that critical-value statement and the local graph step. Sections 10 and 11 prove the uniform polynomial and finite-grid assertions. No outside theorem is needed for the lower bounds.

== References

#num(1) Adrian Kosowski, Przemysław Uznański and Laurent Viennot. #link("https://doi.org/10.1145/3293611.3331625")[_Hardness of Exact Distance Queries in Sparse Graphs Through Hub Labeling._] Peer-reviewed PODC 2019 paper. #link("https://arxiv.org/abs/1902.07055v3")[arXiv:1902.07055v3].

#num(2) Sichen Wang. #link("https://arxiv.org/abs/2611.01106v1")[_The Value of Steiner Hubs in Two-Hop Distance Labeling._] Preprint, arXiv:2611.01106v1.

#num(3) HyeongJun Yeo. #link("https://github.com/yeohj0710/ai-found-math/tree/main/studies/ordered-shortest-paths")[_A Square-Root Log Barrier for Ordered Shortest-Path Recursion._] Public research study, Sections 2 to 5.

#num(4) Arthur Sard. #link("https://doi.org/10.1090/S0002-9904-1942-07811-6")[_The measure of the critical values of differentiable maps._] Bulletin of the American Mathematical Society 48 (1942), 883–890. Journal article.

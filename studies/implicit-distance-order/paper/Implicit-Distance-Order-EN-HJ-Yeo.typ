#import "layout.typ": *
#import "diagram.typ": order-picture, brackets
#show: setup.with(title: "The Exact Cost of Implicit Distance-Ordered Recursion")
#first([The Exact Cost of Implicit \ Distance-Ordered Recursion],[
Given a rooted tree with increasing real keys, how much work is needed just to divide it into ordered calls? Each call must pass the vertices on long paths to ordered children, or give a sorted list. Each vertex can be described by the last call it reaches. With $k$ the path threshold and $D$ the height bound, write $L=log_2 n$ and $r=min(k,D)$. For distinct opaque real keys, in the comparison-addition model, fix $0<epsilon<1$ and let $2 <= k <= n^(1-epsilon)$. The optimum worst-case expected cost, counting $n$ plus the number of real comparisons, is
$ Theta_(epsilon)(n(1 + L/r + log_2 (1 + L/(log_2 (2r))))). $
The same bound holds for unit-cost time when a terminal pointer is written for each vertex. The lower bound needs only the path rule and an average of at most $D$ visits per vertex in each returned hierarchy. Without a height bound take $r=k$. When $k$ and $D$ are of order $L$ the cost is $Theta(n log_2 L)$. The tree and the keys are supplied.
])
== A vertex can leave the recursion early
A branch may become small as soon as it is separated from the point where it joins the rest of the tree. Reconstructing all the calls before that moment can be costly. We search directly for the separation, then store the last call in one pointer. The figure gives one example of the binary splits used in Section 3.

#align(center)[#order-picture()]
#note[*Figure 1.* A branch vertex $v$ has larger key than its attachment $w$. Both go right at 4. At 8 the attachment goes left and the branch vertex goes right, where it stops. A right turn by $w$ cannot separate the two.]

== Two sources of comparison cost
Long paths in disjoint key ranges force a permutation to be learned. A second cost persists even in hierarchies that peel off small pieces one by one. A leaf can hide its distance scale only if the calls reveal many nearby cuts. We add paths whose locations those cuts reveal. This second argument needs no charge for the number of calls visited.

#pagebreak()
#sec(1,[Problem and result])
A rooted out-tree $T$ on $n$ named vertices has distinct real keys $d(v)$ strictly increasing on every arc. The keys may be distances in a supplied shortest-path tree. Reals are opaque. Copying, comparison and addition are allowed. All discrete information about the reals, including choices of addresses, must come from ternary comparisons. Count all real comparisons, including preprocessing, in $C$. The upper bound uses unit-time operations on words of $O(log n)$ bits with a sufficiently large constant, and unit-time real operations. All logarithms are binary except $ln$.

== Ordered calls
A hierarchy is a finite ordered rooted tree of nonempty labels. The root contains all vertices. The children of a node $X$ have disjoint labels contained in its label $U_X$. Every key in an earlier child is smaller than every key in a later one. A base has no children and gives the sorted order of its label. At any other node, including a terminal ordinary node, a vertex _passes_ if it belongs to a child.

- *Path rule.* Every vertex on a directed path of $k$ vertices in $T[U_X]$ passes.
- *Size rule.* Every vertex in a component of $T[U_X]$ of size at least $k$ passes. Components ignore direction.

Any rule between these is included. Other vertices may stop. The height counts nodes, including the root. The volume $V=sum_X abs(U_X)$ sums the number of nodes visited by each vertex. We impose no cost per visit and no rule for finding vertices or producing intermediate prices.

For fixed topology, names and coins, the comparison transcript determines all labels, child orders and base orders by termination. No order advice is given. Our construction writes the tree of calls, one terminal pointer per vertex and each base order. A vertex occurs precisely on the path from the root through its terminal pointer.

#frame[
#label[Theorem.] Fix $0<epsilon<1$. Take integers $2 <= k <= n^(1-epsilon)$ and $D >= 1$. Put
$ L=log n, quad r=min(k,D), quad F=1 + L/r + log (1 + L/(log (2r))). $
There is a deterministic $O(n F)$-time, $O(n)$-word construction under the size rule with height at most $D$. Every always correct algorithm under just the path rule with $V <= n D$ has worst-case expected $n+C=Omega_(epsilon)(n F)$. Without any height or volume bound take $r=k$.
]

The lower bound allows independent random coins and a fixed tree of outdegree at most two. Arc lengths equal to child minus parent keys can also be supplied, with no subtraction operation assumed. Section 4 realizes it on simple strongly connected bounded-degree directed graphs where every vertex is on a directed triangle and every arc is the unique shortest path between its endpoints.

#pagebreak()
#sec(2,[A linear-size description])
== Marking the tree
Start at the leaves of $T$. Form one plus the sum of the children's returned counts. If the sum including the vertex is at least $k$, mark the vertex and return zero. Otherwise return the count. Disjoint sets of at least $k$ vertices pay for the marks. Every remaining component has size less than $k$, by the count at its top.

Also mark the root and every branching point in the union of the root paths to the original marks. There are at most as many such branching points as original marks, by counting leaves in this union. All this takes linear time.

Write $t=O(n/k)$ for the final number of marks. Join them to the root by their paths. This _backbone_ consists of the marks and the open chains between consecutive marks along those paths. A chain has an upper mark $a$ and a lower mark $b$, with $d(a)<d(b)$. There are at most $t-1$ such chains. Each vertex $v$ outside the backbone hangs from a backbone vertex $w(v)$, its deepest backbone ancestor.

An unmarked component obtained by deleting all marks has either just one adjacent mark, or two, the ends of its chain. Two downward attachments would have given a marked branching point. Tree traversals produce these data.

== Cells and stops
Sort the marks in $O(t log (2t))$ time. One can recursively sort halves and merge by comparing the current heads of the lists, taking linear time and temporary space per level and reusing space. Use $2t+1$ ordered cells, one per mark and one per open gap including both extremes. A comparison with a cell boundary costs one comparison with a mark, equality assigned to the appropriate side.

Each mark continues down to its singleton cell, a base. An unmarked vertex follows the cell subdivisions only as far as a specified stopping node. A terminal ordinary node gives no sorted order.

== Building the subdivision
Write the cell indices from zero in a power-of-two radix using the fewest digits sufficient. Pad every index to the same width with leading zeros. Equal digit prefixes are consecutive. At each level use only nonempty ranges of indices. All groups of a fixed number of low bits are full except possibly the last one. The node count is bounded by a geometric sum plus one per level, hence is linear.

Build the tree from the bottom up by consecutive grouping in time linear in its size. Unary nodes may remain. When replacing a list of children by binary splits below, the replacement takes space linear in the list. Once the stops are known, count terminals up the tree and omit empty nodes in one traversal. Keep auxiliary ancestor data for one mark or one chain at a time. The output takes linear space.

#pagebreak()
#sec(3,[Two constructions])
For the construction truncate $D$ to $min(D,k)$, still denoted by $D$. Only this truncated parameter need be encoded. If $D=1$, sort all keys at the root. Otherwise put $ell=ceil(log (2t+1))$. In this section $d$ without an argument counts digits. The implementation separates the two cases below by the integer test $r <= ceil(log n)^2$, which changes the estimates only by constant factors.

== The case $r <= L^2$
Use radix $2^q$ with $q=ceil(ell/(D-1))$. There are $d=ceil(ell/q)<=D-1$ digits. An unmarked vertex stops at the first node of its cell path containing no cell of an adjacent mark of its original unmarked component. This is an interval test, before omitting empty nodes.

If a current component contains a mark, the path to the first mark from any of its unmarked vertices must still be present. That first mark is adjacent to its original unmarked component. Thus a stopped unmarked vertex is in a component with no mark, of size less than $k$.

To find the stop, compare the key with the nested cell ranges of each of the at most two marks. Locate the deepest common subdivision node with each by binary search. Take the deeper of the resulting nodes and locate the child's range by binary search among its at most $2^q$ children. This child is the stopping node.

Read the mark paths into arrays using parent pointers. Process all components with the same sole adjacent mark together. Two-mark cases are indexed by the backbone chains. This takes $O(t d)$ time for the arrays and $O(1+log (1+d)+q)$ per vertex. Here
$ t d=O(n L/k), quad q=O(1+L/D), $
and $log (1+d)=O(1+log (1+L/(log (2r))))$ since $r <= L^2$. Indeed $d=O(1+L)$ and $log (2r)=O(1+log L)$. Sorting the marks takes $O(n L/k)$ time as well.

== The case $r>L^2$
Use
$ f=2^(floor((log r)/3)), quad d=ceil(ell/(log f)). $
Only sufficiently large $n$ is needed. Finite smaller sizes can use a root sort. At each digit replace each list of at least two children by a binary tree that takes the leftmost child first, then the next, continuing on the remaining suffix.

The height is at most $1+f d <= D$, since $d=O(1+L/(log r))$ and $f d=o(r)$ uniformly here. Indeed $L<sqrt(r)$ and $f <= r^(1/3)$. A path to a cell turns left at most once in each digit. Unary continuation counts as no turn.

#pagebreak()
== Internal vertices of a backbone chain
For the internal vertices $w$ of one chain, stop at the first node containing neither endpoint mark, as in the preceding construction. Traverse just the two mark paths. List from left to right the roots of all hanging child subtrees as well as the two mark cells. Their ranges partition the cells. This takes $O(1+f d)$ time, since the expanded tree is binary apart from unary steps.

Merge these ranges with the chain keys, already in increasing order. Each $w$ stops at the root of the hanging subtree containing its key. Across all chains the time is $O(n+t f d)=O(n)$ after sorting, since $t=O(n/k)$ and $f d=o(r)$.

== Vertices hanging from the backbone
For each vertex $v$ hanging off a backbone vertex $w$, stop at the first separation from $w$ or at the stop of $w$, whichever comes first. At separation the path through $w$ to any mark has been broken. If they stop together at an unmarked $w$, no mark is connected to $w$ in that label, since neither end mark of its chain is present. They cannot stop together at a marked singleton. This proves the size rule.

Here $d(v)>d(w)$, so separation is possible only when $w$ turns left. The right boundaries of the retained ranges then decrease along the path. Binary search on at most $d$ such boundaries gives the first separation and the right-child pointer to use. If none separates the pair before or at the stop of $w$, use the stop of $w$.

#frame[
#label[Storing the left turns.] For a mark, make the array of its left turns during a path traversal. For a chain, in its two-path traversal each hanging root inherits the prefix of the left-turn array of one of the two paths through the root's parent, excluding that parent's own decision. There is at most one last left turn at the parent. Save a prefix length and this possible last entry. This permits constant-time indexing without copying arrays per vertex.
]

Handle all attached branches of the chain before freeing the tables. The total additional time is $O(n(1+log (1+d)))$, as required. Both constructions use linear working space and the height bound is met before empty nodes are removed.

== Choice of the height budget
Without a height or volume restriction one may just take $D=k$. For example, if $k$ and $D$ are of order $L^(1/2+c)$ with fixed $0<c<1/2$, the cost including the lower bound below is $Theta(n L^(1/2-c))$. This example concerns the tree and keys as inputs.

#pagebreak()
#sec(4,[The lower-bound distribution])
Constants in the lower bound may depend on $epsilon$. Assume $n$ is large. Let $N=2^ell$ be the largest power of two at most $n/16$. Take
$ h_0=ceil((1-epsilon/2)ell), quad m=floor(epsilon ell/8), quad cal(S)={h_0, dots.c, h_0+m-1}. $
Thus $m=Theta_(epsilon)(L)$. The smallest scale length $2^(h_0)$ dominates $k$ by a fixed power of $N$, and $2^(h_0+m)=o(N)$. Even $2^(h_0-m)/k$ grows by a fixed power.

Use a main directed path $v_0, dots.c, v_N$ with keys equal to the indices. Before it put a path of $N$ vertices with successive keys $-N, dots.c, -1$ leading to $v_0$. This prefix supplies different parents to the extra paths below. Use these signed keys for description, shifting every key by $N$ for actual distances from the first vertex. Give each tree arc the positive difference of its keys as length.

== Leaves and permuted paths
For each $0 <= i<N/2$, give $v_i$ a leaf $y_i$. Choose $h_i$ uniformly in $cal(S)$, then choose $j_i-i$ uniformly among the integers in $[2^(h_i), 2^(h_i+1))$. The key of $y_i$ is $j_i+xi_i$, using distinct fixed $xi_i in (1/2,3/4)$.

From prefix parents take $M=floor(N/k)$ paths of $k$ new vertices each. Assign them to $M$ disjoint consecutive rank intervals in $(N+1,N+2)$ by a uniform permutation. Keys within each interval are fixed and increasing.

== Paths with a mobile part
Let $P,K$ be the least powers of two at least $m,k$, respectively. For each $sigma in cal(S)$ partition the first $N/2$ indices into aligned blocks $J=[u,u+R)$ of length $R=2^sigma$. In each block prescribe $Q=R/P$ positions
$ u+j P+eta_sigma, quad 0 <= j<Q, $
with distinct $eta_sigma in (0,1/4)$. We have $K divides Q$ for large $n$. There are $Q/K$ paths from different prefix parents for this block. Each has $K$ mobile vertices, followed by $k$ fixed vertices with keys in $(u+R+1,u+R+2)$. Use distinct increasing fixed keys with fractions in $(3/4,1)$, distinct across all such paths even between scales. Assign positions uniformly to the named paths in sets of size $K$, increasing along each path. There are $Q!\/(K!)^(Q/K)$ equally likely choices.

The choices for different leaves, the permutation and different blocks at all scales are independent. All keys are distinct. These paths with fixed suffixes will test how many cuts are learned even without a height bound.

#pagebreak()
== The size and topology
Over all scales there are $m N/(2P)<=N/2$ mobile vertices and at most as many fixed suffix vertices. The number of prefix parents required is at most $N/k+N/(2K)<=N$. The construction uses fewer than $n$ vertices. Pad with a path beyond $v_N$ with keys starting at $N+3$ and increasing by one at each step. The outdegree is at most two.

If desired add the reverse of each two-edge tree path as a single arc of length $10n$. Each vertex is on a two-edge tree path. The directed triangles give strong connectivity and bounded degree. Tree routes are much cheaper than a reverse arc. For the endpoints of a reverse arc any competing walk needs either two reverse arcs or one and positive forward cost. Thus the simple graph has the promised properties and the same unique shortest-path tree.

== Counting transcripts
Fix the coins. For an always correct algorithm we can discard a null set of coins, since the family is finite. A transcript with $C <= c$ is one of at most $3^(floor(c)+1)$ strings. A transcript event may include additional restrictions from computations on all the input values. Upper bounds on its probability may ignore any of them.

Two of the permuted $k$-vertex paths present in full must pass in full unless sorted at a base. Eventually the relative order of some vertex on each is known by separation or sorting. Finiteness forces this, since otherwise both paths would remain intact. The paths use disjoint key ranges. Thus the transcript determines their permutation. Its probability is at most $1\/M!$. The last half of the factors give $log (M!)=Omega_(epsilon)(n L/k)$, so $C=Omega_(epsilon)(n L/k)$ with probability tending to one.

#sec(5,[What uncertainty forces])
For a fixed possible transcript let $G_i$ contain all gap indices $j_i$ consistent with it. Let $a_i,b_i$ be the least and greatest possible $h_i$.

#frame[
#label[Interval witness.] If $G_i$ has at least two elements, there is a node $X_i$ whose main path indices form a consecutive interval $[c,c+s)$ with
$ i-k <= c <= min G_i+1, quad c+s-1 >= max G_i. quad (1) $
Moreover, if $c>0$, $v_(c-1)$ precedes all keys of this node.
]

Follow $v_i$ and $y_i$ together. All main vertices from $i$ through $max G_i$ stay with them, using an input realizing the maximum. Inductively the current main interval is consecutive and has more than $k$ vertices. All of it must pass in an ordinary split. Ordered children receive consecutive pieces and cannot lose an intermediate key that passes. A base with both vertices present would distinguish the gaps by the intervening main keys.

#pagebreak()
== Proof of the interval witness
If the leaf stops at an ordinary node while still with its parent, the path through the main interval ending at the leaf has $i-c+2<k$ vertices, so take that node. Otherwise use the child taking the leaf at the first separation from its parent. Its main indices include every index from $min G_i+1$ through $max G_i$. Each such vertex passes and lies on opposite sides of the leaf in the two extreme inputs, so cannot be outside its child. The chosen child follows the parent vertex's child. This proves (1).

A preceding index $c-1$, if present in the graph, was removed by an earlier ordered child at the split where that index last appeared with the current interval. This proves the assertion about preceding keys.

== A volume bound
For the rest of Section 5 assume $V<=n D$. For every scale $h$ and interval $I$ of main indices with at least $2^(h_0-m-2)$ positions, except on one event of probability tending to zero, we have
$ abs({i : h_i=h, j_i in I}) <= 4 abs(I)/m. quad (2) $
For fixed $h,I$ the sum $Z$ of independent indicators has expectation at most $abs(I)/m$, since any position has at most $2^h$ origins and each contributes probability $1/(m 2^h)$. Multiplying the expectations gives $bb(E) 2^Z <= exp(abs(I)/m)$. The probability of violating (2) is at most $exp(abs(I)/m)2^(-4 abs(I)/m)$, allowing a union bound over at most $m(N+1)^2$ intervals and scales.

Take $q=floor(m/(2^18 D))$. If $q<16$, the additive $n$ supplies order $n L/D$ up to a constant depending on $epsilon$. Otherwise call $i$ _wide_ if at its actual scale $h$, with $S=2^h$,
$ abs(G_i inter [i+S,i+2S))>S/2^q. $
At its node (1), $s>=S/2^(q+1)$. Its actual gap is in $[c-1,c+s)$ and at most $c+k+2S$. By (2) there are at most $20 min(s,S)/m$ such origins at a fixed node and scale, using an interval of at most $5 min(s,S)$ positions. It can be enlarged within the main path up to the minimum size in (2), if necessary, since $min(s,S)>=2^(h_0-m-1)$.

Summing over powers $S <= s$ contributes at most $2s$ to the sum of minima. There are at most $q+1$ larger powers up to $2^(q+1)s$. Thus the total number of wide origins is at most
$ 20(q+3)V/m <= N/8, $
using $n<32N$ and $q>=16$.

#pagebreak()
== Probability of narrow lists
For a fixed transcript at least $N/4$ leaf choices must therefore be narrow on (2). For a specified origin, drawing a permitted gap in a scale where its list is narrow has probability at most $2^(-q)$, including the random choice of scale. The permitted lists of this transcript are fixed.

Ignoring all other data and summing over choices of these origins gives the bound $2^(N/2-q N/4)$ per transcript on (2). Counting short transcripts and adding the failure probability of (2) proves $n+C=Omega_(epsilon)(n(1+L/D))$ with probability tending to one.

== A second effect of depth
If $b_i-a_i>=z>=2$, then in (1) we have $s>=2^(b_i-1)$ and $abs(i-c)<=2^(a_i+1)$, since $k<=2^(h_0)$. For a given node there are at most $16s 2^(-z)$ choices of such $i$. Bound the distance from $c$ by $4s 2^(-z)$ and absorb rounding using $s>=2^(z-1)$.

Take $z=ceil(log D)+16$. At most $16V 2^(-z)<=N/8$ origins can have so much scale uncertainty. Thus at least $N/4$ have at most $z$ possible scales. These origins are identified by the transcript. Its probability is at most $(z/m)^(N/4)$ when $z<m$. For $m>=2z$ count short transcripts again. For $m<2z$ the corresponding term is bounded. In total,
$ n+C=Omega_(epsilon)(n(1+log (1+ L/(log (2D))))) $
with probability tending to one.

#sec(6,[A bound with no volume hypothesis])
Set $x=m/(log (2k))$. We need $n+C=Omega_(epsilon)(n(1+log (1+x)))$, automatic when $x$ is below any fixed constant. The following estimates are for $x$ above a sufficiently large absolute constant. Put
$ W=ceil((m^2 log (2k))^(1/3)). $
Then $W$ grows at least as fast as $m^(2/3)$, $W<=m/16$, and $m/W$ is within a constant factor of $x^(1/3)$.

Call $i$ _broad_ if $b_i-a_i>=4W$. If fewer than $N/8$ origins are broad, at least $N/4$ identified origins have at most $4W$ possible scales. The probability of this transcript is at most $(4W/m)^(N/4)$. It remains to handle many broad origins, even in a transcript producing very long chains of calls.

#pagebreak()
== Cuts seen by a mobile vertex
For each broad $i$ use every $sigma$ with
$ a_i+W+2 <= sigma <= b_i-2. $
There are at least $W$ such scales. For the block $J=[u,u+R)$ of scale $sigma$ containing $i$, the cut $c_i=c$ of (1) satisfies
$ abs(c_i-i)<= R 2^(-W), quad c+s-1>=u+R+2. $
The second claim follows from $max G_i >= i+2^(b_i)$. Count all pairs $(i,sigma)$ when marking tiles below. Apply the following test only to cuts with $c_i in J$.

Every fixed suffix belonging to this block is present at $X_i$. Its $k$ vertices are bracketed by $v_(u+R+1)$ and $v_(u+R+2)$ all the way from the root to $X_i$. Inductively all suffix vertices must pass, and ordered subdivision keeps them with those main keys.

A mobile vertex on that path, while still with the suffix, also passes. The intervening vertices stay with it whenever it stays with the suffix, by the same induction. A mobile vertex missing from $X_i$ was therefore separated into an earlier child, so its key is less than $c_i$. If present, its key is greater than $c_i-1$ by (1), with the conclusion immediate also for $c_i=0$. The transcript fixes one of these two bounds for every mobile vertex of $J$.

== Counting small ranges
Partition each $J$ into $2^(floor(W/2))$ equal small tiles, grouped into $2^(floor(W/4))$ equal larger tiles. Both lengths are integer multiples of $P$ for large $n$, since $W<=m/16$ and $2^(h_0-m)/P$ grows by a power of $N$. Mark a small tile if it contains an origin giving a pair $(i,sigma)$ above. Its cut is displaced by at most one small tile length from the origin.

Discard the first and last three marked small tiles, or all if necessary, within each larger tile. Across all scales this loses at most
$ 3N m 2^(floor(W/4)-floor(W/2))=o(N W) $
pairs. Thus at least $N W/16$ pairs remain.

#brackets()
#note[*Figure 2.* Seven consecutive marked ranks, possibly separated by unmarked tiles. The retained tile has rank 4. Ranks 2 and 6 give cuts, and both have space to move inside the larger tile. Ranks refer to marks before discarding.]

#pagebreak()
== From pairs to restricted positions
Each retained small tile has two bracketing cuts in the same larger tile. Take one origin from the marked tile two ranks earlier and one from the marked tile two ranks later, counting ranks before discarding. The outer spare tiles ensure both cuts remain inside the larger tile. The earlier cut is strictly before the retained small tile and the later cut is at or beyond its right end.

The actual displacement bound $R 2^(-W)$ is less than half the small tile length, which grows without bound. Hence there is more than a unit of clearance on both sides. By the transcript test the vertex assigned to any mobile position in the retained tile must stay between the earlier cut minus one and the later cut on every input of the transcript. It has at most
$ Q 2^(-floor(W/4))+2 <= Q 2^(-W/5) $
possible positions. The original $Q$ positions are equally spaced and $Q$ dominates $2^W$.

There are at least $N W/(16P)$ such vertices. The total lengths of retained tiles bound the number of retained pairs from above, since at one scale an index is used only once, and one in every $P$ positions is mobile. Fix any one realizing input for this transcript to identify these vertices. The restrictions hold for every other realizing input. No choice of vertices needs to be guessed or multiplied into the count.

== Probability
In a block with $q'$ restricted mobile vertices, count all maps to positions, dropping order and injectivity, then divide by the number of equally likely assignments. This bounds the probability by
$ (Q^Q 2^(-q'W/5) (K!)^(Q/K))/(Q!) <= (e K)^Q 2^(-q'W/5). $
The factorial estimate follows by integrating $ln t$ from $1$ to $Q$ under the sum of the logs. Multiplication over independent blocks gives a log-probability at most
$ (N/2)log(e K)-N W^2/(80 P). $
This is $-Omega(N W^2/m)$ for large enough $x$, since $P<2m$, $K<2k$ and $W^2/m >= x^(1/3) log (2k)$. In particular its negative is $Omega(N log (1+x))$. The same last bound holds for the negative log-probability in the few-broad-origins case.

Counting transcripts proves the unrestricted bound with probability tending to one. Combine the bounds using the smaller of $k,D$. The estimates are uniform in the fixed coins. Average over coins, then choose an input with at least the resulting expected cost. Removing the height and volume conditions only removes the two estimates involving $D$. This proves the theorem.

#pagebreak()
#sec(7,[Consequence for shortest paths])
Use the same comparison-addition word model and always correct algorithms. Consider a class of sparse directed inputs containing the hard examples, with nonnegative arc lengths and every vertex reachable. Keys compare actual distances first. Break ties by the number of tree arcs from the root and then by vertex name. These fields take linear time to prepare and each key comparison takes constant time.

Let $T_0(n)$ be the optimal worst-case expected time for distances together with a shortest-path tree. Include an explicit linear-size answer for distances. Add the requirement of an ordered hierarchy for the returned tree, with maximum height $D$ or volume at most $n D$.

#frame[
#label[Consequence.] With either rule the corresponding optimal time is
$ Theta_(epsilon)(T_0(n)+n F). $
The lower bound uses the output problem itself and the hard examples, whose shortest-path tree is unique. The upper bound first solves that output problem and then runs Sections 2 and 3.
]

All the hard examples have distinct numerical distances. The distance-first requirement matters. On a known tree a preorder index increases down the tree but would permit a linear-time root base even at height one.

The theorem measures the discrete subdivision. It does not charge for a particular recursive search or for explicitly visiting every member of every return. When $k$ and $D$ are of order $log n$, a lower bound of order $n sqrt(log n)$ for the augmented task under the ordered subdivision rule alone would already give the same order of lower bound for the distances and tree.

== Antecedents and scope
The proofs above use no external theorem. The earlier ordered recursion study [1] motivates the marking and hidden-order arguments. It charges repeated occurrences by call. Here terminal pointers suffice, and paths with mobile vertices force the unrestricted lower bound. The ordered returns in [2] and the distinction between distances and order in [3] motivate the question. We do not assert equivalence with the internal requirements of those algorithms.

#num([1]) HyeongJun Yeo. #link("https://github.com/yeohj0710/ai-found-math/tree/main/studies/ordered-shortest-paths")[#emph[A Square-Root Log Barrier for Ordered Shortest-Path Recursion]]. Public research study, Sections 2 to 5.

#num([2]) Ran Duan, Xiao Mao, Xinkai Shu and Longhui Yin. #link("https://doi.org/10.4230/LIPIcs.ICALP.2026.81")[#emph[A Faster Directed Single-Source Shortest Path Algorithm]]. Peer-reviewed, ICALP 2026.

#num([3]) Bin Cai. #link("https://arxiv.org/abs/2609.04825v1")[#emph[Beyond Distance Ordering: Resource Complexity and Universal Optimality of Exact Labeled Directed Shortest Paths]]. Preprint, arXiv:2609.04825v1.

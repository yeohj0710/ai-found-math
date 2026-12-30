#import "layout.typ": main, front, tag, theorem, endmark, note, blue
#import "timing.typ": chart
#import "references.typ": refs
#let title = [Deterministic near-linear construction of directed low-diameter decompositions]
#show: body => main("en",title,[Deterministic directed low-diameter decompositions],body)
#front(false,title)

We deterministically construct an indexed list of arc-deletion sets in $O((m+n) log^(3) (2n))$ operations. An index is chosen uniformly, and identical sets may occur at several indices. Diameter is measured by distances in the input graph. The loss is $O(log n log log n)$, the known general upper bound. The time bound has no polynomial dependence on the diameter parameter. For unit lengths the algorithm can write all deletion lists separately. For arbitrary lengths it shares parts of the lists.

= 1. Statement and computational model

Let $G=(V,E)$ be a directed multigraph with $n ≥ 1$ vertices, $m$ arcs, nonnegative finite lengths $w$, and threshold $D>0$. A set has *weak diameter* at most $D$ if every ordered pair in it has distance at most $D$ in the input graph. An unreachable distance is infinite. If every length vanishes, use one empty deletion set and put $U=1$. Otherwise put
$ λ = min_(e: w(e)>0) w(e), quad U=min{n, ceil(D/λ)}. $
Form $G_0$ by dropping loops and retaining one shortest arc per ordered pair of distinct vertices. Put $d_v=1+op("deg")^+_(G_0)(v)+op("deg")^-_(G_0)(v)$, $s(T)=sum_(v ∈ T) d_v$ and $s_0=s(V)$. Define
$ L=ceil(log_(2) (2s_0)), quad J=ceil(log_(2) (L+1)), quad H=288 L J. $
In particular $s_0 ≤ 2n^2$, $L=O(log(2n))$ and $J=O(log(2+log(2n)))$.

#theorem[
  *Theorem.* In $O((m+n)L^3)$ deterministic operations one can construct an indexed list of $q ≤ 1+U/(1152J)$ deletion sets $F_1,…,F_q ⊆ E$, allowing repetitions. The probability in (1) is over the index, so repeated sets keep their multiplicity. Every strong component of each $G - F_i$ has weak diameter at most $D$. For a uniform index $i$, every input arc satisfies
  #tag(1)[$ op("Pr")[e ∈ F_i] ≤ 48 H w(e)/D. $]
  Each arc has $O(L)$ disjoint intervals of deletion indices. Within the time bound an index supports reporting any $F_i$ in $O(1+|F_i|)$ time. For unit lengths the unshared lists have total size $O(m L+q)$ and can all be written.
]

We use a word RAM with $O(log(2n))$-bit working integers on simple graphs and a constant number of words for polynomially bounded numbers. With arbitrary multiplicities the word must also address the input and output. For real data we count exact comparisons of lengths, and of integer multiples of lengths with integer multiples of $D$, with multipliers $O(n)$. These are ordinary word operations for polynomially bounded integer inputs. No probability arithmetic is required.

#pagebreak()
= 2. Bounded integer lengths and a band lemma

Assign each input arc the following integer length, capped at $U+1$.
$ ell(e) = cases(ceil(U w(e)/D) & "if" quad U<n, floor(2n w(e)/D) & "if" quad U=n). $
Then $ell(e) ≤ 2U w(e)/D$. In the ceiling case the argument is at least one whenever positive. Integer distance at most $U$ implies original distance at most $D$. Indeed, a simple witness path has at most $n-1$ arcs and uses no arc capped at $U+1$. Sum $w(e) ≤ D ell(e)/U$ in the ceiling case and $w(e) ≤ D(ell(e)+1)/(2n)$ in the floor case. Cycles have nonnegative length and can be erased. Monotonicity of the rounding gives the same integer distances in $G_0$ as in the multigraph.

If $U < 4H$, delete all arcs with $ell(e)>0$ in a single outcome. Surviving strong components have integer distance zero. Deletion implies $w(e)/D ≥ 1/(2U)$, so (1) holds. Otherwise set
$ h=floor(U/(4H)) ≥ 1, quad R=H h. $
We construct $L$ ordered trees called blocks. Each block supplies $h$ outcomes, indexed by integer times $0 ≤ t<h$. Concatenating gives $q=L h ≤ U/(1152J)$ equiprobable indices.

== Admissible pairs

On an active nonempty set $S$ write $s=s(S)$ and give each vertex a positive price $c_v$. Put $c(P)=sum_(v ∈ P)c_v$. For $∅ ≠ X ⊆ Y ⊆ S$ set $x=s(X)$, $a=s(Y)$, $Z=Y ∖ X$ and $j(a)=1+floor(log_(2) (s/a))$. A pair with $a ≤ (3s)/4$ is *admissible* when
#tag(2)[$ 48L c(Z) ≤ j(a)c(Y) + (x/s)c(S). $]

*Band lemma.* In any chain $∅ ≠ X_0 ⊆ … ⊆ X_H ⊆ S$ with $s(X_H) ≤ (3s)/4$, a consecutive pair is admissible for the fixed prices.

*Proof.* The values $j(s(X_i))$ are nonincreasing integers from $1$ to $L$. Group consecutive terms by $p ≤ j(s(X_i)) < 2p$, for powers of two $p ≤ L$. There are at most $J$ groups. Within a group $x/s ≥ 2^(-2p)$. Failure of (2) on a pair $X,Y$ implies
$ c(Y)-c(X) > α(c(X)+τ c(S)), quad α=p/(48L), quad τ=2^(-2p)/p. $
Hence $c(X_i)+τ c(S)$ increases by a factor above $1+α$ per failure. Its possible ratio is at most $1+1/τ$. Yet
$ ln(1+1/τ) ≤ (1+log_2 p+2p)ln 2 < 3p ≤ 288 L ln(1+α). $
Here $1+log_2 p ≤ p$ and $ln(1+α) ≥ α/2$. Under total failure each group contains at most $288 L$ terms. There are $288 L J+1$ terms. #endmark

#pagebreak()
= 3. Ordered trees and the two directions

A block is a binary tree rooted at $V$. At a split of $S$ take an admissible pair. The children are $A=Y$ and $B=S ∖ X$, with overlap $Z$. Both are nonempty proper subsets. Process the *extracted child* $A$ before $B$ for the price rule in Section 4. Spatial order is chosen separately.

Write $d(v)$ for distance in $G_0$ from a center in the out direction, or to it in the in direction, in an induced graph containing the active set. Put $P_b={v ∈ S : d(v) ≤ b}$. The two forms of a split, with integer $r ≥ 0$, are
#tag(3)[$ (X,Y)=(P_r,P_(r+h)) quad "or" quad (S ∖ P_(r+h), S ∖ P_r). $]
One child is the ball $P_(r+h)$ and the other is $S ∖ P_r$. Put the ball on the right for the out direction and on the left for the in direction. At time $t$ send a vertex to the ball child exactly under the corresponding condition
#tag(4)[$ d(v) ≤ r+t quad "(out)," quad d(v) ≤ r+h-t quad "(in)." $]
Otherwise send it to the other child. The chosen child always contains it. A vertex outside $Z$ has the same choice at every time.

== Construction on a set $T$

Take the current head of the list of $T$ as center and search in both directions in $G_0[T]$. Test consecutive balls at radii $0,h,…,R$, stopping each search at volume above $3s(T)/4$. At the first admissible pair in the interleaving of Section 6, use the first form of (3). Recurse on both children, processing $A$ first.

If neither search succeeds, both radius-$R$ balls have volume above $3s(T)/4$ by the band lemma. Keep both distances from $G_0[T]$. Start with $S=T$. For the out direction and then the in direction consider
$ S ∖ P_(2R), quad S ∖ P_(2R-h), quad …, quad S ∖ P_R . $
If the initial set is empty, keep $S$ unchanged. Otherwise take an admissible consecutive pair with the *current* prices and totals on $S$. This is the second form of (3). Recursively process $A$ with all its price updates. Continue on the ball child $B$ as the new $S$. After the two directions declare the resulting $S$ a leaf.

The last term of either chain has volume below $s(T)/4$. Before the second direction the current set still contains the original radius-$R$ out-ball and has volume above $3s(T)/4$. Thus both required chains satisfy the lemma. The final leaf contains the intersection of the original radius-$R$ balls, of volume above $s(T)/2$. Each of its vertices can reach and be reached from the center within $2R$ each way in $G_0[T]$. Every ordered pair has integer distance at most $4R ≤ U$. Witnesses may leave the leaf.

The continuation on a ball child is a prescribed construction of that subtree. All actual splits use (2) and strictly decrease the set sizes. This also proves termination.

#pagebreak()
= 4. Exponential accounting for overlaps

In the tree rooted at $S$, let $m_v$ count leaves containing $v$, including leaves reached by no time for that vertex. At entry prices $c$ define
$ C(S;c)=sum_(v ∈ S)c_(v)(2^(m_v)-1), quad f(s)=1+(log_2 s)/L. $
Here $1 ≤ f(s) ≤ 2$. At a leaf double every price in that leaf. At a split act in this order.

+ Triple the prices on $Z$.
+ Process the extracted child $A$.
+ Divide the current prices on $Z$ by three.
+ Process $B$ at the resulting prices.

The net effect on each $v ∈ S$ is multiplication by $2^(m_v)$. The temporary factor three reserves enough for overlap costs incurred when the other child is processed.

#theorem[
  *Price lemma.* Every constructed subtree satisfies
  #tag(5)[$ C(S;c) ≤ f(s)c(S). $]
]

*Proof.* At a leaf the cost is $c(S)$. At a split put $b=s(B)=s-x$. Let $k_v$ count occurrences in the leaves of $A$, zero for $v ∉ A$. Once the tree is fixed, cost is linear in its coefficients. Write $C_(A)(z)$ for the cost of this fixed extracted subtree with coefficients $z$. Its actual entry prices $c'_v$ equal $3c_v$ on $Z$ and $c_v$ elsewhere in $A$. The entry prices on $B$ are $c_v 2^(k_v)$.

The identity $2^(k+j)-1=(2^k-1)+2^(k)(2^j-1)$ and induction on $B$ yield
$ C(S;c) &≤ C_(A)(c)+f(b) sum_(v ∈ B)c_v 2^(k_v) \
         &= C_(A)(c)+f(b)c(B)+f(b)sum_(v ∈ Z)c_(v)(2^(k_v)-1) \
         &≤ C_(A)(c')+f(b)c(B) \
         &≤ f(a)c(A)+2f(a)c(Z)+f(b)c(B). $
The third line uses $f(b) ≤ 2$. The last uses induction at the actual entry prices of $A$. The choices the algorithm might make at other prices play no role.

Since $c(A)+c(B)=c(S)+c(Z)$, the two drops in $f$ must pay $(2f(a)+f(s))c(Z) ≤ 6 c(Z)$. Let $j=j(a)$. For $j=1$ use $a ≤ (3s)/4$ and for $j ≥ 2$ use $j-1 ≥ j/3$ to get $log_(2) (s/a) ≥ j/3$. Also $log_(2) (s/b) ≥ x/s$. By (2),
$ 6c(Z) &≤ (j c(A)+(x/s)c(S))/(8L) ≤ (2j c(A)+(x/s)c(B))/(8L) \
        &≤ (f(s)-f(a))c(A)+(f(s)-f(b))c(B). $
This proves the induction. #endmark
#pagebreak()
= 5. A common time and deletion probabilities

Initialize all prices to one. Construct $L$ blocks in succession and keep their price updates. By (5), the sum of prices rises by a factor at most three per block. Thus for the number $M_v$ of all leaves containing $v$ across all blocks,
#tag(6)[$ sum_(v ∈ V) 2^(M_v) ≤ n 3^L, quad M_v ≤ log_2 n + L log_2 3 < 3L. $]

== Ordered labels

Number the leaves of a block from left to right. At time $t$ follow (4) from the root, giving vertex $v$ leaf number $a_(v)(t)$. The indicator of going right is nondecreasing at each split. Hence $a_(v)(t)$ is nondecreasing. Every input arc $u v$ obeys
#tag(7)[$ a_(u)(t) ≤ a_(v)(t+ell(u v)) quad "if" quad t+ell(u v) < h. $]
At a common node the graph used for distances includes both endpoints and, for distinct endpoints, an arc of length at most $ell(u v)$. In the out direction $d(v) ≤ d(u)+ell(u v)$. In the in direction $d(u) ≤ d(v)+ell(u v)$. In (4) both inequalities imply that if $u$ moves right, $v$ moves right at the later time. This includes infinite distances. Thus the first differing children give the required order. If the paths never differ the labels coincide. A loop satisfies (7) by monotonicity.

Delete precisely the backward arcs, meaning $a_(u)(t)>a_(v)(t)$. Every surviving path has nondecreasing labels. A strong component lies in a single leaf, so its weak diameter is at most $D$.

== Counting changes

For $ell=ell(u v)$ there are at most $ell$ last positions with $t+ell ≥ h$. At any earlier position a backward arc requires a change of the head label in $(t,t+ell]$ by (7). Each change accounts for at most $ell$ starting times.

#align(center)[#chart]
#note[*Figure 1.* A head with three labels in a block of length 16. For $ell=2$, the six underlined positions can pay for a deletion. Two precede each change, and two lie at the end of the block. The tail determines which deletions actually occur.]

There are at most $m_v-1$ head changes per block. Thus at most $M_v ell$ indices delete the arc over all blocks, including the case $ell=0$. Since $h ≥ U/(8H)$, (6) gives
$ op("Pr")[u v " backward"] ≤ 3ell/h ≤ 24H ell/U ≤ 48H w(u v)/D. $
This proves (1).

#pagebreak()
= 6. Data structures and search work

== Arithmetic

Group arcs by tail. An array indexed by head, reset on the touched entries after each tail, suffices to retain shortest representatives in $O(m+n)$ time. Use capped binary searches for $U$ and $ell$, taking $O((m+1)L)$ time. Distances require polynomially bounded integers and an infinity marker. Clear the denominator in (2) by multiplying by $s$. Precompute integer binary logarithms up to $s_0$ by halving. Two such logarithms and one shifted comparison give the logarithm floor in $j(a)$.

At any point a price is $2^k 3^i$, with $k ≤ M_v$ and $i$ the number of pending triplings. Each pending tripling puts the vertex in an extracted child of volume at most three quarters of its parent's volume. There are at most $log_(4/3) s_0 ≤ 3L$ such steps on a path. All prices, sums and products for the tests have $O(L)$ bits. The analysis with exact integers therefore justifies the word implementation.

== The two searches on one processor

Use adjacency lists of $G_0$ in both directions, testing membership in the active set. Start a binary min-heap with the center at distance zero. Settle the least tentative distance and relax the incident arcs in the chosen direction, ignoring excluded neighbors. Such a distance is final. On any shorter path the first unsettled vertex would already have a tentative value at most the length of that path, by nonnegativity and relaxation at its predecessor. The center starts with its final distance.

Heap changes follow at most one path of a complete binary tree and take $O(L)$ time. Complete a radius only after settling all keys at most that radius, including newly reached zero-length ties. The settled list then equals the closed ball. Maintain volume and price sums, testing (2) at the given radii. Stop a direction when volume exceeds the limit.

Use initially blank arrays with touched lists for tentative distances, heap membership and settled flags. Allocate these arrays and the two heaps once for the whole algorithm, one set per direction. Reset only touched entries, also after a search is stopped. A search through a successful outer ball $A$ costs $O(H+s(A)L)$, since every scanned list and touched heap entry is paid for by a settled vertex. Alternate elementary operations of the two searches, including individual adjacency checks and heap work. When one overflows, continue the other alone. On success the other search costs at most a constant times the successful bound, including reset. Even an earlier overflow was reached while both were running.

If both overflow, spend $O(H+s(T)L)$ time outside recursive calls. One may compute both distance arrays again, preserving settled order. Scan them in reverse for the outside chains, unreachable vertices first. For the second chain restrict to the current set and use prices after the earlier extracted work. A scan of $T$ is affordable here. Save any needed distances across a call on local lists.

#pagebreak()
= 7. Recursion, accounting and output

== Sets and time intervals

Maintain a list per live set, membership information, volume and price sum. The extracted list $Y$ and its partition into $X,Z$ are available. Make a fresh list for $A=Y$. Temporarily give its vertices a new membership identifier and a pointer to their new list entry. Save the old identifiers and pointers on a separate copy of these records. Other vertices are then excluded during the extracted call. The price array remains global.

At the root give each vertex the whole time interval. At a split intersect its interval with (4) or the complementary condition in each child. Only $Z$ needs new endpoints. Save the intervals for $B$ in the retained records before descending into $A$. Empty intervals are allowed and still count for prices.

On return restore membership and pointers, undo the triplings, remove $X$ by its pointers and mark it inactive. The price sum for $B$ is the old sum for $S$ minus the old sum for $A$ plus the updated sum for $Z$. The list is ready for $B$ after $O(1+|A|)$ extra work. A stack holds pending calls. Store child order and leaf intervals, with a direct array from leaf numbers to leaves. A left to right traversal assigns leaf numbers and appends nonempty records to each vertex list in time order by monotonicity.

== Sum of charges

By (6) total leaf volume in all blocks is at most $3L s_0$. There are at most $3L n$ leaves and at most as many internal nodes. Each two-overflow call produces its own final leaf of more than half the call volume. Charge full searches to these distinct leaves.

For every vertex in every extracted child charge its volume to a descendant leaf containing it. A leaf has at most $3L$ steps into extracted children on its root path. Thus extracted volumes sum to $O(s_0 L^2)$. There is at most one ordinary call per tree node, and at most two directions in a prescribed continuation. The $O(H)$ overhead per call sums to $O(n L H)=O(n L^3)$ since $J ≤ L$. The remaining work is $O(L)$ per charged unit of volume.

== Reporting any deletion list

Each vertex has at most $3L$ constant label intervals across all blocks, keeping block boundaries. Merge the endpoint lists per arc in $O(L)$ time to find its disjoint deletion intervals. Build a balanced binary tree over indices $1,…,q$, halving ranges to within one. Attach each arc to the maximal tree ranges contained in each deletion interval. Only two boundary ranges per level can require descent, so this costs $O(1+log q)$ per interval.

Store at every node a pointer to its nearest strict ancestor with a nonempty list by a traversal. Starting at an index leaf, report its list and follow the pointers. Each required arc occurs exactly once. The cost is $O(1+|F_i|)$ after $O(q+m L^2)$ preprocessing. In the nontrivial unit case $D ≥ 1$, $U ≤ D+1$ and $ell(e) ≤ 4$. The count $M_v ell(e)$ gives total expanded size $O(m L+q)$. Together these bounds prove the theorem. #endmark

#pagebreak()
= 8. Consequences and comparison

== One event for an entire neighborhood

Assume $U ≥ 4H$. For a vertex $v$ and radius $ρ ≥ 0$, the probability that *some* $u$ at original distance at most $ρ$ to $v$ has a larger label is at most $48H ρ / D$. The same bound holds for some vertex reachable from $v$ within $ρ$ having a smaller label.

Indeed, each relevant path has a witness of integer length at most $b=floor(2U ρ/D)$. For inbound paths iterate (7) along each witness and use monotonicity. All candidate labels at $t$ are at most $a_(v)(t+b)$ when $t+b<h$. Section 5 now applies with $b$ in place of the arc length. For outbound paths start at $t-b$ at $v$ and count the initial $b$ positions and changes of $a_v$.

== When separate lists are expensive

Take a unit directed cycle of length $k ≥ 4$ and $k$ disjoint bidirected pairs, each arc of each pair having length $2D$, where $D=k/2$. All parts are mutually disjoint. Every valid deletion hits the cycle and deletes at least one arc per pair. With loss $β>0$, each atom has probability at most $β/D$ by a cycle arc it deletes. Thus at least $D/β$ atoms and $k D/β$ separate arc entries are necessary even on this sparse graph.

== Comparison with previous results

For simple directed graphs with unit lengths and integer $D≥1$, Bringmann, Fischer, Haeupler and Latypov \[1, Theorems 8 and 9\] give the same order of loss, a deterministic construction in $tilde(O)(m D^2)$ time with support $O(D log n)$, and a separate sampler in expected $O(m log^5 n log log n)$ time. We compare only in this setting. Related methods include size-dependent sampling \[2\], overlapping pieces \[3\], path projections \[4\] and size-sensitive padding \[5\]. Our within-tree and between-tree price updates control every vertex's total multiplicity, enabling the shared time in (7). We claim neither the independence properties studied in \[6\] nor strong diameter. In the literature we searched on 29 and 30 December 2026 we found no resolution of the general $O(log n)$ loss question. No outside theorem is required for the proof above.

== References
#refs


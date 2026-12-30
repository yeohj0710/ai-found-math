#import "layout.typ": main, front, tag, theorem, endmark, note, blue
#import "geometry.typ": chart
#import "references.typ": refs
#let title = [Induced directed path covers of polylogarithmic width]
#show: body => main("en",title,[Induced directed path covers of polylogarithmic width],body)
#front(false,[Induced directed path covers \ of polylogarithmic width])

A directed path cover copies vertices to preserve every directed walk of length at most $q D$, repetitions included, while limiting distances inside strong components. Haeupler, Jiang and Saranurak \[1\] ask whether the number of copies per vertex can be polylogarithmic. We give a deterministic construction with width $O(q log n log log n)$ for covered length $q D$ and strong diameter $D$. The width is polylogarithmic when $q$ is at most a fixed power of $log n$. For $1≤q≤k$, where $k$ is a parameter of the hard family, the lower bound is $Ω(q log n)$.

= 1. Results

Let $G=(V,E)$ be a directed multigraph on $n≥1$ vertices and $m$ arcs with finite nonnegative lengths $w$. Fix $D>0$ and an integer $q≥1$. A projection maps the vertices and arcs of another directed multigraph $P$ to those of $G$, preserving endpoints and lengths. Both graphs allow loops and parallel arcs. A walk *lifts* if a walk in $P$ projects to it arc for arc with its endpoints. Include walks with no arcs. A simple path repeats no vertex. Width is the maximum number of copies of an original vertex.

#theorem[
  *Theorem 1.* With the parameters $L,J$ of Section 2, there is a deterministic construction in $O(q(m+n)L^3 J^3)$ word operations with all three properties below.

  + Every finite directed walk of length at most $q D$ lifts.
  + Every strong component projects isomorphically onto the entire subgraph induced by its vertex image. Its diameter within the component is at most $D$.
  + Each vertex and each arc has at most $3L(2^22 q J+1)$ copies.
]

*Theorem 2.* For arbitrarily large integers $k$ and every integer $q≥1$ there are unit-length graphs on $n=2k(q D+1)$ vertices for $D=floor((log_16 k)/2)$ requiring width at least $q D/16$. It suffices to require lifts of simple paths up to length $q D$ and weak diameter at most $D$ for component images. Weak diameter uses directed distances in $G$ for all ordered pairs in the image. For $1≤q≤k$ this gives $Ω(q log n)$.

== Construction principle

We first build an ordered list of small-diameter sets. The order certifies that each step can use a copy no earlier than the current one. To bound width we charge repeated leaf occurrences at exponentially increasing prices. A separate rule for growing a central set preserves internal paths certifying the diameter of each final leaf.

#pagebreak()
= 2. Lengths and a lifting certificate

Drop loops and retain one shortest arc per ordered pair of distinct vertices having an arc to form $G_0$. Define
$ d_v=1+op("deg")^+_(G_0)(v)+op("deg")^-_(G_0)(v), quad s(T)=sum_(v∈T)d_v, quad s_0=s(V), $
$ L=ceil(log_2(2s_0)), quad J=ceil(log_2(L+1)), quad H=288 L J, $
$ h=n, quad R=H h, quad U=2^22 L J h. $
Thus $n≤s_0≤2n^2$, $L=O(log(2n))$ and $J=O(log(2+log(2n)))$. We use a word RAM addressing the input and output with enough bits per word for fixed polynomial bounds in $n$. Count exact length comparisons and comparisons of integer multiples of lengths and of $D$, with factors at most $U+1$, at unit cost. Polynomially bounded integer data require only word operations.

Give every arc the auxiliary length
$ ell(e)=min{U+1,floor(U w(e)/D)}. $
A walk of length at most $q D$ has integer length at most $q U$. In any subgraph integer distance at most $U-n$ implies original distance at most $D$. Erase cycles to leave at most $n-1$ arcs, none capped at $U+1$. Sum $w(e)≤D(ell(e)+1)/U$. Parallel representatives stay shortest. Auxiliary distances use $ell$ in the specified induced subgraph of $G_0$, with infinity for unreachable pairs.

== Ordered blocks

A block is a list of nonempty sets called leaves. Each induces a strongly connected subgraph of integer diameter at most $U-n$. Each vertex $v$ has a nondecreasing label $a_v (t)$ at integers $0≤t<h$, the index of a leaf containing it. For each $e=u v$ we require
#tag(1)[$ a_u (t)≤a_v (t+ell(e)) quad "if" quad 0≤t≤t+ell(e)<h. $]
We build a group of $L$ blocks with fewer than $3L$ leaf occurrences per vertex in total. We count even occurrences never used as a label. Concatenate $2^22 q J+1$ identical copies of the group. Number leaves globally in order and assign the blocks successive intervals of $h$ integer times starting at zero. This gives $q U+L h$ times. Inequality (1) now holds for all shifts in the global domain. A shift crossing a block boundary automatically increases the label.

#align(center,chart)
#note[*Figure 1.* A lift of the walk $a→b→c→a→c$ through four illustrative leaves. Each arc uses the earliest eligible copy of its head. The last arc stays in $B_4$. Only the walk arcs are drawn.]

#pagebreak()
= 3. Projection and construction of a block

Form a vertex copy for each leaf occurrence. For every original arc $e=u v$ and each copy of $u$ in leaf $i$, add a copy of $e$ to the copy of $v$ of least index at least $i$, if one exists. Every leaf has its complete induced subgraph including loops and parallel arcs. Since leaf indices never decrease along arcs and leaves are strongly connected, the leaves are exactly the strong components. Section 2 gives their original diameter bound.

Start a walk at its time-zero label. After a prefix of integer length $t$ ending at $u$, suppose the lifted walk has index at most $a_u (t)$. For the next arc $e=u v$, (1) makes the occurrence at $a_v (t+ell(e))$ eligible. Taking the earliest eligible head preserves the assertion. Each prefix has integer length at most $q U$. This proves lifting. Each tail copy supplies at most one copy of each outgoing arc, so both multiplicity bounds follow from the group bound.

== Splitting rule

A block is a binary tree of active sets rooted at $V$, with leaves in left-to-right order. Each split uses distances $d$ from a source set that meets the current active set (out) or to it (in), in an induced graph containing the current active set $S$. Put $P_b={v∈S:d(v)≤b}$. For an integer $r≥0$ the children are
$ P_(r+h) quad "and" quad S∖ P_r. $
The ball child is always nonempty. Omit the split if the other child is empty. Put the ball child on the right for out and on the left for in. At time $t$ send a vertex to the ball child precisely when
#tag(2)[$ d(v)≤r+t quad "for out", quad d(v)≤r+h-t quad "for in". $]
The chosen child always contains the vertex. The indicator of going right is nondecreasing, so the leaf labels are nondecreasing. Follow $u$ at $t$ and $v$ at $t+ell(e)<h$ for $e=u v$. At a common node, the representative arc gives $d(v)≤d(u)+ell(e)$ for out or $d(u)≤ell(e)+d(v)$ for in. This also holds for loops and infinite distances. If $u$ goes right then $v$ goes right. At the first split where the routes differ this proves (1). Equal routes give equal labels.

== Processing order

Process children in an order $A,B$ independent of their left-to-right order. Write $Z=A∩B$. Maintain positive integer prices $c_v$ and write $c(W)=sum_(v∈W)c_v$. At a leaf double each member's price. At a split temporarily multiply prices on $Z$ by an integer $M$ before processing $A$. Undo this multiplier while retaining all leaf doublings before processing $B$.

#pagebreak()
= 4. Price accounting and small balls

For a fixed subtree let $m_v$ count its leaves containing $v$. The price increase at entry prices $c$ is $C(c)=sum_v c_v (2^(m_v)-1)$. Put $f(s)=1+(log_2 s)/L$ on $1≤s≤s_0$, so $1≤f(s)≤2$. We prove for an ordinary call on $S$ that
#tag(3)[$ C(c)≤ f(s(S)) c(S). $]
Start all prices at one. Make $L$ successive ordinary calls on $V$, retaining their price updates. Each gives one block. For the total leaf counts $m_v^*$ in the group,
$ sum_(v∈V)2^(m_v^*)≤n 3^L<2^(3L) $
since $n≤2^(L-1)$. Thus $m_v^*<3L$, as required.

== One split

Suppose the cost at the actual entry prices of $B$ is at most the sum of those prices times respective nonnegative coefficients $g_v$. Let $k_v$ count occurrences in leaves of $A$, zero off $A$. Then $B$ enters with prices $c_v 2^(k_v)$. If $M≥1+g_v$ on $Z$, the cost of the whole split is at most
#tag(4)[$ C_A (c')+sum_(v∈B)c_v g_v, quad c'_v=cases(M c_v & quad v∈Z, c_v & quad v∈A∖Z). $]
Indeed the cost is $C_A (c)+C_B ((c_v 2^(k_v))_(v∈B))$. The extra terms from $B$ are bounded by $sum_(v∈Z)c_v g_v (2^(k_v)-1)$ and absorbed by $C_A (c')-C_A (c)$. Changed coefficients evaluate the same fixed tree. Inductive algorithm bounds are used only at actual entry prices.

== Admissible consecutive sets

Fix the ordinary input $S$ with $s=s(S)$. For $∅≠ X⊆Y⊆S$, put $x=s(X)$, $a=s(Y)≤3s/4$, $Z=Y∖X$ and $j=1+floor(log_2(s/a))$. Call this pair admissible if
#tag(5)[$ 48L c(Z)≤ j c(Y)+(x/s)c(S). $]
*Band lemma.* Every increasing chain of $H+1$ nonempty sets of volume at most $3s/4$, with equality allowed between successive terms, has an admissible consecutive pair.

*Proof.* Group the terms $W$ by $p≤1+floor(log_2(s/s(W)))<2p$ for powers of two $p≤L$. These give at most $J$ contiguous groups. For consecutive $X,Y$ within a group, $x/s≥2^(-2p)$. Failure of (5) implies
$ c(Y)-c(X)>α(c(X)+τ c(S)), quad α=p/(48L), quad τ=2^(-2p)/p. $

#pagebreak()
= 5. Small-ball splits and the central set

Along failures, price plus $τ c(S)$ grows by a factor greater than $1+α$ each time. Its possible ratio of largest to smallest is at most $1+1/τ$. Since $1+log_2 p≤p$ for the powers used and $0<α≤1$,
$ ln(1+1/τ)≤(1+log_2 p+2p)ln 2<3p, $
$ 288 L ln(1+α)≥288L α/2=3p. $
Under total failure each group would contain at most $288L$ terms, fewer in total than $H+1$. This proves the band lemma. #endmark

== The ordinary call

A singleton gives a leaf. Otherwise choose a fixed $z∈S$ and search both directions in $G_0[S]$ at radii $0,h,…,H h=R$, stopping a direction when volume exceeds $3s/4$. If an admissible consecutive pair $X=P_r,Y=P_(r+h)$ is found, split by Section 3. Process $A=Y$ first with $M=3$ on the overlap, then $B=S∖X$. Both receive ordinary calls and are proper subsets.

Assume (3) for smaller inputs. Inequality (4) with $g_v=f(s-x)≤2$ bounds the cost by
$ f(a)c(A)+2f(a)c(Z)+f(s-x)c(B). $
The overlap adds at most $6c(Z)$ when comparing with $f(s)c(S)$ since $c(A)+c(B)=c(S)+c(Z)$ and $2f(a)+f(s)≤6$. Now $log_2(s/a)≥j/3$, using $a≤3s/4$ at $j=1$ and $j-1≥j/3$ otherwise. Also $log_2(s/(s-x))≥x/s$. By (5),
$ 6c(Z) &≤ (j c(A)+(x/s)c(S))/(8L) ≤ (2j c(A)+(x/s)c(B))/(8L) \
        &≤ [f(s)-f(a)]c(A)+[f(s)-f(s-x)]c(B). $
This proves (3) in this case. If neither search succeeds, both radius-$R$ balls have volume greater than $3s/4$ by the band lemma.

== Central initialization

In this last case let $T$ denote the ordinary input. Keep $s=s(T)$ fixed. The active set starts at $S=T$. Compute in $G_0[T]$
$ K={v∈T:op("dist")(z,v)+op("dist")(v,z)≤2R}. $
The intersection of the two balls has volume above $s/2$, so $s(K)>s/2$. Each vertex on a shortest trip from $z$ to a member of $K$ and back has round trip length at most $2R$ by the segments of that trip. Thus $K$ has induced diameter at most $4R$ via $z$.

#pagebreak()
= 6. Central growth with overlapping exteriors

Keep $K⊆S$ with $s(K)>s/2$. A vertex in $S∖K$ is pending. When none are pending, declare $S$ one leaf. At step $i=1,…,L$ with pending vertices use
$ F=f(s)-1/L≥1, quad η_i=(i+3)^2/(16L), $
$ B_i=ceil(3+η_(i+1)), quad a_i=256h(1+ceil(1/η_i)). $
Use the same formula for $η_(L+1)$. Before either split compute in $G_0[S]$
$ x_v=op("dist")(K,v), quad y_v=op("dist")(v,K), quad m(v)=max(x_v,y_v), $
where set distances are minima over members. With the integer $r$ chosen in Section 7, make two successive splits.

+ Use $x$ in the out direction. Process $A_1={v∈S:x_v>r}$ by an ordinary call with multiplier $4B_i$ on $Z_1={v∈S:r<x_v≤r+h}$. Continue on $S_1={v∈S:x_v≤r+h}$.
+ Use $y$ in the in direction with the same $r$ and the original distances in $S$. Process $A_2={v∈S_1:y_v>r}$ by an ordinary call with multiplier $B_i$ on $Z_2={v∈S_1:r<y_v≤r+h}$. Continue on $S'={v∈S_1:y_v≤r+h}$.

Undo each temporary multiplier before continuing. Ignore empty exteriors. Both exteriors miss $K$, hence have volume below $s/2$. We allow $S_1=S$ or $S'=S_1$. Replace $S,K$ by $S',K'$, respectively, with
$ K'={v∈S:x_v+y_v≤r+h}. $

== Preservation of internal paths

We have $K⊆K'⊆S'$. For each $v∈K'$ concatenate shortest paths from $K$ to $v$ and from $v$ to $K$. Their endpoints in $K$ may differ. Every vertex $u$ of the concatenation has $x_u+y_u≤r+h$ by its prefix and suffix. Hence both paths lie in $K'$. Connecting their ends inside the old $K$ shows that the induced diameter increases by at most $2(r+h)$.

The use of the sum for $K'$ and two separate tests for $S'$ leaves an intermediate region. In that region the maximum distance satisfies
$ (r+h)/2 < m(v) ≤ r+h. $
This necessary condition lets us bound both how long growth lasts and how much price remains pending. The two overlap bands require a separate charge even for vertices no longer pending.

#pagebreak()
= 7. A radius for both progress and prices

For $κ=1,8,64,512$ consider all integers in $[κ a_i,(κ+1)a_i)$. In such a range a vertex that remains pending must have
$ κ a_i/2 < m(v) ≤ (κ+2)a_i. $
These four intervals are disjoint. Discard a range if the volume of vertices in $S∖K$ in its indicated interval exceeds half the pending volume. At most one range is discarded. Every remaining radius at least halves pending volume. Since the new pending set is a subset of the old one and volumes are integral with $s_0<2^L$, no vertex can remain pending after $L$ steps.

At the entry prices of this step, choose among the remaining radii one minimizing
#tag(6)[$ Q(r)=η_(i+1)c(S'∖K')+2B_i (4c(Z_1)+c(Z_2)). $]
Resolve ties deterministically. We claim that $Q(r)≤η_i c(S∖K)$. Average uniformly over the remaining radii for the proof. For a fixed pending vertex at most one range can leave it pending, giving probability at most $1/3$. Each specified overlap has probability at most $h/a_i$ because the respective distance can lie in $(r,r+h]$ for at most $h$ integers $r$. A vertex in $K$ lies in neither overlap.

Since $η_(i+1)≤2η_i$ and $B_i≤4+2η_i$, the mean contribution per unit of pending price is at most
$ η_(i+1)/3 +10B_i h/a_i
 ≤ (2η_i)/3+(10(4+2η_i))/(256(1+1/η_i)) ≤ η_i. $
The minimum satisfies the same bound. The construction itself uses no random choices.

== Total diameter and termination

Since $sum_(i≥1)(i+3)^(-2)≤1/3$ by telescoping $1/((i+2)(i+3))$,
$ sum_(i=1)^L a_i ≤256h(2L+16L/3)≤2048L h. $
We always have $r+h≤514a_i$. Thus the final leaf has induced diameter at most
#tag(7)[$ 4R+1028 times 2048 L h ≤ U-n. $]
Indeed $h=n$, $J≥1$ and $1152+1028 times 2048+1<2^22$. Each new ordinary call is on a proper subset of its ordinary parent. The central continuation has bounded duration. This proves termination and the leaf diameter property.

#pagebreak()
= 8. Cost of the central continuation

Assume (3) for every smaller ordinary call. We prove that the central continuation beginning at step $i$ has total cost at most
#tag(8)[$ F c(S)+η_i c(S∖K). $]
At a terminal leaf this follows from $F≥1$. Suppose (8) holds at the next step with its actual entry prices. For the second split use (4) with continuation coefficients
$ g_v=F+η_(i+1) bold(1)_(v∉K') quad (v∈S'). $
Here $bold(1)$ denotes an indicator. We have $1+g_v≤B_i$. The coefficient bound for $A_2$ is at most $F$ since its volume is below $s/2$. Thus for the entire second split a permissible coefficient for each $v∈S_1$ is
$ g_v^((1))=F+F B_i bold(1)_(v∈Z_2) +η_(i+1) bold(1)_(v∈S'∖K'). $
Indeed add $F$ on the exterior with price multiplied by $B_i$ on the overlap, and add $g_v$ on the continuation. The coefficients bound the total cost against the actual entry vector. No bound on each vertex's individual price increase is needed.

For the first split,
$ 1+g_v^((1))≤3+2B_i+η_(i+1)≤4B_i. $
Apply (4) again, bounding the exterior coefficient by $F$. The two splits together cost at most
$ F c(S)+η_(i+1)c(S'∖K')+F B_i (4c(Z_1)+c(Z_2)) ≤ F c(S)+Q(r). $
An omitted split has zero exterior and overlap terms. The bound on (6) proves (8) by backward induction. Initially $η_1=1/L$, giving (3) on $T$. Together with Section 5 this completes the induction on ordinary calls, with singleton base case $C(c)=c(S)$.

== Arithmetic for the construction

Only one group of $L$ blocks needs to be computed. The labels (2) need never be stored. Group arcs by tail and use a table of heads with a touched list to find representatives in $O(m+n)$ operations. Compute lengths by capped binary searches in $O((m+1)L)$ operations. Store both adjacency directions. Simple path distances are at most $(n-1)(U+1)$ with a separate infinity marker. Compute binary logarithm floors through $s_0$ by halving. The floor for a ratio uses a difference of floors and one shifted comparison. Clear denominators in (5) by $s$ and in (6) by $16L$.

#pagebreak()
= 9. Search and data structures

Each vertex has fewer than $3L$ leaf doublings per group. A pending temporary multiplier accompanies a descent into an extracted child of volume at most three quarters of the current volume. In Section 6 both exteriors miss the current $K$, which has more than half the volume even relative to $S_1$. All other descents are nonincreasing in volume. Thus at most $3L$ multipliers can be pending on a stack path. Each is $O(L+1)$. Prices, sums and cleared tests have $O(L J)$ bits, or $O(J)$ words. Comparisons, addition, multiplication and exact removal of a one-word factor take $O(J^2)$ word operations or fewer by elementary arithmetic.

== Searches

Use membership flags, a binary min-heap, tentative distances, settled flags and lists of touched entries to reset. Start all sources at zero. Pop a minimum and relax arcs to active neighbors in the search direction. Nonnegative lengths make each popped distance final. On a shorter path the first unsettled vertex would already have a key at most that path length from initialization or relaxation at its predecessor. Before testing a closed ball process all keys at most its radius including zero-length ties. Heap operations cost $O(L)$ along a heap path. Fixed volumes include scans of arcs to inactive vertices.

In the ordinary search maintain running volume and price in each direction. Alternate individual operations, including adjacency scans and heap work, on one processor. If one search overflows continue the other alone. At a success cancel the other search and reset touched entries. Its cost including reset is within a constant times the successful work, even for an earlier overflow. A success with outer ball $A$ costs $O((H+s(A)L)J^2)$ in total. If both overflow complete or recompute the distance arrays in $O((H+s L)J^2)$ time.

== Central steps and list maintenance

Each central step uses two full searches and scans. For (6), memberships change at comparisons of $r$ with $x_v,y_v,x_v-h,y_v-h,x_v+y_v-h$. Ignore infinite breakpoints. Sort integer breakpoints and range endpoints by merging sorted lists in rounds, then scan in increasing order. Evaluate every allowed left endpoint and change after updating the affected contributions. A test $x_v>r$ ceases at equality. This takes $O(s L J^2)$ per step even for many possible radii. Save the chosen exteriors and continuation records before descent and use the updated prices after each return.

At a small-ball split build the extracted list from settled vertices. Keep a live list with deletion by pointer, membership identifiers and vertex pointers. On the extracted vertices alone, temporarily replace these records and save and restore them with a separate list. Keep prices global and store pending calls on a stack.

#pagebreak()
= 10. Total work and a lower bound

Undo the temporary multipliers and remove $X$ from the retained list. Its price sum is the old sum on $S$ minus the old sum on $A$ plus the updated sum on $Z$. This costs $O((1+s(A))J^2)$ extra work without copying the full parent. Central steps may scan all input vertices.

The sum of leaf volumes in the group is below $3L s_0$. There are at most $3L n$ leaves and fewer binary splits. A call with two overflows produces a distinct final leaf of volume above half its input. These pay for the full searches and the at most $L$ central steps per such call, in total $O(s_0 L^3 J^2)$ apart from the $H$ overhead. Each ordinary call is a root, a child of a small-ball split or a nonempty exterior. Thus the $O(H J^2)$ overhead per call sums to $O(n L^2 J^3)$.

For small-ball successes charge each extracted vertex to a descendant leaf containing it. Each leaf has at most $3L$ ancestors where its path enters an extracted child. Hence the sum of extracted volumes is $O(s_0 L^2)$, giving $O(s_0 L^3 J^2)$ for searches and lists. Traverse ordered leaves and repetitions, appending occurrences to vertex lists. For each original arc merge the two lists with a forward pointer for the earliest eligible head. This costs $O(q(m+n)L J)$ including output. Since $s_0≤n+2m$, the bounds give Theorem 1. #endmark

== A graph on symbols

Take a sufficiently large multiple $k$ of eight. There exists a directed graph on $k$ symbols of outdegree at most 16 in which each set $A$ of size between $k/4$ and $k/2$ contains more than $k/8$ distinct heads of arcs from outside. Take 16 independent uniform permutations and draw arcs from each symbol to its image. If the property fails, some $B⊆A$ of size $k/8$ has all its preimages in $A$ under every permutation. For one permutation and fixed $A,B$ the probability is at most $2^(-k/8)$ by sampling without replacement. There are at most $3^k$ pairs, so the total probability is at most $3^k 2^(-2k)<1$. Removing loops and merging parallel arcs preserves the property.

Set $D=floor((log_16 k)/2)$ and $T=q D$. Replace each symbol by $N=2(T+1)$ twins. For each symbol arc add all unit arcs from its tail's twins to its head's twins. Then $n=k N$. A set of weak diameter at most $D$ meets at most
$ 1+16+…+16^D ≤ k/4 $
classes, by projecting walks from a fixed member, for sufficiently large $k$.

#pagebreak()
= 11. Copies forced by simple paths

Take any finite cover satisfying Theorem 2's weaker assumptions. Order the strong components so arcs do not decrease their indices. Contracting components leaves no cycle between distinct components, so repeatedly remove a node with no incoming arc from another node. For each simple path $p$ of at most $T$ arcs let $b(p)$ be the smallest terminal component index of a lift. For symbol $v$ and $t=0,…,T$ define
$ a_v (t)=max{b(p):p " simple, at most " t " arcs, ending at a twin of " v}. $
The maxima exist by finiteness and the one-vertex paths. Each label is nondecreasing in $t$. At a given $t$, symbols with the same label meet the image of the same component, so at most $k/4$ symbols have any one label.

For $t<T$, take the shortest prefix of the ordered label classes with at least $k/4$ symbols. It has at most $k/2$. More than $k/8$ symbols $v$ in it have a predecessor $u$ outside, hence $a_u (t)>a_v (t)$. For each such $v$ fix one such $u$ and a simple path $p$ attaining $a_u (t)$. At least $N-(t+1)≥N/2$ twins of $v$ are unused on $p$. Appending any one gives a simple path $p'$ of at most $t+1$ arcs. Each lift restricts to a lift of $p$, so
$ a_v (t)<a_u (t)≤b(p')≤a_v (t+1). $
That twin has a copy in $(a_v (t),a_v (t+1)]$. For each symbol these intervals are disjoint across rounds. Different symbols use different twins. Thus there are at least $T(k/8)(N/2)=T n/16$ distinct copies. Some vertex has at least $T/16$ copies. For $q≤k$ we have $log n=O(log k)$, completing Theorem 2. #endmark

== Prior work and verification

#note[Our comparison is with Definition 3.3 and Lemma 3.4 in \[1\], which give width $q n^(O(ε))$ with diameter $D exp(O(1/ε))$ in the indicated parameter range. We use ordered overlaps and multiplicative prices, related to \[1–5\]. The proof is self-contained. A separate checker tested 1,211 finite inputs, including conditional tests of the central procedure. It sought failing walks in three repetitions of one group. It does not check the full repetition count, permutation argument or time bound.]

#refs

#import "layout.typ": main, front, tag, theorem, endmark, note, blue
#import "geometry.typ": chart
#import "references.typ": refs
#let title = [Strong directed low-diameter decompositions in expected near-linear time]
#show: body => main("en",title,[Strong directed low-diameter decompositions],body)
#front(false,title)

We give a randomized algorithm for directed low-diameter decomposition with strong diameter and loss $O(log n log log n)$ that runs in expected near-linear time. We grow a central set by testing the *sum* of the two distances to it, which keeps the paths certifying its diameter, but separate the outside using their *maximum*. Two disjoint ranges of radii make the probability that a given vertex remains between these tests decay geometrically. For each fixed vertex and threshold we bound the probability of deleting at least one incident arc of length at most the threshold.

= 1. Statement and model

Let $G=(V,E)$ be a directed multigraph with $n≥1$ vertices, $m$ arcs, nonnegative finite lengths $w$, and target $D>0$. A deletion $F ⊆ E$ has *strong diameter at most* $D$ if each ordered pair in a strongly connected component of $G-F$ has distance at most $D$ in $G-F$. A path between such vertices stays in their component. An incident arc can enter or leave a vertex.

Form $G_0$ by dropping loops and retaining a shortest arc per ordered pair of distinct vertices. Fix the volumes and parameters
$ d_v=1+op("deg")^+_(G_0)(v)+op("deg")^-_(G_0)(v), quad s(T)=sum_(v∈ T)d_v, quad s_0=s(V), $
$ L=ceil(log_2(2s_0)), quad J=ceil(log_2(L+1)). $
Since $n≤ s_0≤2n^2$, we have $L=O(log(2n))$ and $J=O(log(2+log(2n)))$.

#theorem[
  *Theorem.* A randomized algorithm terminates almost surely in expected $O((m+n)L^3 J^2)$ operations and always returns a deletion $F$ of strong diameter at most $D$ upon termination. For every vertex $v$ and real $u≥0$,
  #tag(1)[$ op("Pr")[exists e ∈ F " incident to " v " with " w(e)≤u] ≤ 2^22 L J u/D. $]
  In particular the probability for each arc $e$ is at most $2^22 L J w(e)/D$.
]

We use a word RAM with independent fair bits. Simple-graph working integers have $O(log(2n))$ bits, allowing a constant number of words. Words also address the input and output. For real data we count exact comparisons of lengths, and of integer multiples of lengths with integer multiples of $D$, with multipliers $O(n)$. Polynomially bounded integer data require only word operations.

#pagebreak()
= 2. Integer distances and independent attempts

If all lengths vanish, return the empty deletion. Otherwise let $λ$ be the least positive length, put $U=min{n,ceil(D/λ)}$ and assign each arc the integer length below, capped at $U+1$.
$ ell(e)=cases(ceil(U w(e)/D) & "if" quad U<n, floor(2n w(e)/D) & "if" quad U=n). $
Then $ell(e)≤ 2 U w(e)/D$. In the ceiling case the argument is at least one whenever positive. In any subgraph, integer distance at most $U$ implies original distance at most $D$. Erase cycles from a witness path. The remaining path has at most $n-1$ arcs and uses no arc capped at $U+1$. Sum $w(e)≤D ell(e)/U$ in the ceiling case and $w(e)≤D(ell(e)+1)/(2n)$ in the floor case.

If $U<4096L J$, delete all arcs of positive integer length. Distances within surviving strong components are zero in integer lengths, and deletion implies $w(e)≥D/(2U)$, proving (1). Henceforth $U≥4096L J$. Set
$ Δ=floor(U/(16J)), quad R=J Δ. $
Use integer distances in the indicated induced subgraph of $G_0$, with infinity for unreachable pairs. Monotonicity of rounding preserves shortest parallel representatives. Every directional split applies to all original arcs in the specified direction. Keep loops in this branch.

== Structure of an attempt

Start with a call on $T=V$. For a nonempty input $T$ fix $s=s(T)$. A singleton is terminal. Otherwise use Section 6 to choose the central set of Section 3 or the small balls of Section 4. Complete all splits of the call before recursing. Each binary split deletes one direction of crossing arcs. Discard empty sides. Strong components cannot span a split. No earlier split has removed an internal arc of a current part. Each recursive part has volume at most $5s/6$.

On any abort, discard the entire attempt and start afresh with independent randomness. Actual sizes and remaining sets certify the output. We analyze a single attempt, without conditioning local decisions on future success.

#align(center,chart)
#note[*Figure 1.* Left, $S'$ is the unit square after scaling. The lower triangle $K'$ keeps complete witness paths. Right, the two possible ranges for an undecided vertex's maximum distance are disjoint. The axes use only finite distances.]

#pagebreak()
= 3. Growth of the central set

Use this construction for the vertex $z ∈ T$ chosen and verified in Section 6, with both its closed out-ball and its closed in-ball of radius $R$ in $G_0[T]$ of volume greater than $2s/3$. This is checked with exact distances for that one candidate. No search over all possible centers is needed. Start with active set $S=T$ and
$ K={v ∈ T : op("dist")(z,v)+op("dist")(v,z)≤2R}. $
The two balls intersect in volume greater than $s/3$, so $s(K)>s/3$. Every vertex on a shortest round trip through $z$ and a member of $K$ also has round trip length at most $2R$, by the two segments of that trip. Thus $K$ has diameter at most $4R$ in its own induced graph, using $z$ to connect pairs.

For $i=1,…,8L$, stop if $K=S$. Otherwise compute in $G_0[S]$
$ x_v=op("dist")(K,v), quad y_v=op("dist")(v,K), quad
a_i=floor(U/(256i^2))+floor(U/(1024L)). $
A set distance is the minimum over its members. Choose one of the two ranges $[a_i,2a_i)$ and $[8a_i,9a_i)$ with equal probabilities. Draw $r$ uniformly among its integers. Using the same labels and radius, form
$ A={v:x_v>r}, quad B={v:x_v≤r, y_v>r}, quad S'={v:x_v≤r, y_v≤r}. $
Delete arcs from $B∪ S'$ to $A$ and from $B$ to $S'$. Set aside nonempty $A$ and $B$ as separate recursive parts. Each misses $K$ and has volume below $2s/3$. Replace $S$ by $S'$ and $K$ by
$ K'={v ∈ S:x_v+y_v≤r}, quad K ⊆ K' ⊆ S', $
where the formula uses the old $S$.

== Paths and the stopping test

For each $v ∈ K'$ concatenate shortest paths from $K$ to $v$ and from $v$ to $K$. Their endpoints in $K$ may differ. Every vertex $w$ along the concatenation has $x_w+y_w≤r$ by its prefix and suffix. Both paths stay in $K'$. To travel between any two members, link their paths inside the old $K$. The induced diameter increases by at most $2r$. Since $sum_(i=1)^(8L) i^(-2)≤2$ by comparison with $1/(i(i-1))$ for $i≥2$, the final diameter is at most
#tag(2)[$ 4R+18sum_(i=1)^(8L)a_i ≤ U/4+18(2U/256+8U/1024)<U. $]

If $K=S$ at the end, keep its internal arcs and make the set terminal. Otherwise abort. To stay in $S'∖ K'$ a vertex needs $r/2< max(x_v,y_v)≤r$, possible in at most one range (Figure 1). Conditional on the past, it stays undecided with probability at most $1/2$. Once removed or in $K$, it cannot become undecided again. The abort probability is at most $n 2^(-8L)$.

#pagebreak()
= 4. Extraction of small balls

Keep $s=s(T)$ fixed throughout the call and start with $S=T$. Use the $J$ successive phases $p=1,2,4,…,2^(J-1)$. Define
$ α_1=2/3, quad α_q=2^(-q) " for " q≥2, quad b_p=α_(2p)=2^(-2p), quad r_p=(J-log_2 p)Δ. $
Thus $r_1=R$, $r_(2p)=r_p-Δ$, $r_(2^J)=0$ and $p≤ L$ at every phase. All balls are closed, include their center and use the current $G_0[S]$.

At the start of a phase, mark eligible centers separately in both directions on the same starting $S$. Section 6 gives the procedure. For each direction the intended guarantees are as follows.

- A center whose ball at radius $r_p$ has volume at most $α_p s$ is eligible.
- Every eligible center has such a ball of volume at most $(5/4)α_p s$.

Keep the flags throughout the phase and ignore removed centers. Use the initial choice flags for $p=1$. In this construction every vertex is initially eligible in at least one direction.

== Trials and radii

Process the out direction, then the in direction. In each direction, if $b_p s>1$, draw $N_p=512 J L 2^(2p)$ independent centers from the fixed set $T$ with probabilities $d_v/s$, one per trial. If $b_p s≤1$, visit each vertex of $T$ once in fixed order. Skip inactive or ineligible vertices. For each remaining candidate, check whether its ball at radius $r_(2p)$ has volume at least $b_p s$. If it does, draw a radius with fresh randomness. Otherwise skip it.

Put $h=8p$ and $w_p=floor(Δ/h)$. Choose $j ∈ {0,…,h-1}$ with probabilities $2^(-j-1)/(1-2^(-h))$. Draw $r$ uniformly among the $w_p$ consecutive integers starting at $r_(2p)+j w_p$. Then
$ r_(2p) ≤ r < r_p, quad w_p ≥ U/(512p J), $
since $Δ≥ U/(32J)$ and $Δ≥256L$. Form the ball $C$ of radius $r$. Abort if $s(C)>(5/4)α_p s$. For an out-ball delete arcs from $C$ to $S∖ C$. For an in-ball delete arcs from $S∖ C$ to $C$. Set $C$ aside as a recursive part and remove it from $S$.

Stop if $S$ is empty. After the last phase abort if $s(S)>s/4$. Otherwise set aside any nonempty remainder as one more recursive part. Each accepted ball has volume at most $5s/6$ and satisfies
#tag(3)[$ log_2(s/s(C)) ≥ p/4. $]
Indeed $log_2(6/5)>1/4$, and for $p≥2$ the decrease is at least $p-log_2(5/4)$.

#pagebreak()
= 5. Progress during extraction

For one direction call an active center *exceptional* if it is eligible and its current ball of radius $r_(2p)$ has volume at least $b_p s$. As active vertices disappear, distances can only increase. Thus a center can lose this property but cannot acquire it during that direction.

If $b_p s≤1$ no exceptional center survives the visit to every vertex, since each center has volume at least one. In the sampling case put $δ=1/(16J)$. Conditional on earlier work, the probability that the direction finishes without aborting and its final exceptional volume exceeds $δ s$ is at most $e^(-15L)$.

== Number of successful trials

While the exceptional volume exceeds $δ s$, each trial has conditional probability at least $δ$ of choosing an exceptional center and reaching the radius draw. Count such a trial as a success. Once the volume is at most $δ s$ or an abort occurs, count all further trials as successes for this calculation. For the resulting total $Z$, each next success indicator $I$ satisfies $bb(E)[2^(-I) mid "past"]≤1-δ/2$. Iterating gives
$ bb(E) 2^(-Z) ≤ (1-δ/2)^(N_p) ≤ e^(-16L/b_p). $
On the event in question no artificial success occurred, and $Z≤1/b_p$ since each extraction removed at least $b_p s$. Writing $cal(E)$ for this event, $op("Pr")(cal(E)) ≤ 2^(1/b_p)bb(E)2^(-Z) ≤ e^(-15L)$.

== Propagation to the next phase

Assume all marking guarantees and exceptional volume bounds hold at the times specified. The upper size test cannot fail. A fixed-radius ball can only shrink as vertices disappear, and the extraction radius is below $r_p$.

Suppose a vertex eligible in a given direction survives the phase. Unless it was exceptional at the end of that direction, its ball at radius $r_(2p)$ then had volume below $b_p s=α_(2p)s$. Any subsequent removals in the other direction preserve this upper bound. Hence the vertex is eligible in the same direction at the next phase.

Initially each vertex has an eligible direction. In the last phase $b_p s=2^(-2^J)s<1$ because $2^J≥L+1$ and $s≤2^(L-1)$. Every surviving eligible vertex would then be exceptional. Thus each final survivor belonged to an exceptional set at the end of some direction. Their union has volume at most $2J δ s=s/8$, which passes the final test.

#pagebreak()
= 6. Marking and probability of success

If $α_p s<1$ mark no center eligible. Otherwise put $M_p=floor(α_p s)$. In one experiment select each unit of active volume independently with probability $1/(16M_p)$. A vertex is selected when some unit of its volume is selected. From all selected vertices, search in the reversed graph to radius $r_p$ to find all centers whose out-ball contains a selection. Use the original graph for in-balls.

The hit probability for a ball of volume at most $α_p s$ is at most $1/16$ by summing over at most $M_p$ units. For volume greater than $(5/4)α_p s$ it is at least
$ 1-e^(-5/64) ≥ 5/64-(5/64)^2/2 > 9/128 + 1/256. $
In a batch of $2^18$ independent experiments vote eligible if the hit fraction is at most $9/128$. For either required decision an error needs deviation at least $1/256$ from the mean. The fraction has variance at most $1/(4 times 2^18)$ by independence. Bounding the error by the mean squared deviation divided by $(1/256)^2$ gives at most $1/16$.

Use the majority of $32L$ independent batches, resolving ties arbitrarily. An error needs a subset of at least half the batches to err. Summing over possible subsets bounds the conditional probability per required decision by
$ 2^(32L)(1/16)^(16L)=2^(-32L). $

== Choice of construction and restarts

Mark both directions for $p=1$. If a vertex is ineligible in both, take any such vertex and verify the two strict volume conditions of Section 3. Abort if either fails. Otherwise apply Section 3. If no such vertex exists, apply Section 4 with these initial flags and fresh marking at all later phases.

At any stage represent an input by an internal node only when its completed local construction has split it into at least two nonempty parts. Include a terminal central set among the children when present. A whole input declared terminal, even a nonsingleton, is a leaf. Keep pending inputs and the current unfinished input as leaves too. There are at most $n$ disjoint nonempty leaves and at most $n-1$ internal nodes. Each initiated call occupies a distinct node.

A failed verification requires a marking error. Summing the conditional bounds on marking errors, exceptional sets and central failures gives an abort probability within a call of at most
$ 2J n 2^(-32L)+2J e^(-15L)+n 2^(-8L). $
Over at most $2n$ calls this totals less than $1/2$, since $J≤ L≤ 2^L$ and $n≤2^(L-1)$. Every completed attempt has the required diameter by the split directions, (2) and integer conversion, even with incorrect flags.

#pagebreak()
= 7. Local probabilities for all short incident arcs

Fix $v$ and an integer $b≥0$. Consider any incident deletion of integer length at most $b$ in one attempt. For $b=0$ this is impossible by the directed triangle inequality. For $b≥U/(2048L J)$ the desired attempt bound $2^18 L J b/U$ is trivial. Assume $0<b<U/(2048L J)$. There are at most $5L$ calls containing $v$ on any execution. Each recursive step loses a factor at least $6/5$ in volume, and volumes are at least one.

Let $t$ be the distance label of $v$ in a ball test. Any such deletion requires finite $t$ and
#tag(4)[$ t-b ≤ r < t+b. $]
For an out-ball, an arc from inside to outside has head distance at most tail distance plus $b$. If $v$ is inside, $t≤r<t+b$. If outside, $t-b≤r<t$. Reverse the directions for an in-ball. The same inequalities hold for set distances and original parallel arcs, since their representative has no greater length. This one test covers all the relevant incident arcs.

== Central sets

Apply (4) to $x_v,y_v$. The second split still uses the distances computed with both endpoints in $S$. Since $a_i≥U/(2048L)>b$, a vertex in $K$ cannot incur such a deletion. Indeed both labels are zero there. At an undecided vertex the intervals have at most $4b$ integers in total. Each value has probability at most $1/a_i$. The chance of being undecided at step $i$ is at most $2^(1-i)$ given entry into the construction. Also $a_i≥U/(512i^2)$ since the second floor contributes at least one. Thus the probability within one central construction is at most
#tag(5)[$ sum_(i≥1) 2^(1-i) (2048 i^2 b)/U = 24576 b/U, $]
using two derivatives of the geometric series within its radius of convergence.

== Small balls

Fix the past just before a reached radius draw while $v$ is active. Let $t$ be the distance to $v$ in the search direction and $q=2^(-8p)$. If $t$ is finite and a possible value $r$ satisfies (4), then for the random radius $ρ$,
$ op("Pr")[ρ=r] ≤ 2/w_p (op("Pr")[ρ≥t]+q/(1-q)). $
Indeed $t≤r+b≤r+w_p$. If $r$ lies in bucket $j$, all buckets with index at least $j+2$ start at or above $t$. Their unnormalized weight plus the omitted tail $q$ is at least $2^(-j-2)$, even for the last bucket. The mass per integer before normalization in bucket $j$ is $2^(-j-1)/w_p$, proving the inequality.

#pagebreak()
= 8. Total probability and implementation

Summing over at most $2b$ integers in (4) and using $w_p≥U/(512p J)$ bounds the conditional probability of a relevant crossing by
#tag(6)[$ 2048 p J b/U (op("Pr")[v ∈ "drawn ball"]+q/(1-q)). $]
For infinite $t$ a crossing is impossible. Count membership even if a ball causes an abort. The conditional probability uses the history before the radius is drawn. To sum (6), take expectations without restricting to balls that pass the upper size test.

The sum of $p$ over actual drawn balls containing the active $v$ is pathwise at most $5L$. For every valid such ball (3) pays $p$ from four times the logarithmic volume decrease. These decreases telescope along the calls containing $v$, even if a last valid ball is never processed. One last invalid ball costs at most $L$ more. For the second term, each phase and direction makes at most $2^(2p)$ draws. All drawn balls have volume at least $b_p s$ and are disjoint, including any last invalid ball. Thus per call the sum of the coefficients $p q/(1-q)$ is at most
$ 2 sum_(p≥1) 2^(2p) p (2^(-8p))/(1-2^(-8p)) ≤ 4 sum_(p≥1) p 64^(-p)<1, $
even summing over every positive integer. With (5) and the $5L$ call bound the probability per attempt is at most
$ 5L(24576 b/U)+2048 J (b/U)(5L+5L) ≤ 2^18 L J b/U. $
The first successful attempt has the law of one attempt given success, by independence. This costs a factor at most two. Set $b=floor(2U u/D)$ to cover every arc of (1), which proves the bound.

== Primitive operations

Group arcs by tail and choose representatives with a table of heads and a touched list in $O(m+n)$ time. Find $U$ and lengths by capped binary searches in $O((m+1)L)$ operations. Store both adjacency directions. Volumes, thresholds including $2^(2p)$, and simple path lengths have $O(L)$ bits. Give infinity a separate marker. Uniform integers in polynomial ranges cost $O(L)$ expected operations by rejecting out-of-range strings of the least sufficient bit length. Count failures before the first success in $h$ fair tosses for the bucket index. Redraw if all fail, again at expected cost $O(L)$.

Initialize search sources at zero in a binary min-heap. Pop the minimum tentative distance and relax arcs to active neighbors in the search direction. Nonnegative lengths make each popped distance final. On any shorter path the first unsettled vertex would already have a key at most that shorter length by initialization or relaxation at its predecessor. Process all keys through a ball's radius, including new ties reached by zero arcs.

#pagebreak()
= 9. Work bound and context

For membership, tentative distances, heap positions and settled flags, allocate arrays once and reset touched entries only. Use a list of active vertices with deletion by pointer. Keep the fixed list of $T$. Heap updates cost $O(L)$ along a heap path. A search costs $O(s L)$, counting even arcs outside $T$ in the fixed volumes. A single-source search through a ball $C$ costs $O((1+s(C))L)$. In a lower test stop upon reaching popped volume $b_p s$, *before* scanning the last vertex's list, or on exhausting the radius $r_(2p)$. Including reset this costs $O((1+b_p s)L)$ regardless of the last degree. Search afresh at each drawn radius. Extracted volumes sum to at most $s$, including a possible invalid last ball.

List vertices of $T$ once per volume unit for sampling by random index. Each marking experiment takes at most $s$ selection tests and a search, hence $O(s L^2)$ expected work for all batches per phase and direction. For $b_p s>1$, the $512 J L/b_p$ candidate trials and lower tests cost $O(s J L^2)$ in expectation. Otherwise a scan and lower tests cost $O(s L)$. Across phases and directions the expected cost is $O(s L^2 J^2)$. Central growth uses at most $8L$ pairs of searches and scans, costing $O(s L^2)$ beyond the initial marking.

Order each split with the side receiving the deleted arcs first. This gives $A,S',B$ in Section 3, an out-ball after its remainder and an in-ball before it in Section 4. In Section 4 record each extracted ball once. In-balls are appended on the left in extraction order and out-balls on the right in reverse extraction order, with a pointer to the current remainder, so the remainder is never rescanned. Store the order tree by scans of parts, skip empty splits, number terminal parts in order and report backward arcs in one original-input scan on success. Calls at each of at most $5L$ depths are disjoint and have total volume at most $s_0≤n+2m$, even on abort. Conditional work bounds and success probability at least $1/2$ give total expected time $O((m+n)L^3 J^2)$. #endmark

== Prior work and scope of verification

#note[Directed ball methods appear in \[1, 2\]. Theorem 5 of \[2\] gives an efficient strong sampler with overhead $O(log^3 n)$ under Definition 4 there, which permits a per-arc bound of $O((w(e)/D) log^3 n+1/"poly"(n))$. We adapt the light-ball phases of \[3, Section 6\]. That paper discusses strong existence in Section 1.1 and gives an efficient weak construction. The faster sampler in \[4\] uses weak diameter. The proof above is self-contained. A separate checker tested 1,087 finite traces with exact eligibility decisions, including 96 boundary cases. It checks path and size invariants on those traces. It does not estimate the sampling law or running time. The single-logarithm loss remains open here.]

#refs

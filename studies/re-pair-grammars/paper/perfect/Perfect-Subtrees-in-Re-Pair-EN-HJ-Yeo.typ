#import "layout.typ": *
#import "references.typ": items
#let title = "Perfect subtrees in Re-Pair grammars"
#show: style.with("en", title, [Perfect subtrees in Re-Pair])
#cover([Perfect subtrees in Re-Pair grammars],[GRAMMAR COMPRESSION])

Call a letter *perfect*. A new symbol is perfect if both its children are perfect and spell strings of the same length. Every leaf of its binary tree is at the same depth. We bound the number of rules of this form, even in runs containing other rules. This limits lower bounds obtained by varying the alignment of blocks built by repeated halving.

= 1. Model and results

The input has length $N>=1$. Use greedy digram replacement, as distinguished from longer replacements in \[1, 2\]. Score all adjacent ordered pairs by raw counts including overlaps or by maximum disjoint counts. At each step either convention may be used. Choose any maximizer. Stop at score at most one, with zero for one token. Otherwise scan from the left, taking each available match immediately, skipping both tokens and replacing all matches by the same fresh symbol with one binary definition. Reversal covers a fixed right scan.

Write $g$ for the minimum total right-hand-side length of an acyclic grammar with one rule per variable and a designated start, including its rule and writing terminals directly. All logarithms are binary. Set
$ H=1+ceil(log N), quad z=log(2N), quad B=2^48 H^8 2^(4 sqrt(z)). $

#highlight[
*Theorem 1.* In any test word, among any $P$ consecutive starting positions, at most $B$ distinct perfect symbols from the run can occur by spelling with length $P$, a power of two. Only fully contained occurrences count.

*Theorem 2.* Twice the number of perfect binary rules plus the number of adjacent positions in the final word occupied by two perfect tokens is at most $32g H^2 B^2$.
]

Thus an entirely perfect output has approximation ratio at most $1+32 H^2 B^2 = 2^(O(sqrt(log(2N))))$. A polynomial loss would require contributions outside the two counted classes. The theorems allow arbitrary alphabets. The test word in Theorem 1 can be unrelated to the input.

#pagebreak()
= 2. Two shifted partitions

Distinct perfect symbols spell distinct words. Induct on length, since the halves are determined and no pair type is taken twice. A full scan leaves no available occurrence of that pair, and no adjacency between old types can be added.

Write $c(X)$ for the number of copies made at the birth of $X$, using the initial count for letters. All copies are born at the same step. Let $u$ at a step be the sum of the largest raw and the largest disjoint count just before the step. Both maxima are nonincreasing. Old types lose occurrences and a new pair has even its raw count bounded by the number of new tokens, by counting in one designated coordinate. This number is at most the old disjoint maximum.

A run of length $k$ contributes $k-1$ raw self-pairs and $floor(k/2)$ matches. Hence $u<=4c(X)$ at the birth of $X$. At a step between different types, $c(X)$ equals the disjoint maximum and dominates every later replacement count.

== Order on a common segment

Consider a sequence of cells which are consecutive nodes of equal length in each of two perfect trees. The cell labels agree by spelling. The two trees group the cells in opposite parities, so every interior edge has a two-cell parent in one of the trees. Use actual occurrences at the roots' births. The different nodes need not all be tokens at the same time.

Record at each edge the time its parent was made. Collapse consecutive equal times into one entry. Such repetition requires a self-pair within a constant run. The list has no strict interior local minimum.

- At an unequal edge with later neighbors, use the tree requiring both neighbors. Both cells are present and reserved for the later steps. The scan would take this edge.
- For a self-pair group with later neighbors, in either tree the whole run is present at the self step, its end cells reserved if necessary. A different neighboring cell cannot expose the same token. While being built it exposes shorter pieces, when complete it is a different label, and if already combined with something else its touching token is longer. Tree nodes cannot be crossed before their creation. Thus both runs pair from the same first cell, contradicting opposite parities.

The list strictly increases then strictly decreases, possibly with an empty part. Each unequal ordered pair of cells occurs at most twice in the segment, since its time is fixed and it cannot repeat within a collapsed group.

#pagebreak()
= 3. A drop in frequency

Assume now that the sequence has no three consecutive identical cells. The edge times have no equal neighbors. Their $u$ values first weakly decrease and then weakly increase.

Consider four consecutive cells $A,B,C,D$. Write $A B$ for the parent of the first two, and similarly for $B C,C D$. The notation $u(A B)$ refers to that step. Let $w$ count the births of the perfect parent of $A B$ and $C D$ if it exists, and set $w=1$ otherwise. We claim
$ u(B C)+w<=max(u(A B),u(C D)). #h(16pt) (1) $

Take $w$ disjoint witnesses in which $A B$ and $C D$ occur as indicated nodes. Use the copies at the parent step if available. Otherwise a single occurrence in the appropriate tree suffices. The middle step cannot be earliest by Section 2. Suppose $A B$ is earliest, allowing a tie with $C D$.

If $C$ was already born before $A B$, the $w$ witnesses all have $B,C$ together just before $A B$ and lose those occurrences. For different $B,C$ they are disjoint and additional to all later matches of that pair. For $B=C$ these are exact runs of length two because $A,D$ differ from that label. Indeed $A$ is present and $D$ is present or still being built within its cell. The lost matches use no endpoints of a later occurrence of that pair.

Thus the raw and disjoint counts of $B C$ just before $A B$ both exceed their corresponding values just before $B C$ by at least $w$. The count used to select $B C$ is a global maximum at that step. The other maximum has not increased, proving (1).

If $C$ is born after $A B$, then $B C$ is unequal and
$ c(C)>=c(B C)+c(C D)>=c(B C)+w $
by the two distinct uses of $C$. The disjoint maximum before $A B$ is at least $c(C)$ and that before $B C$ equals $c(B C)$. The raw maximum has not increased. This gives (1) as well. Exchange left and right in these counts if $C D$ is earliest.

== Sum on a grid

For each triple of edges charge $w$ to the increase toward a larger neighbor in (1). A successive difference can be charged only by its smaller endpoint. Total variation is at most the sum of the two endpoint values by their shape. Thus on any interval of at least four cells, the sum of birth counts of any selected four-cell parents, one per selected start, is at most four times the sum of the two endpoint edge birth counts. This counts positions, even for repeated spellings.

#pagebreak()
= 4. A change inside a common segment

We prove Theorem 1. Assume $P<=N$, since every label occurs in the input. Choose one start for each of the $T$ distinct spellings. We may assume $P>=16$ and $T>256H$, or the bound holds directly. Positions start at zero and intervals are half-open.

Keep at least $T/16$ starts in one of sixteen consecutive ranges of $P/16$ positions. Let $L$ be the largest power of two dividing all differences of those starts. It is at most their positive diameter. In units of $L$ letters all cells on the union are perfect and agree on overlaps. Translate the first start to zero. The new length is $M=P/L$, a multiple of 16, and the last start is $D<=M/16$. Both parities occur. The common segment $[D,M)$ contains $[M/4,3M/4)$.

If these central cells are nonconstant, there is a transition between different cells with at least $D$ cells on either side inside the common segment. Keep that collection. Otherwise call the common central label $X$. At most one chosen spelling can be constant. Each other interval reaches a cell differing from $X$ to the left or right of the central segment. Use as markers the nearest such cells on either side when present. Keep a side seen by at least $(T/16-1)/2$ starts. These all see the same marker.

For a left marker at $i$, group the starts $s$ by $floor(log(i-s+1))$, and for a right marker by $floor(log(s+M-i))$. These positive distances are at most $M$. Keep a largest group, of size at least $(T/16-1)/(2H)$. Its distances lie in $[a,2a)$ for a power of two $a$, so its diameter $D'$ is less than $a$.

Take the largest power of two $L'$ dividing the differences in this group. There are at least two starts and $L'<=D'$. Regroup in cells of $L'$ old units aligned with those starts. The marker cell is nonconstant or different from pure $X$, and the adjacent cell toward the center is pure $X$. The stretch of $X$ up to the far end of the central segment has at least $M/2$ cells and $L'<=M/16$. The boundary between the two new cells has at least $a$ old units on the marker side inside the common interval, counting the marker itself, and at least $M/2-L'$ on the other side. Both margins are at least $D'$.

After rescaling and translating we have in either case $k>=T/(64H)$ starts $S$ of both parities. Their length is $M_0$, a power of two, and their diameter is $0<D_0<=M_0/16$. The common segment $I$ contains a change at $x$ with $D_0$ cells on both sides. Every factor in these base cells containing a change occurs at most twice in $I$, since a specified unequal edge fixes its position by Section 2.

#pagebreak()
= 5. Shorter scales

Let $J=[x,x+D_0)$ in $I$. Take a longest constant run $X^R$ in $J$ and write $y$ for its start. Its preceding cell in $I$ differs from $X$, even if $y=x$.

For each power of two $p<=D_0$ group $S$ by residue modulo $p$, with $k_p$ nonempty classes. Let $b_p$ count those that split in two modulo $2p$. Then $k_(2p)=k_p+b_p$, including the last doubling. At a split the two parities of grouping $p$-cells are available inside $I$ on that grid.

For $p<=R/8$, let $X_p$ and $X_(2p)$ be the perfect labels for $p$ and $2p$ copies of $X$. Aligned copies exist in the constant stretch. For each splitting residue take the first grid point $v>=y$, so $0<=v-y<p$. The preceding $p$-cell $C$ contains the different cell at $y-1$. It is in $I$ by the margin to the left of $x$. Its trailing run of $X$ has length exactly $v-y$, so these $C$ are distinct.

The next three $p$-cells are all $X_p$. The tree using $C X_p$ pairs the next two with each other. Therefore the step $C X_p$ must precede $X_p X_p$. Otherwise the self scan starts its run at $v$, since $C$ cannot expose $X_p$, and takes the first copy with its successor. This contradicts that tree.

Thus $c(C X_p)>=c(X_(2p))$ by the unequal step property. Separate copies of $X_p$ are consumed for each such $C$. The self step itself consumes two copies per match, so
$ c(X_p)>=max(1,b_p) c(X_(2p)). #h(16pt) (2) $
Telescoping gives $sum log max(1,b_p)<=log N$ on these scales.

Let $p_0$ be the smallest power of two strictly above $R$. Then
$ k_(p_0)<=16 H 2^(2 sqrt(z)). $
Indeed among levels $p<=R/8$ at most $sqrt(z)$ have $b_p>2^sqrt(z)$ by (2). Each at most doubles the class count. The others increase it by at most $2^sqrt(z)$ each. Starting with one class there are at most $H-1$ levels with $p<p_0$. At most four with $p>R/8$ can also double the count. This gives the displayed bound.

#pagebreak()
= 6. Larger scales

In a nonempty class modulo $p_0$ choose a start $s$ with the greatest number $b$ of splits on its path through successive residue choices up to modulus $M_0$. The class has at most $2^b$ starts by binary branching. List the splitting moduli as $p_1<dots<p_b$, so $p_j<=D_0/2^(b-j)$.

For $p>=p_0$ with $2p<=M_0$ let $S_(p)(U)$ sum the birth counts of length-$2p$ nodes on the grid $s$ modulo $2p$ wholly in $U subset.eq J$, by position. Then $S_(p)(U)>=S_(2p)(U)$ when defined, by the left children. Since $p>R$ each such label contains a change and occurs at most twice in $I$. Hence $S_(p)(J)<=2N$ by the total number of matches.

At a genuine split $p$ there are two tilings in $J$. No three consecutive $p$-cells can be equal, since a $p$-cell contains a change. For $[l,r)$ in $J$ of length at least $4p$, both ends congruent to $s$ modulo $2p$, Section 3 gives
$ S_(2p)([l,r))<=4(f_l+f_(r-2p)), $
where $f$ denotes the birth count of the length-$2p$ label at the indicated start.

For $b>0$ take $t=max(0,floor(b-log(256b)))$. We show
$ z>=b(b-1)/2-b log(256b). $
If $t=0$ the right side is nonpositive. Otherwise set $q=floor(D_0/(8b))$ and trim $j q$ cells off both ends of $J$ to form $J_j$ for $0<=j<=t$. Lengths stay at least $3D_0/4$. For $1<=j<=t$ use $p=p_j$, so $D_0/p>=2^(b-j)>=256b$.

Pick $l$ from the first $q$ positions at the left end of $J_(j-1)$ and $r$ from the last $q$ ending inclusively at its right end, both congruent to $s$ modulo $2p$. Each side has at least $floor(q/(2p))=floor(D_0/(16b p))>=D_0/(32b p)$ choices. Pair this floor number without repetitions. Every interval contains $J_j$ and has length at least $4p$. All starts $l,r-2p$ are distinct. Summing gives
$ S_(p)(J_(j-1)) >= D_0/(128b p) S_(2p)(J_j). $
Between these scales use the left-child bound. The last $J_t$ contains an aligned node of length $4p_t$ since it has length at least $8p_t$. The first sum is at most $2N$. Taking logs gives $z>=sum_(j=1)^t (b-j+1-log(256b))$. The full sum through $b$ is $b(b+1)/2-b log(256b)$ with less than one in omitted positive terms. This proves the claim.

#pagebreak()
= 7. From widths to grammar size

As $b<=H$, the quadratic gives $b<=sqrt(2z)+1+2log(256H)$, also true at $b=0$. Multiplying the bound $2^b$ per class by the number of classes and the cost of retaining a subset yields
$ T<=64 H (16 H 2^(2sqrt(z))) 2^(sqrt(2z)+1+2log(256H))<=B. $
This proves Theorem 1.

Binarize a minimum grammar after removing unused rules, empty values and aliases. It takes at most $g$ binary joins. Assign each perfect nonterminal to the lowest node containing an occurrence at its birth, so its interval crosses that split. Fix the rule and a length $P$. There are at most $P$ consecutive possible starts in the rule's expansion. Theorem 1 gives at most $g H B$ perfect nonterminals in total. Shorter ranges may always be enlarged, padding the test word outside its ends if needed.

Assign each type of final adjacent perfect pair by the same method to the lowest node containing one occurrence of their union. Fix the split, the lengths $p>=q$ and the orientation. The large token starts in a range of at most $p+q<=2p$ positions. Divide into at most four groups with differences at most $p/2$, using singletons for $p=1$. Each has at most $B$ large labels.

For a fixed large label with spelling $Z$ and a short token to its right, take the last such large start $j$ in the group. Starts $i$ with $j-i<q$ give at most $B$ short labels by Theorem 1 on starts $i+p$. Otherwise $t=j-i$ is a period of $Z$ by overlap, with $q<=t<=p/2$. The following $q$ letters equal $Z[p-t,p-t+q)$. For another such $t'$ both blocks are translations of $Z[p-t-t',p-t-t'+q)$ by $t'$ and $t$, so they agree.

If the short token is first, take the earliest $j$ and $t=i-j$. Translate $Z[t-q,t)$ and $Z[t'-q,t')$ to $Z[t+t'-q,t+t')$ by $t'$ and $t$. Again only one more short label is possible. There are at most $8g H^2 B(B+1)$ adjacent types. Each occurs at most twice by the stopping rule. Adding twice the perfect rule count gives at most
$ 2g H B+16g H^2 B(B+1)<=32g H^2 B^2 $
since $B>=4$. The final length is one more than the adjacency count if all tokens are perfect. This proves Theorem 2.

= References
#refs(items)

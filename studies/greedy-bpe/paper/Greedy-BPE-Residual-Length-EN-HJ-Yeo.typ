#import "layout.typ": *
#import "references.typ": bibliography-items
#let title = "Tokens left by greedy byte-pair encoding"
#show: style.with("en", title, [Greedy byte-pair encoding])
#cover([Tokens left by greedy\ byte-pair encoding], [String algorithms])

For each sufficiently large length $n$, we construct a binary word on which an optimal list of pair merges leaves one token. With the same budget, greedy byte-pair encoding leaves $Omega(n \/ log log n)$ tokens. This holds even when every tie and the counting convention at every step are chosen to help the greedy procedure. A matching upper bound follows from the short-pair count in \[2, Sect. 3\]. The lower bound uses no complexity assumption.

= 1. The budget and the input

Begin with a single nonempty binary word. One merge chooses an ordered pair of adjacent token types and introduces a fresh type for it. Scan from the left, taking each available match immediately and skipping both inputs. For instance, the pair `aa` in `aaaaa` has raw count four and gives two replacements.

A greedy move maximizes either raw count or replacements. Allow both arbitrary ties and a fresh choice of score at each step. Write $G$ for the length left after $k$ moves, stopping early only at length one. This permits pairs with just one occurrence. Write $O$ for the least length attainable in at most $k$ full scans, with no frequency restriction. All logarithms have base two.

#highlight[
  *Theorem 1.* Over words of length exactly $n$ and all budgets, the worst ratio $G\/O$ is $Theta(n \/ log log n)$. Even the most favorable greedy choices give this order. For every integer $k >= 2^36$ in the range
  $ 256 log n <= k <= n \/ (10^5 log n) $
  there is a word of length exactly $n$ with $O=1$ and $G >= n \/ (500 log k)$. For inputs of length at most $N$, the corresponding lower bound $N \/ (500 log k)$ holds throughout $128 log N <= k <= N \/ (128 log N)$, again for $k >= 2^36$.
]

The same estimates hold if the comparator may select a subset of disjoint matches, or segment optimally over a vocabulary formed by at most $k$ binary concatenations. The lower bound uses only full scans. The upper bound requires only that no available token spells more than $2^k$ bits.

The ratio measures tokens left on the training string. Guarantees for the fraction of the optimum number of tokens saved \[4\] address a different quantity. Our examples do not give a comparable loss for the number saved, the size of a completed grammar, or the speed of a language model.

#pagebreak()
= 2. The count and the 16-letter example

== Upper bound

We include the short-pair argument of \[2, Sect. 3\], following the counting method in \[3\]. The maximum raw count never increases. Old types do not become newly adjacent, and every new pair has raw count at most the number of freshly produced tokens, by charging one designated coordinate. A scan takes all matches of an unequal pair. On a run of $a$ equal symbols it takes $floor(a/2)$ matches against $a-1$ raw occurrences. Either greedy convention therefore removes at least half the current maximum raw count.

If $G>1$, all $k$ moves took place and the maximum raw count left is at most $2n/k$. The ends of any current interval of whole tokens survived every preceding scan. Hence those scans, applied to its spelling in isolation, would have produced exactly the same token sequence. In particular a two-token spelling determines its ordered pair.

For integer $ell>=1$, pair consecutive tokens disjointly from the left. Fewer than $n/ell$ of those pairs spell more than $ell$ bits. The others have at most $2^(ell+1)$ possible spellings. Thus
$ G <= 1 + 2n/ell + (4n 2^(ell+1))/k <= 1+ (16n) / (log k) $
with $ell=floor((log k)/2)$ and $k>=16$. The last step uses $log k<=sqrt(k)$. Also $O>=n/2^k$. For $k<(log n)/2$ the ratio is at most $sqrt(n)$, and for larger $k$ the displayed bound suffices. Budgets beyond $n-1$ leave one token. This proves the upper estimates in Theorem 1.

== Where one extra move goes

Use the cell `ABCDCBDABDACDCAB`. In the following table the names in each row are local to that row, in the order $E,F,G,H,I$. The last column counts merges plus remaining tokens.

#data((1fr, 2.6fr, 1.65fr, 0.65fr),
  [Schedule], [Pairs in order], [Remainder], [Cost],
  [Greedy], [`AB CD FC` or `AB DC CF`], [`EGBDEDAGE`], [12],
  [Comparator], [`CD EC BD AB GA`], [`HFIIFH`], [11])

The sole leading pair `AB` occurs three times. It leaves `ECDCBDEDACDCE`, whose only repeated pairs are `CD` and `DC`. Taking either leaves exactly one repeated pair. Each comparator step takes two matches. The comparator spends two more moves and leaves three fewer tokens. After many cells it can spend the difference on doubling a complete period. To enforce the same choices on a binary input, the next sections assign tags and then force the greedy scans to assemble them.

== Related work

Baliga, Xie and Byju \[1\] study hardness for pair merges. The earlier study \[2\] gives a conditional lower bound for polynomial-time algorithms under the Exponential Time Hypothesis. We use its idea of tagging many copies of one word and then coding a period in binary. Here the input must control the greedy preparation of the codes as well as the later merges. All frequencies relevant to this preparation are counted below.

#pagebreak()
= 3. A period with distinguishable cells

== The parameters

Take an integer $h>=5$ and put $q=2^(2^(h-1))$, $L=2^h$. We have $q>=2^16$. Let $p$ be a power of two and $s$ a positive integer. We use these ranges.

#data((1fr,1.3fr,1.15fr),
 [Alphabet], [Number of tags per class], [Number of rows],
 [Full], [$p=q^2$], [$q <= s <= p$],
 [Reduced], [$4q <= p <= q^2\/16$], [$p\/16 <= s <= p$])

Put $m=p s$ and $Q=4p$. The main word $W$ will consist of $m$ tagged cells. The alphabet has four classes $A,B,C,D$, with $p$ symbols in each. A tag is a bit vector of length $b=log p$. Addition of vectors is bitwise exclusive OR, written $⊕$. We also read a vector as an integer from $0$ to $p-1$ when specifying the order.

== How a pair identifies the cell

Represent a tag as a polynomial of degree less than $b$ over the two-element field. Let $T$ act by multiplication by $t$ modulo $t^b+t+1$. Both $T$ and $T+I$ are invertible since neither $t$ nor $t+1$ divides the modulus. We need no irreducibility assumption.

Use rows $a=0,dots,s-1$ and columns $z=0,dots,p-1$ in numerical order with the column changing fastest. At $(a,z)$ use the cell in Section 2, with tags

#data((1fr,1fr,1fr,1.3fr),
  [$A$],[$B$],[$C$],[$D$],
  [$z$],[$z ⊕ a$],[$z ⊕ T a$],[$z ⊕ (T+I)a$])

Every symbol occurs $4s$ times in $W$. For any two distinct classes their tags in a cell determine $(a,z)$, since the difference between any two of the four linear maps $0,I,T,T+I$ is invertible. All neighboring classes within the cell differ.

The ordered class pair `BA` never occurs within a cell. At a join, including the cyclic wrap from the last cell to the first, the next $A$ has tag $z+1$ modulo $p$ in ordinary integer arithmetic. This identifies $z$, and the preceding $B$ recovers $a$. Thus at each fixed one of the 16 cyclic pair positions, taking all $p$ rows would give every ordered pair of tags exactly once. Selecting only the first $s$ rows preserves their outgoing wrap tags.

#pagebreak()
= 4. Binary codes that the greedy scans must build

There are levels $0,dots,h$. At each level $j<h$, the alphabet size is $N_j=4 times 2^(2^j)$. The first half has the left role, the second half the right role. Each role has $r_j=N_j\/2$ indices numbered from zero. The eight level-zero symbols have binary codes

#data((1fr, 3fr),
  [Role], [Codes],
  [Left], [`01` #h(10pt) `001` #h(10pt) `0011` #h(10pt) `011`],
  [Right], [`0001` #h(10pt) `00011` #h(10pt) `00111` #h(10pt) `0111`])

For $1<=j<h$, level $j$ consists of all pairs of a left and a right symbol of level $j-1$, in that order. We assign the left role to the new symbol if the most significant bits of the two within-role indices agree. Otherwise we assign the right role. Consequently, given a uniform parent of either fixed role, each child separately is uniform in its own role. Use numerical order within roles as detailed in Section 5, or lexicographic order when the choice is immaterial.

The top alphabet has $N_h=Q$ labels. We assign each one a different left-right pair of level $h-1$ in Section 5. One top label therefore expands to $L$ level-zero symbols. Their bits are concatenated without gaps.

== The extra tags at the front

List all $Q$ top symbols once each, first by class and then by numerical tag. Put a delimiter $Z$ at both ends and between successive symbols. Append $W$. Each delimiter is spelled by the fixed 13 bits `0000100001111`. If $T_1,dots,T_Q$ is the tag list, the period is

#highlight[$ Z T_1 Z T_2 Z dots Z T_Q Z quad W. $]

Each top symbol occurs $4s+1$ times per period. Each of its two components will be uniform on average. Inductively the codewords together use all eight bottom symbols equally often. Their mean bit length is $15\/4$, so the binary period length is
$ P = (16m+Q) (15\/4)L + 13(Q+1). $
The last bottom symbol of $W$ is in the right role. Permute the four bit strings in this role to give that particular index the code `0111`. The frequency arguments use only the roles, so this choice leaves them unchanged. It lets us append extra ones later.

We use $r>=1$ repetitions of this period, optionally followed by $t$ ones with $0<=t<P$. When $t>0$ we will require $r>=1000$. The delimiter and the extra tag list break ties between code-internal and cross-code pairs.

#pagebreak()
= 5. Assignments at the top two levels

Put $R=r_(h-1)=2q$. We give a left index and a right index in $[0,R)$ to each top symbol. Number the four classes by $c=0,1,2,3$.

== Full alphabet

Split a tag into its low bits $u in [0,R\/4)$ and high bits $v in [0,R)$. Assign indices $(c R\/4+u,v)$. All $R^2$ ordered pairs occur as top labels. Between labels in cyclic $W$, each right-left boundary pair has count $16m\/R^2=4s$. Indeed, at a fixed class position and row, the preceding high bits are uniform independently of the next low bits, being functions of disjoint bits of $z$. At a cell wrap the next low bits use numerical successor modulo $R\/4$, still a bijection. The next class is equally often each of the four classes.

== Reduced alphabet

Let $e=r_(h-2)=2sqrt(q)$. Then $R=e^2\/2$. Index each role at level $h-1$ by triples $(i,j,d)$ with $0<=i,j<e\/2$ and $d in {0,1}$. Here are the indices of its two children, with the most significant bit written first in each entry.

#data((1fr, 1.15fr, 1.2fr),
  [Parent role], [Left child], [Right child],
  [Left], [$(d,i)$], [$(d,j)$],
  [Right], [$(d,i)$], [$(1-d,j)$])

Use $j$ as the high bits and $(i,d)$ as low bits, with $d$ least significant. Split a tag into the low index $X$ of $log R$ bits and the high index $w$ of $log(p\/R)$ bits. Assign the pair
$ (X, X ⊕ D(c,w)), quad D(c,w)=c (p\/R)+w. $
Here $D$ is zero-padded to $log R$ bits. It fits since $4p\/R<=R$, and $p\/R>=2$ puts the low bit of $w$ in coordinate $d$. This gives distinct labels and uniform child marginals for each class. At a right-left top boundary, keeping all rows would give uniform counts by Section 3. The selected rows therefore give at most $16p^2\/R^2=4p^2\/q^2<=4s$ of any type.

We also need the projected boundary one level lower. For a uniform tag of a fixed class, the children touching the internal join have indices $(d,j)$ and $(d ⊕ D_d,i ⊕ D_i)$. The second is uniform conditional on the first, by the fair low bit of $w$ and the independent $i$.

Across top symbols in cyclic $W$, the subsequent first child uses a bijection on the low $(i,d)$ bits of $z$ from an exclusive OR or numerical successor. Conditional on these bits, the preceding tag still has independent uniform $j,w$. Its last child has index $(1-(d ⊕ D_d),j ⊕ D_j)$, hence is uniform. This holds also at row changes.

#pagebreak()
= 6. Frequencies before the cell merges

Call a pair *intended* at level $j$ if it consists of left and right symbols in that order giving one of the selected labels of level $j+1$. Its count per period is
$ mu_j = cases(
  ((16m+Q) 2^(h-j-1)) / N_(j+1) & "for " 0 <= j <= h-2,
  4s+1 & "for " j=h-1.
) $
Indeed every level is uniform on average when we count the codewords. At the top this holds by the extra tag list. Both child indices are uniform on average by Section 5. At every lower level all ordered pairs in the designated roles are present as labels of the next level, so uniformity descends. For $j<=h-2$, $N_(j+1)=r_j^2$.

== Why a boundary pair always has lower frequency

In the main word at level $h-1$, each right-left type has at most $4s$ occurrences, even cyclically. The training tags never touch one another. At level $h-2$ all right-left types have equal counts in cyclic $W$. For the reduced alphabet we verified both possible projections in Section 5. For the full alphabet both parent transitions were already uniform. In general, when the ordered parent pairs of given roles are uniform, the last child of the first parent and the first child of the second are independently uniform by the role assignment. This proves uniformity of the projected counts by descent.

For the training tags treated as separate words, right-left counts at level $h-2$ are likewise uniform from the projection *within* a top label. The same descent applies. Each top label contains $2^(h-j-1)$ parents at level $j+1$ and one fewer right-left join between them at level $j$. Thus for $j<=h-2$ any right-left type has total count bounded above by
$ (16m 2^(h-j-1) + Q(2^(h-j-1)-1)) / r_j^2 < mu_j . $
The term with $16m$ uses the cyclic upper bound. Dropping the wrap can only help.

== Joins to the delimiter

In the list of all top labels, the first and last level-$j$ symbols are uniform within their respective roles, first by the uniform top marginals, then by the role assignment. So at most $Q\/r_j+1$ edges per period of one type can link data and a delimiter in one direction. This includes one possible main-word incidence. For $j=h-1$ we have $2p\/q+1<4s+1$ in both parameter ranges. At lower levels use $r_j<=2sqrt(q)$ and $4s>=q$ to see $Q\/r_j+1<mu_j$. We will account separately for pairs that also occur within a delimiter.

#pagebreak()
= 7. The eight merges on bits

We now show that the counted levels actually arise. Give the outputs of the first four scans the names `2` through `5` in order. For the main word considered cyclically, normalize to 32 bottom codes. All eight codes occur four times each and every ordered transition between opposite roles occurs once, by Section 6. The table uses raw counts.

#data((1.1fr,1fr,2.3fr),
  [Pair taken], [Maximum], [All maximizers in cyclic data],
  [`01`], [32], [`01`, `10`],
  [`02`], [20], [`02`, `21`],
  [`31`], [12], [`31`],
  [`21`], [8], [`21`],
  [Any remaining], [4], [Unused ones among `03 04 41 51`])

To verify each row, take four times the sum of the within-code counts and add one for the last and first symbols at each ordered transition between opposite roles. After four scans the lists are `2, 3, 4, 5, 03, 04, 41, 51`. Each of the four remaining targets occurs in just its own code. Only `0` repeats among the right-role starts, and only `1` among their ends. Both are absent from the left-role lists. Thus even counting both orientations, each boundary type occurs at most twice. This remains true as lists contract to fresh symbols. Thus the last line applies in any order.

The scale for one full main word is $16m L\/32=m L\/2$. Removing its wrap and adding the training bits and their boundaries decreases any lead by at most
$ (15\/4) Q L +13(Q+1)+3 < m L\/4, $
using $s>=q\/4$, $q>=2^16$ and $m=p s$. With padding, $t<P<=100m L$ and $r>=1000$, so its extra counts are below $r m L\/4$. No type outside the table can win. Every listed pair has different symbols and attains its raw count under either score.

The input starts with zero and ends with one even after padding, so `01` beats `10` by one. At the second scan the data contribute equally to `02` and `21`, whereas each delimiter adds two `02` and only one `21`. Neither crosses a block edge. The next two choices are strict. The final code `0111` becomes `211`, then `51`, and finally the output of `51`, with no padding bit taken.

Name the outputs of `03 04 41 51` by `6 7 8 9`, respectively, in any chronological order. The delimiter reduces to `0 6 0 7 1 1` if `04` precedes `41`, and `0 6 0 0 8 1` otherwise. Indeed before the last four choices its two parts read `003` and `00411`. All eight steps respect the block boundaries.

#pagebreak()
= 8. Greedy preparation in any order

First consider only the periodic part. At a given level all intended slots are disjoint. Each remaining intended type scores $mu_j$ per period. A competing data pair, even one involving a newly joined token, splits at a right-left boundary of that level. The last and first level-$j$ symbols of its two sides determine the boundary type. Different occurrences use different physical boundaries. Thus Section 6 gives a strictly smaller raw count. The estimates stay valid in a linear word of $r$ periods, since the intended pairs are internal while the missing wrap only decreases other counts.

== Why level zero finishes before a delimiter changes

The delimiter pair `60` can occur also at a code-delimiter join. We bound all such incidences together. At this level every internal or incident delimiter pair contains a literal bit from the state after eight scans. Pairs within the data contain none. Even during partial compaction there are at most $7(Q+1)<m L\/4$ delimiter positions or joins per period. Padding contributes at most $t<r m L\/4$ if present. The intended score $r mu_0 >= r m L\/2$ therefore dominates.

Once level zero is complete, all data types are disjoint from the types appearing in the delimiters. For $j>=1$ an edge to a delimiter is bounded by $Q\/r_j+1$ per period, also under partial compaction. Within each six-token delimiter all five adjacent ordered types are distinct. Any new type formed there occurs once per delimiter and nowhere else in the periodic part. Thus any internal delimiter pair still present has $Q+1$ disjoint occurrences per period, including a possible self-pair. Its contraction and a code merge act on disjoint material. After all top labels form, remaining internal delimiter pairs outrank the data counts of at most three per period and the edge counts of at most two. Preparation therefore takes exactly
$ c=8+5+sum_(j=1)^(h-1) N_j + Q $
scans affecting the periods. Each delimiter is now a single token $Z$.

== Extra ones at the end

After the eight scans, padding tokens spell only ones. The sole adjacent pair of such tokens in the periods can be the final `11` in the first delimiter form. Contracting it also in the padding is harmless, since the resulting type has no all-ones neighbor in that delimiter. Other padding moves act only there. The period ends in `9` and then in data labels ending in that leaf. They do not occur before all-ones tokens in the periods. Thus the join into padding scores at most one. It cannot compete through the cell reductions below when $r>=1000$. Moves confined to the padding can delay that point, which only increases the lower bound on the length left.

#pagebreak()
= 9. The difference after a common budget

Every period now consists of $Z T_1 Z dots Z T_Q Z$ and the main word. In each cell `AB` occurs three times. Only two copies per period are possible for any other type, including either end of the tag list. Thus every cell takes `AB` first. Its fresh $E$ identifies that cell. During this phase `E` cannot create a competing triple, as its three internal contexts have different neighboring types on each side, counting exterior joins. At the end of this phase the two main-word extremities are fresh. All training edges, including joins to the main part, are now unique per period.

The score-two choices per period follow Section 2 independently in each cell. The two tags on distinct ordered classes identify the cell, all new types are specific to it, and each cross-cell pair has unique wrap information or cell-specific endpoints. After $3m$ cell steps all cyclic adjacent pair types within a period are distinct. There are $9m+2Q+1$ tokens per period.

== What greedy can still remove

From now on, follow the prefix of tokens wholly inside the $r$ periods. Its maximum raw count is at most $r$ and stays so under arbitrary later steps. Old pairs do not increase, new internal types have at most $r$ copies in that prefix, and a crossing at its end can only shorten it. Thus each step removes at most $r$ tokens of this prefix internally and at most one at its end. Since reaching the stated point takes at least $c+3m$ steps, for $k>=c+3m$ we obtain
#highlight[
  $ G >= r(c+12m+2Q+1-k) - k. $
  Without padding the last subtraction can be omitted.
]
If the budget ends earlier in the preparation or cell steps, the length at that point would already be a lower bound, giving the same inequality.

== A schedule reaching one token

Take the same preparation with `41` before `04`. Join each delimiter from the left so the padding ones stay untouched. The five full scans per cell in Section 2 leave $6m+2Q+1$ tokens per period. Joining them from the left uses $6m+2Q$ more scans. The first pair $Z T_1$ occurs once per period since all main symbols are fresh. Every new prefix is also unique per period.

This costs $c+11m+2Q$ steps. For the $r$ period tokens, doubling leaves the set bits of $r$ as distinct powers in decreasing order. Joining them takes the total additional cost to at most $2 floor(log r)$ steps, or $log r$ for a power of two. With padding, use the same procedure on its ones and join the two resulting tokens.

#pagebreak()
= 10. Matching the prescribed length and budget

Put $x=2k\/23$. Since $k>=2^36$, we have $x>=2^32$. Choose $q$ with $q^2<=x<=q^4$. Such a value exists because the successive choices for $q$ are squares of one another.

For powers of two $p$ from $4q$ to $q^2\/16$, the intervals $[p^2\/16,p^2]$ overlap consecutively and cover $[q^2,q^4\/256]$. The full alphabet adds $[q^3,q^4]$ with overlap. Select an interval containing $x$ and put $s=floor(x\/p)$. We obtain
$ m<=x<m+p, quad p<=4m\/q, quad 11.5m<=k<11.51m. $
For $j<h-1$ we have $N_(j+1)>=2N_j$. Hence $c<=13+8q+4p<=8p$ and $c+2Q<=16p<=64m\/q$. Also $(log m)\/2<=L<=log m$, $Q<=m$ and $P<=100m L<=100m log k$.

== Length bounded by $N$

Take the largest power of two $r<=N\/P$. Since $k<=N\/(128 log N)$, $P<=100m log N<=N$ and $r>N\/(2P)$. Now $log r<=log N<=k\/128$, so $c+11m+2Q+log r<=k$. This proves $O=1$. The unpadded lower bound gives
$ G >= 0.49m r >= N\/(500 log k). $

== Length exactly $n$

Put $r=floor(n\/P)$ and append $t=n-r P$ ones. Here $P<=100k log n<=n\/1000$, whence $r>=1000$. The comparator uses at most $4 log n+1$ steps beyond $c+11m+2Q$, fitting in $k$ since $256 log n<=k$ and $11.5m<=k<11.51m$. Thus $O=1$. Since $k<12m$ and $r>n\/(2P)$,
$ G >= 0.49 m r - k >= 0.45 m r >= n\/(500 log k). $
Taking $k=ceil(256 log n)$ for sufficiently large $n$ proves the global lower bound. Together with Section 2 this completes the proof.

== References

#refs(bibliography-items)

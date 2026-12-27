#import "layout.typ": *
#import "references.typ": items
#import "diagram.typ": shift-rows
#let title = "A superlogarithmic lower bound for Re-Pair on binary strings"
#show: style.with("en", title, [Re-Pair on binary strings])
#cover([A superlogarithmic lower bound \ for Re-Pair on binary strings],[GRAMMAR COMPRESSION])

A string can have a short grammar and still force Re-Pair to create many different rules. In the examples below, a single piece of text is reused with different starting positions for the merges. Each position makes the greedy scans create different symbols along a whole sequence of runs.

#highlight[
*Theorem 1.* For every sufficiently large integer $N$ there is an explicit binary string $V$ of length $N$ such that every greedy digram run defined below has
$ R(V)/g(V) >= 2^(Omega(sqrt(log N))). $
Here $g$ is the smallest grammar size and $R$ the size returned by Re-Pair. On these strings $log g(V)=Theta(sqrt(log N))$.
]

This is an asymptotic result. The explicit bound (3) exceeds one only from $d=578$ onward. Eventually it exceeds every fixed power of $log N$. It leaves open whether the worst ratio can grow as $N^(Omega(1))$. A full-scan merge schedule can also reach one token on these same strings with a factor $2^(Omega(sqrt(log N)))$ fewer steps than the greedy rule needs.

= 1. Model

All logarithms are base two unless indicated. A grammar for a nonempty string has one acyclic rule per variable and a designated start. Its size is the sum of the lengths of the right hand sides, with terminals written directly. A rule of length two costs two. We can discard unused and empty values and remove aliases.

At each step choose an ordered adjacent pair of maximum score. Score all pairs by their total number of occurrences, including overlaps, or by the maximum number of disjoint occurrences. The choice of convention can change at each step. All ties are allowed. Stop at maximum score at most one, taking zero for a word of length one.

Scan from the left. Take each available match immediately, skip both symbols and substitute the same fresh symbol, with a binary definition. After $u$ steps leaving $M$ symbols, the output size is $2u+M$. Reversing the inputs proves the corresponding result for fixed right scans. We do not choose arbitrary matchings inside runs or replace longer strings in a single step.

#pagebreak()
= 2. The limit of a single doubling stage

Hucke, Jeż and Lohrey \[1\] and Bannai et al. \[2, Theorem 3.7\] obtain $Omega(log n \/ log log n)$. In the latter construction, a de Bruijn word supplies $k$ bits. Replacing 0 by 01 and 1 by 10 gives a word of $2k$ bits. Read as binary integers, the prefixes of lengths $k+1$ through $2k$ give the lengths of $k$ runs of `a`, separated by `b`. One example has run lengths $20,41,82,165$.

Doubling and appending a bit gives an input grammar of size $O(k)$ while $n=Theta(4^k)$. After the forced doublings, many different factors of length $O(log k)$ give a grammar lower bound of order $k^2 \/ log k$ for the remaining word. The factor length is the divisor in this argument. With only $O(log n)$ runs, the bound of \[3\] also limits the complete procedure under disjoint scoring.

There is a further obstruction even when the input grammar nests arbitrarily many repeated sequences of runs.

#highlight[
*Lemma 2.* Start with any length-$n$ word of smallest size $g$. Perform only productive steps doubling the current highest power of a letter, interleaving letters arbitrarily. For the resulting word $T$, with its new symbols treated as terminals, put $s=log(2+n/g)$. Then
$ g(T) <= 100 g s / (log(2+s)). $
The steps already taken cost at most $2g$.
]

*Proof.* Binarize an optimum grammar by consecutive joins. It needs $J<=g$ joins and at most $g$ letters. For each letter $a$ let $L_a$ be its longest run. As in the run argument of \[3\], track the largest runs seen during construction, starting each length at one. A join can raise the maximum only for the letter common to its two ends at the join, and at most double it. Thus
$ sum_a log L_a <= J, quad B=sum_a (1+floor(log L_a))<=2g. $
This bounds the number of power steps by $J$.

Replace each maximal run $a^u$ by a single terminal $[a,u]$. The resulting list has a grammar of size at most $4J+3$. Keep the two outer runs of each constructed value exposed, or the only run, with one name for its nonempty interior if present.

#pagebreak()
At a join, fuse equal letters at the contact, then strip the new outer runs. All child interiors stay internal. The remaining list has at most two interior names and two exposed runs, costing at most four. The final list uses at most three entries. There are $r<=2g$ different types of maximal runs appearing in the completed word, since each length above one first arises in a fusion, at most one per join, and single letters supply the other possibilities.

Choose one of these maximal runs per type. They are disjoint. Their lengths sum to at most $n$. By concavity and monotonicity of $x log(1+n/x)$ for $x>0$,
$ D=sum_([a,u]) (1+floor(log u)) <= 2 r log(1+n/r) <=4g s. $
Here $1+floor(log u)<=2log(1+u)$.

If letter $a$ has reached depth $e$, its image on a run of length $u$ is $floor(u/2^e)$ copies of the top token followed by the lower set bits in decreasing order. This follows by induction using the left scan. Give each bit position $i$ up to $floor(log L_a)$ a symbol, using the current alphabet for $i<=e$ and doubling the preceding value in auxiliary grammar rules for $i>e$. This costs at most $2g$ over all letters. The run image can now be written as the descending list of symbols for its set bits.

Take $b=max(1,floor(log s))$. Group consecutive positions for each letter into blocks of $b$ starting at the bottom, with a possibly shorter last block. Make names for all nonempty subsequences in descending bit order within a block of length $ell$. A singleton already has a name. For longer lists append the last element to the name for the prefix. The cost is at most
$ 2(2^ell-1) <= 2ell (2^b-1)/b, $
since $(2^ell-1)/ell$ is increasing. Each run type now needs at most $1+(1+floor(log u))/b$ entries selecting block names. Substituting these definitions into the run list costs in total at most
$ 4J+3+2g+2 B 2^b / b+r+D/b <= 11g+12g s/b, $
using $2^b<=2s$. As $s>=log 3$, we have $log(2+s)<=2s$ and $log(2+s)<=4b$ from $s<2^(b+1)$. These inequalities prove Lemma 2.

A lower bound using only this checkpoint's optimum and the cost already incurred therefore stops at the earlier order. Lemma 2 puts no such limit on the cost of a particular continuation. We next force steps that cross between letters.

#pagebreak()
= 3. Two rules for every crossing position

For now the alphabet may grow. Give each vertex $v$ of a layered graph its own letter $a_v$. A pure symbol $A_(v)(p)$ spells $a_v^p$. A mixed symbol on an edge $e=(v,w)$ spells
$ B_(e)(p,r) = a_v^r a_w^(p-r), quad 0<r<p. $
We write a symbol and its spelling interchangeably when no confusion is possible. The integer $p$ is a power of two. We call it the width. The position $r$ is called the offset.

At a fixed width, a pair consisting of $A_v$ and $B_e$ in that order can extend the mixed symbol to the left. A pair consisting of $B_e$ and $A_w$ can extend it to the right. Both extensions are useful. One creates offset $p+r$ at width $2p$, the other creates offset $r$. An additional pair $A_v A_w$ gives the middle offset $p$. Starting from letters, these rules produce all offsets at each doubled width.

== Two records sharing a middle word

Take $p=8$ and successive letters $a,b,c,d$ in this example. A mixed token $C$ of width four joins two sites of width-eight tokens. At offsets $r=1,3$ the five tokens have spellings
$ a^8, quad a^r b^(8-r), quad b^r c^(4-r), quad c^8, quad c^r d^(8-r). $
#shift-rows()
The green lines mark identical copies of $b^8 c^12$. Each row needs its own two outer runs. All the middle letters can be shared in the input grammar. Yet extending at the mixed symbols to the left at both sites gives four different rules across these two rows.

For instance, the first run has length nine on the upper row and eleven on the lower one. The last run has length seven and five respectively. The two left extensions at the first site now give $a^9 b^7$ and $a^11 b^5$. The same calculation works after the connector, where the $c$-run has length twelve in both rows.

A long path repeats this effect at many sites. The risk is that a pair next to a connecting token becomes more frequent than a desired extension. We use connecting tokens of two widths to spread those competing counts. At each pair of stages, the number of available edge shifts falls by a factor of three while the number of possible offsets grows by a factor of four.

#pagebreak()
= 4. Edges and order of the scans

Fix an integer $d>=4$. Set $K=4^d$ and, for $h=0,dots,d-1$, put
$ m_h=96 times 3^(floor((d-1-h)/2)) times 2^((d-1-h) mod 2), quad W=m_0. $
There are $K+1$ layers. Their vertices are $(i,x)$ with $0<=i<=K$, $0<=x<W$. For each shift $s$ from 0 to $W-1$ join $(i,x)$ to $(i+1,(x+s) mod W)$ at every $i<K$. Each shift is a matching at each layer. The edge itself determines the shift.

Stage $h$ uses width $p=2^h$ and the active shifts
$ S_h={0,dots,m_h-1}. $
The depth of a shift is the last stage at which it is active. At each layer $i$ in increasing order prescribe the following groups. In the two middle rows take every integer $1<=r<p$. An edge $e=(v,w)$ in the table starts at layer $i$ and has active shift.

#data((0.85fr,1.75fr,1.8fr,1fr),
 [Group],[Pair],[New symbol],[Value $b$],
 [$D_i$],[$A_(v)(p) A_(v)(p)$],[$A_(v)(2p)$],[3],
 [$L_i$],[$A_(v)(p) B_(e)(p,r)$],[$B_(e)(2p,p+r)$],[2],
 [$R_i$],[$B_(e)(p,r) A_(w)(p)$],[$B_(e)(2p,r)$],[1],
 [$M_i$],[$A_(v)(p) A_(w)(p)$],[$B_(e)(2p,p)$],[0])

Use $D_i$ at every vertex in layer $i$. Layer $K$ uses only $D_K$. Empty groups are ignored. Start with $A_(v)(1)=a_v$. Nesting of the shift sets supplies every required input symbol. Each prescribed symbol has a distinct spelling. We allow any order within a group and will prove that other steps can occur only in regions already processed.

== Desired frequencies

For this stage put
$ G=G_h=180 times 2^(64d(d-1-h)), quad F=1024 K G. $
The count needed *in this stage's own batch of text* for each pair in a group is
$ F+(4(K-i)+b)G. #h(22pt) (1) $
These numbers are in $[F,1.01F)$ and drop by at least $G$ between successive nonempty groups. We construct the batches next.

For example, with $d=4$ the layer size is $W=576$. The four active set sizes are 576, 288, 192 and 96. At the last stage each of the 96 shifts requires all seven nonzero offsets of width eight. The fourteen extensions and the middle merge then produce all fifteen offsets of width sixteen on each remaining edge.

#pagebreak()
= 5. Records and connecting edges

A record has a body, a different private guard letter at each end, and a positive integer weight. No other record uses its guards. Repeat the entire guarded word by its weight. Concatenate all these repetitions, in stage order and then any fixed order of record parameters. Symbols in a body always specify their original letter spellings. We call each such prescribed symbol a tile.

For every $D,M$ pair and each $L,R$ pair with $r=p/2$ when $p>=2$, take 12 records. Each body is just that pair, and each weight is one twelfth of (1). This finishes a batch of width one or two.

== Two choices of width for connections

Assume $h>=2$ and write $q=p/2$, $m=m_h$. For the other offsets split the integers $r$ into the two halves $0<r<q$ and $q<r<p$. Use connecting shifts from
$ T=S_(h-1) without S_h, quad U=S_(h-2) without S_(h-1). $
A shift in $T$ last participated one stage ago and gives a token of width $p$. A shift in $U$ last participated two stages ago and gives a token of width $q$. The following table gives set sizes and the fractions of a site's weight assigned to the two sets.

#data((0.8fr,1fr,1fr,1.1fr,1.1fr),
 [Case],[$abs(T)$],[$abs(U)$],[$T$ share $alpha$],[$U$ share $beta$],
 [I],[$m$],[$m$],[$2/3$],[$1/3$],
 [II],[$m/2$],[$3m/2$],[$2/5$],[$3/5$])

For each active shift $s$, assign 12 distinct shifts from $T$ of the same parity as $s$. Use the same list for both halves. For each $s$ and each half separately assign 12 distinct shifts from $U$ of the opposite parity. For each parity, list requests in lexicographic order, repeating each request 12 times consecutively. Assign the eligible shifts cyclically in increasing order.

The consecutive sets all have even size. There are at least 12 eligible shifts for each assignment. The table shows that each eligible set size divides the corresponding number of requests. Thus each member of $T$ is assigned $12m/abs(T)$ times. Each member of $U$ is assigned $24m/abs(U)$ times counting both halves. Make these choices once, independently of the vertex and layer.

#pagebreak()
= 6. A path supplies many pairs

Fix an active $s$, a half and an offset $r$ in it. Choose one of the assigned connecting shifts $t$, one direction $L$ or $R$, a starting layer $j in {0,1}$ and a starting coordinate $x in {0,dots,W-1}$. Put
$ (ell,z,gamma)=cases(
 (p,r,alpha) & "if " t in T,
 (q,r mod q,beta) & "if " t in U.
) $
In particular $1<=z<ell$.

Start at $(j,x)$. Use shift $s$ at layers $j,j+2,dots$ less than $K$, connecting successive such edges by one edge of shift $t$. End immediately after the last shift-$s$ edge. A shift-$s$ edge is called a site. Concatenate these tiles along the path.

#data((2fr,2fr,1.8fr),
 [Edge],[Direction $L$],[Direction $R$],
 [Site $e=(v,w)$],[$A_(v)(p) B_(e)(p,r)$],[$B_(e)(p,r) A_(w)(p)$],
 [Connection $f$],[$C=B_(f)(ell,z)$],[$C=B_(f)(ell,z)$])

Vary $j,x$ over both parities and all coordinates. Each edge of shift $s$ is a site exactly once, since each shift is a bijection. Each edge of shift $t$ is a connection at most once for these path choices. Its layer determines the starting parity.

== Adjusting counts without separate words for every site

Use the full body at weight $F gamma/12$. For each bit $k=0,dots,2d+2$, make another record along this path, of weight $2^k G gamma/12$. At every site test bit $k$ of $4(K-i)+b$, numbering bits from zero at the low end. Omit just the pure tile if that bit is zero. Keep every mixed tile, including each connector. These are the masked records.

All weights are integral since $G$ is a multiple of 180. The highest bit suffices since $4K+3<8K$. A path and all its masks together weigh less than
$ (F+8K G)gamma/12 < 1.01 F gamma/12. $
Each pure tile at a site supplies its intended pair. Summing over the masks and the 12 choices of each width gives (1), since $alpha+beta=1$.

Crucially, the choice to omit a pure tile does not depend on $r$. We will use this when bounding the size of the input grammar.

#pagebreak()
= 7. The parse inside a record

Assume the prescribed groups are processed in order and ignore outside interference for now. We prove that a body in batch $h$ is read as exactly its displayed tiles at the start of stage $h$. Each earlier stage $a<h$ starts with these tiles subdivided from their own left ends into blocks of length $u=2^a$. This assertion starts with the original letters.

At stage $a$, pair consecutive blocks inside each tile from its start to make blocks of length $2u$. The only tiles left unpaired are the old connections of width $q$ when $a=h-1$. These are mixed tokens on shifts now inactive. Every intended pair is prescribed. Pure outputs use $D$. For a mixed output of width $2u$ the transition may be in the middle, in the right half or in the left half. These three cases give $M,L,R$ respectively. The shift is active at $a$ because the tile has width at least $2u$ and uses an edge active up to the production of that width.

== Why no scan takes a different pair

The letters follow a path in increasing layers with one contiguous run per vertex. At layer $i$, pure blocks needed as right inputs at the preceding layer have already been taken. Of the remaining pure blocks of this vertex there is an even list for $D$, followed by at most one block to start $L$ or $M$. Indeed a pure block needing a different mate to its left is first in the original list of pure blocks at this vertex. A pure block needing a different mate to its right is last. All other pure blocks form internal pairs. The left scan does precisely the $D$ pairing.

A mixed block on an active edge needs a pure mate on the left or on the right. In the first case $L$ takes it before $R$. In the second case no free pure block remains to its left after $D$, so $R$ takes it. For a transition at the middle there is no mixed block there. The free pure block starts $M$ and takes its intended mate. There is no other free pure block to start an unintended $M$. An old connection that is already a whole tile cannot be touched at this last step because its shift is inactive.

New symbols have width $2u$ and are never inputs to this stage. These arguments also apply where no pure block occurs and show that order inside each group is irrelevant. Induction gives the subdivision assertion.

At stage $h$ itself an individual record has only its intended pair. In a path body all other adjacencies touch an inactive connector. The intended pairs are disjoint. Each is taken exactly once and every unfinished pair retains its count (1). Every new adjacency uses a new symbol.

#pagebreak()
= 8. Competition between pairs

Every competing pair inside a record body of the current batch touches a connector $C$, including pairs formed next to it by an extension. We bound raw counts, so the bounds also cover disjoint scores.

For $C A_v$ the pure symbol can only be supplied by the following $L$ site. The connector's edge and offset are fixed by $C$. Only one $r$ can supply this offset per assignment, with separate assignments for the two halves for $U$. At most one path uses this edge for the chosen parameters. Thus the count is at most
$ 1.01 F max((alpha m)/abs(T), (2 beta m)/abs(U)) <= 0.808 F. $
The same bound holds for $A_w C$ using $R$ at the preceding site.

If both symbols are mixed, one is a connector and the other uses an active shift $s$. This determines their roles. The active mixed label specifies $r$ directly at width $p$, or by reduction modulo $p$ at width $2p$. Allow both directions. For the fixed $s,r,t$, each connecting edge is used at most once per direction apart from masks. The bound is $2 times 1.01 F/12$. This includes sites with no pure symbol. There are no consecutive connectors. Each guard has multiplicity less than $1.01F/12$.

== Earlier batches cannot duplicate a live pair

On completing a batch, each individual body consists of just one symbol. Every internal pair left in a path body consists of two mixed tokens. One uses a shift $s$ active at that stage. The connector uses a shift $t$ of strictly smaller depth. Such pairs are never prescribed.

For this pair to occur inside a later body, the later spelling must traverse both underlying edges. An individual record traverses at most one. In a later path body $t$ must be a connection since it is no longer active. Hence the adjacent edge $s$ must be a site. Only a connection from $T$ can be reused, and then only in the very next batch as a member of its $U$. In that case the same $s,t$ would need first equal and then opposite parity. This is impossible.

The argument uses edge identities in token spellings. It holds during the entire preparation of a later batch, in either order of the two mixed tokens. It is the reason for prescribing the parity of a connecting shift.

#pagebreak()
= 9. Separation of the stages

Write $n_h$ for the full length of batch $h$, including guards and repetitions. There are at most $60 K W m_h$ individual records. We have at most $2K W$ choices for $D$ and at most $3 K W m_h$ others, all split 12 ways. There are at most
$ 96(2d+4) W m_h p $
path records. The factors come from two directions, fewer than $p$ offsets, 24 assignments, two starting parities, $W$ choices of coordinate, $m_h$ active shifts and $2d+4$ versions including the full record. Since $d p<=K$, the combined count is at most $400 K W m_h$.

Each guarded body has length at most $4K p$ and weight less than $2F$. Thus
$ n_h <= 3200 K^2 W m_h p F <= 2^(24d) G_h, $
using $W<=2^(d+7)$, $m_h<=W$ and $p<=2^d$. The full word $P$ has length
$ n<=2^(25d) G_0 <=2^(64d^2). $
Later batches together have length at most $2^(25d) G_h 2^(-64d)<G_h/4$, or zero at the last stage. The length tends to infinity from the $D$ records alone.

== Induction for greedy choice

During stage $h$ call all batches with index at least $h$ live. Their guards remain intact. Within the rest of the word each adjacency touches a guard of a processed record, touches a fresh symbol private to this processed part, or is a mixed pair left at the completion of a processed batch. Initially the processed part is empty.

While any prescription in stage $h$ remains, the next group scores at least $F$ even by disjoint counts. Its $D$ bodies contain exactly two copies behind guards. No live guard can be touched, since each has fewer than $F$ occurrences. By Section 8 no internal pair of the processed part also occurs live or is prescribed. A step there preserves the invariant, as its new symbol stays private.

A competing live pair has raw count at most $0.808 F+G_h/4<F$. Each unfinished prescribed pair scores between (1) and (1) plus $G_h/4$. Hence a live step must be in the next group. The parse of Section 7 is valid at each group prefix. Steps in the processed part cannot delay a group forever because the length decreases. After the last group the batch joins the processed part with the asserted invariant. This proves that every run executes the prescription.

#pagebreak()
= 10. Cost of the input grammar

Make powers of all vertex letters through width $2^d$ by repeated doubling at total cost at most $2d(K+1) W$. Any run of length at most $2^(d+1)$ now uses at most $d+2$ entries by binary expansion, using two copies of the largest power for $2^(d+1)$. This suffices for each run of an individual body.

== The shared part of a path

Fix all parameters of a path except $r$ in its chosen half. This fixes its connecting shift, starting coordinate, direction and mask. Every transition lies in a mixed tile. The part of such a tile to the left of its transition has length either $r$ or $r mod q$. The rest has length equal to the width minus this left length.

An interior run between two transitions has length
$ ("previous width" - "previous left length") + "next left length" + epsilon p, $
where $epsilon$ is zero or one according to the possible pure tile. The mask fixes $epsilon$, and both left lengths increase by one for each unit increase of $r$ inside the half. Every interior run has constant length. Each run is positive and at most $3p<=2^(d+1)$.

One shared interior suffices per path with $r$ suppressed. There are at most $192(2d+4) W m_h$ such choices per batch by the same count as in Section 9 with two halves in place of $p$ offsets. Each costs at most $(K+1)(d+2)$. Empty interiors can be omitted.

== Comparing the costs

A record needs at most $2(d+2)+3$ entries for two outer runs, the interior if present and two guards. Its weight is at most $n$. Repeated doubling of the guarded body followed by the selected powers in one start rule costs at most $3log n+1$ more per record. Thus, using $m_h<=W$,
$ g(P) &<= 2d(K+1) W +192(2d+4)d W^2(K+1)(d+2) \
 & quad +400 d K W^2 (2d+8+192d^2) \
 &<= 2^28 d^3 K W^2. $
In the last stage alone there are $K W m_(d-1)(2^d-1)$ required steps of types $M,L,R$. Their rules cost at least $96 K W 2^d$. Since $W<=192 (sqrt(3))^d$,
$ R(P)/g(P) >= (2/sqrt(3))^d / (2^32 d^3). #h(18pt) (2) $

#pagebreak()
= 11. Simulation on a binary alphabet

It remains to encode each vertex and every private guard without giving the greedy scans a shortcut. The following statement works for any input.

#highlight[
*Lemma 3.* Let $P$ have length $n>=1$ and use $sigma$ letters. There is a binary word of length $n_0$ between $n$ and $(n+2)^128$ and minimum size at most $2^26 g(P) log(n+2)$ such that every run reaches a suffix equal to $P$ up to renaming. All later steps in that suffix form an ordinary greedy run on $P$.
]

A cut at a pair of raw count one is permanent. A later step removing that cut would have at least two raw matches. Expand its two inputs into the alphabet at the time of the unique pair. At their split, the matches exhibit two different seams of that same type. This is impossible even for overlapping matches.

== Growing alphabets

Use distinct alphabets of sizes
$ N_0=16, quad r_j=floor(N_j/3), quad N_(j+1)=4 r_j. $
Stop at the least $t>=1$ with $N_t>=sigma+1$. Each size ratio lies between $6/5$ and $4/3$. Check 16 directly, then use $4floor(N/3)>=4(N-2)/3$ for $N>=20$.

At each $j<t$ use left symbols $X_i$ and right symbols $Y_i$ for $0<=i<r_j$, and $z=N_j-2 r_j$ other symbols $Z_0,dots,Z_(z-1)$ as separators. We have $z>=r_j$ and $z>=6$. The next alphabet has one symbol for each of the pairs
$ X_i Y_((i+e) mod r_j), quad 0<=i<r_j, quad 0<=e<4. $
Use any fixed bijection. These pairs are distinct. Every child appears in exactly four definitions.

Let $S_t$ now denote $P$ renamed injectively in the last alphabet, leaving at least one spare symbol. In this part $S_j$ denotes a word. To build $S_j$ backwards, put
$ T_j=1000(n+1) 128^(t-1-j). $
First make the list on the next page. Then append the word $S_(j+1)$ with each symbol expanded into its two children. We call this suffix the data at level $j$.

#pagebreak()
= 12. Forcing a level

For each next-level symbol $Q$ with defining pair $X_i Y_((i+e) mod r_j)$ and for each $f=0,dots,5$ put the following block into the list.
$ (Z_((i+f) mod z) X_i Y_((i+e) mod r_j))^(T_j) $
Order the blocks so their last $Q$ is a left symbol of level $j+1$ if $j+1<t$, and a spare symbol at the top otherwise. Use any fixed order subject to this constraint, for example move one suitable block to the end of lexicographic order.

== Multiplicities

In $S_j$ every symbol occurs at most $26 T_j$ times. Each $X,Y$ occurs $24 T_j$ times in the list. Each $Z$ belongs to at most 24 blocks, since at fixed $f$ the map $i mapsto (i+f) mod z$ is injective and $e$ has four choices. Within the data each child occurs at most four times the next level's largest multiplicity. By downward induction this is at most $4 times 26 T_(j+1)<T_j$, or at most $4n<T_j$ at the last expansion.

During any partial level of defining mergers, a pair internal to the data has raw count at most $T_j$. Every old symbol has this bound there. A new symbol arises for just one next-level label. Indeed data consist of left-right pairs. Their boundaries are right-left, so even the first such scans cannot cross between them. Later boundary changes always involve a new symbol.

== The competing pairs

Within the list each pending defining pair has $6 T_j$ disjoint matches. All other pairs touch a separator. A given $Z X_i$ has at most $4 T_j$ occurrences by the four choices of $e$ and the six distinct separators for that choice. A given $Y_i Z$ has at most $4 T_j+24$ occurrences. For each of the four definitions using $Y_i$ at most one block uses that $Z$. Allow all 24 exits from such blocks too. These bounds still apply with the child merged into $Q$, since that fixes more of the original pair.

Adding the data and one possible join, any rival has raw count at most $5 T_j+25<6 T_j$. Thus within $S_j$ the defining pairs win in arbitrary order. They leave alternating separators and labels followed by $S_(j+1)$. Their interface is unique in this word. At an intermediate level it is a left symbol and a separator, which elsewhere in the data can only be preceded by a right symbol. At the last level the spare symbol is absent from the data. Every internal prefix pair has an old separator.

#pagebreak()
= 13. The sixteen initial labels

Use eight little codes in the two roles below. Assign the 16 level-zero labels bijectively to all left-right pairs of little codes. Encode $S_0$ and let $b$ be its bit length.

#data((1fr,3.4fr),
 [Left],[`01` #h(13pt) `001` #h(13pt) `0011` #h(13pt) `011`],
 [Right],[`0001` #h(8pt) `00011` #h(8pt) `00111` #h(8pt) `0111`])

Write $Z^*=$ `0000100001111`. Put $B=4096$, $E=100(b+1)$. Prepend a calibration prefix containing, for each level-zero code $Q$,
$ (Z^* Q^B)^E. $
Put a left label last. There is no delimiter between its final copy and the data. This defines the binary word in Lemma 3.

== The first eight choices

Call the results of the first four scans 2, 3, 4 and 5 in order. For a reference cyclic count include each little code four times and each ordered transition of opposite roles once. The table uses raw counts.

#data((1fr,1.15fr,2.6fr),
 [Pair],[Maximum],[All maximizers],
 [`01`],[32],[`01`, `10`],
 [`02`],[20],[`02`, `21`],
 [`31`],[12],[`31`],
 [`21`],[8],[`21`],
 [Remaining],[4],[Unused among `03 04 41 51`])

For each row add four copies of each internal count and the last-first pair at each of the 32 transitions. After the first scan the lists are `2 02 021 21 002 0021 0211 211`. Replacing `02`, then `31`, then `21` gives the next three rows. The lists after these four scans are `2 3 4 5 03 04 41 51`.

Every remaining target occurs only inside its own code. Only 0 repeats among the right lists' starts and only 1 among their ends. Neither occurs in the left lists. Every boundary type therefore occurs at most twice counting both orientations. This persists after any subset of the last four targets. Every selected pair consists of different symbols, so its full raw count is attained.

#pagebreak()
= 14. Separation after calibration

The 16 separate cyclic powers $Q^(B E)$ realize the reference counts times $B E$. Breaking the cycles into the stated runs deletes at most $16 E$ transitions. Delimiters add at most $16 E times 14$ pairs including both ends. The data add at most $b+1$. The total perturbation at each state is less than $B E/2$.

For this comparison, none of the intended scans crosses a little-code or delimiter end. All the bit pieces start with zeroes and end with ones. After `01` each piece is some zeroes, one 2 and some ones, treating the delimiter as two pieces. For `02` no piece ends with 0. For `31` and `21` none starts with 1. During the remaining scans no piece ends with 0 or starts with 1. Thus a strict loser in the table, trailing by at least one reference unit, cannot win.

The entire word starts with 0 and ends with 1. Hence `01` beats `10` by one. At the next scan each delimiter contributes two `02` and one `21`, breaking the tie despite at most $b$ adverse data occurrences. Deleting the cyclic joins cannot affect either count. The other rows cover every resulting order.

Call the outputs of `03 04 41 51` by the names 6, 7, 8 and 9 respectively. The delimiter, which after four steps was `00300411`, becomes `060711` if `04` precedes `41`, and `060081` otherwise. Its ends are outside the eight small symbols, and it has no left-right pair. Each desired level-zero pair has $B E$ calibration matches. Within powers the reverse pairs or pairs of identical finished labels have at most $E(B-1)$ occurrences of each type. These types identify the label. They do not occur at delimiter edges or inside them. Delimiters touch at most $112 E$ pairs in all. The remaining data and their join add at most $b+1<E$. Thus all 16 labels form first.

== Isolation through successive levels

Calibration now has only equal level-zero pairs or pairs touching lower symbols. Its join to $S_0$ is a left label followed by a level-zero separator, a unique pair. Its cut is permanent. No two identical level-zero labels occur consecutively in $S_0$ or during its level-zero scans. New neighbors include a fresh symbol. Later all level-zero symbols are gone from the live region.

At any later level $j$, a completed list still has only pairs touching an older separator or pairs involving symbols private to the processed prefix. Any unchanged earlier join now internal to that prefix also uses older symbols.

#pagebreak()
Consequently a step inside the processed prefix cannot target a pair in the live suffix. Any new adjacency it makes touches a private symbol. The current interface stays unique because any duplication at a later time would already duplicate its original seam on expansion. Thus the prescription of Section 12 applies whenever a live step occurs. A live score of at least two remains while a level is unfinished, and the length decreases even at steps confined to the prefix.

This proves the invariant by induction. Each new join asserted unique in Section 12 is also unique globally. Both of its labels have just been made in the live region. After reaching $S_t$, the same separation persists because the spare symbol is absent from the data, and new pairs there contain symbols private to the data. The suffix steps therefore give a legal greedy run to completion, using the last score convention at termination.

*One-letter case of Lemma 3.* If $n=1$, then $t=1$, $N_1=20$ and $T_0=2000$. After the first 24 scans the join to $S_0$ is unique as above. The list in $S_0$ ends in a right symbol, followed by the single data pair's left symbol. This right-left edge occurs just once. Every other list exit has a separator, and calibration has no unequal level-zero neighbors. Its cut is permanent too. The 20 definitions therefore leave exactly one data token, following the spare. The projected run has zero moves.

== Size of the binary simulation

Write $L=log(n+2)$. The geometric growth gives
$ t<=5L, quad N_t<=20 sigma, quad sum_(j=0)^t N_j<=6 N_t, quad T_0<=2^(43L). $
Indeed $t<=1+log(sigma+1)/log(6/5)$, and $N_t$ is at most the larger of 20 and $4(sigma+1)/3$. Section 12 gives $b<=10 times 16 times 26 T_0$. The binary length is at least $n$ and at most
$ b+16 E (13+10 B)<=2^27(b+1)<=(n+2)^128. $

Write the sixteen initial labels and the delimiter in bits at cost at most 173. Define higher labels in at most $12 N_t$ entries. Reuse the original grammar for $S_t$, renaming terminals. There are at most $36 N_t$ list blocks and 16 calibration blocks. A list block uses a separator and one defined label. Doubling its body and spelling its exponent in binary costs at most $3+3log n_0$ including the body and start entries. A calibration block additionally takes twelve doublings for $Q^B$ and costs at most $27+3log n_0$.

Since $sigma<=g(P)$ and the original start uses one more reference, the total is at most
$ g(P)+1+173+12N_t+(36N_t+16)(27+384L) <=2^26 g(P) L. $
This proves Lemma 3. The construction forces a parse of the binary codes themselves, so the choice of input alphabet no longer affects the lower bound except through these estimates.

#pagebreak()
= 15. Every sufficiently large length

Take any integer $N>=2^(16384 times 4^2)$ and set
$ d=floor(sqrt(log N)/128). $
Use the word $P$ of Sections 4 to 10 with this $d$ in Lemma 3. The original exponent in the calibration prefix was $E_0=100(b+1)$. One unit of this exponent contributes
$ c=sum_Q (13+B abs(Q)) <=16(13+10 B)<2^20 $
bits, where $abs(Q)$ denotes its code length. The original binary length satisfies
$ n_0=b+c E_0 <=2^(128(64d^2+2)) < 2^(16384 d^2-1) <=N/2. $
Now use $E=floor((N-b)/c)$ and prepend $a=N-b-c E$ zeroes. This gives exactly $N$ bits. We have $E>=E_0$, $a<c<2^20$ and $E>=2^20$.

No extra zero is used by the first eight scans. The first delimiter begins with four zeroes, retains a leading zero and none of those targets is `00`. Thus the total perturbation is at most $16 E(1+14)+b+1+a < B E/2$ with both tie differences unchanged. In the next 16 scans they change only the count of `00`, a competitor touching lower symbols. Their bound is now $112 E+a+b+1<B E$. The unique join and subsequent separation are unchanged.

For a grammar let $s<=2^26 g(P) log(n+2)$ be the bound from Lemma 3. Retain the old rules. The $b$-bit suffix can be specified by at most $s$ entries. Start at its first terminal and append right siblings on the path to the root in bottom-up order. Including the first terminal, the cost is at most the sum of the ancestor rule lengths. No variable repeats on the path. For each new calibration block, $10+24+14=48$ entries suffice for its label, twelve doublings and the delimiter with one reference. Doubling and spelling the new exponent costs at most $3log N+1$ more. The extra zeroes need at most $3log N+2$, also for $a=0$. Thus
$ g(V)<=2s+16(49+3log N)+3log N+2 <=2^28 g(P) log N. $
Since $R(V)>=R(P)$ for the projected run, (2) gives
$ R(V)/g(V) >= (2/sqrt(3))^d / (2^60 d^3 log N). #h(16pt) (3) $
Its log is at least $(sqrt(log N)/128-1) log(2/sqrt(3))-60-(5/2)log log N$, proving Theorem 1.

*Threshold.* The right side of (3) exceeds one exactly from $d=578$, or $log N>=5 thin 473 thin 632 thin 256$. Indeed it lies in $(A_(d) (d/(d+1))^2,A_d]$ for $A_d=(2/sqrt(3))^d/(2^74 d^5)$. The log of $A_d$ is convex. At both $d=4$ and $d=577$ we have $4^d<3^d 2^148 d^10$. At $d=578$ we have $4^d>3^d 2^148 d^6(d+1)^4$. Both endpoints increase thereafter since $4 times 578^10>3 times 579^10$.

#pagebreak()
= 16. How large is the smallest grammar?

We determine its logarithm up to $O(log d)$. In batch zero the $K W^2$ edges each have twelve individual $M$ records with two private letters each. Thus $sigma>=24 K W^2$. We must also quantify what survives this argument on the binary alphabet.

== Pairs after disjoint rounds

Consider $r$ rounds on any word of minimum size $b$. In each round the targets go from one class to a disjoint class. Only round-start symbols can be inputs. Replace all matches of each target by one fresh symbol of its own, so the round acts simultaneously. The final number of distinct adjacent pair types is at most
$ b(2+12r). $

To prove this, binarize the grammar with at most $b$ joins. Choose an actual occurrence for each variable in the expanded tree, using the root for the start. For each child slot at a representative join, compare its actual child $A$ with that child's chosen occurrence $C$. Align by original coordinates measured from each start. Cuts are token endpoints and never return once removed. Between two surviving common cuts the lists in the two copies are identical. Each full scan has agreed there with a scan in isolation since neither end was crossed.

In a round, at most two previously common cuts survive only in $A$. If there were three, both inputs at the middle one would be between the outer two at round start. A selected match there would be taken in both copies, by disjointness. Thus at most $2r$ cuts survive only in $A$ at the end. An internal pair with all three cuts common occurs also in $C$ by isolation. At most three adjacent-pair triples touch any cut, giving at most $6r$ additional types per child comparison.

At a parent join at most two internal pairs have no child containing both tokens. The join is a cut or lies inside one token. Add their types and the two lists of additional types to a dictionary. Every root pair is covered. Either charge it at the representative join or follow a counterpart into a child representative. This descent ends before a terminal, which contains no internal pair. The dictionary size gives the bound.

== Application to the suffix

In isolation the binary codes spelling $P$ decode by $r=9+t$ such rounds. Use eight single-pair scans on different symbols, the 16 definitions in one round, then $t$ level rounds. This follows from the absence of crossings at the code ends in Sections 12 to 14. The intervening prefix steps are unnecessary in isolation.

#pagebreak()
The grammar cost for a suffix is at most twice the original by the path argument of Section 15. In a nonempty working word every symbol type except possibly the last is a left coordinate of some pair. Therefore
$ (24 K W^2-1)/(2(2+12r)) <= g(V) <= 2^56 d^3 K W^2 log N. $
Here $r<=9+5(64d^2+2)$. We have $16384d^2<=log N<16384(d+1)^2$ and
$ (96^2/3) 12^d <= K W^2 <= (4 times 96^2/9) 12^d $
by the odd and even cases. It follows that
#highlight[
$ log g(V)=d log 12 + O(log d) = Theta(sqrt(log N)). $
The same first equality holds for $log g(P)$, directly from its alphabet and Section 10.
]

== Comparison of exponents

Fix any constant $C>0$. The exponent of the benchmark function
$ exp(C sqrt(ln(2N) ln(2g(V)))) $
is $Theta((ln N)^(3/4))$ on these strings. The natural log of the right side of (3) is $Theta((ln N)^(1/2))$. These scales differ. If the benchmark is for output size, subtracting $ln g(V)$ in its exponent leaves the same gap. This is a comparison of functions, independent of whether such a benchmark is valid generally. Section 18 determines the actual exponent on the examples.

= 17. Full scans with a fixed budget

For a nonempty length-$N$ word write $H=1+ceil(log N)$. Allow steps on pairs occurring once. Let $b_*$ be the fewest steps of any full left-scan schedule to reach a single token. We now show that the *same* binary examples give a large gap for byte-pair encoding, or BPE.

*Lemma 4.* Every such word of minimum size $g$ has $b_*<=2^14 g H^2$.

At current length $M>1$, if at least half the $M-1$ adjacent pairs have equal symbols, take a round of all present self-pairs $X X$, once per type. Do not use any output as an input within the round. A run of length $k$ gives $floor(k/2)>=(k-1)/2$ replacements, removing at least $(M-1)/4$ positions in total.

#pagebreak()
Otherwise take a round of pairs from one class of symbols to a disjoint class as in Section 16. A fair independent bipartition places each unequal pair in the desired orientation with probability $1/4$ \[5, Lemma 4\]. Some partition thus removes at least $(M-1)/8$ positions. Take one. Both kinds of rounds act simultaneously. At most $T=8H$ rounds suffice since the excess over one falls by a factor at most $7/8$ each time and $(7/8)^8<1/2$.

== Covering cuts that differ

Again compare an actual child $A$ with its representative $C$ as in Section 16. Isolation at two surviving cuts also holds for self-pairs. Since neither end has been crossed, each left scan makes the same choices between them as in isolation. In each round record the common cuts that survive in $A$ and disappear in $C$. These cuts in $A$ can be covered by at most two intervals of identical round-start symbols, including endpoints and allowing a point interval.

Indeed take the extreme recorded cuts if any. Their intervening sequences at round start agree. In a split round only the extremes can be recorded. In a self round every internal unequal-symbol seam survives in both copies. If none exists the interval is constant. Otherwise use the intervals from the two extremes to the nearest such seams on their respective sides. Between the first and last such seams no loss is possible by isolation after the round. One seam suffices if it is both first and last.

Every pre-round pair internal to $A$ without a counterpart at the identical three cuts in $C$ has a cut recorded at some earlier round. We count *all moves over all rounds* using types of such pairs.

== Accounting for one homogeneous interval

Fix a covering interval $I$. Across the rounds from its selection onwards, at most $8T$ moves have a pre-round occurrence with any of its three cuts in $I$. A point touches at most three triples per round. For a nontrivial interval at most four triples per round meet $I$ without lying wholly inside, by consecutiveness of the cuts in $I$.

The wholly internal tokens start as a constant core. Keep a constant prefix as core, possibly empty, followed by a suffix. An exterior match deletes material at an end. A split round cannot merge two core tokens. A self round on the core replaces the wholly core-internal matches by a new constant core, leaving at most one old token on its right. This remains true if the first token pairs with an exterior one. If no wholly core-internal pair is made, keep the surviving core.

#pagebreak()
A match across the core-suffix join uses one suffix token and returns one. Each suffix-internal match shortens the suffix by one. Since the suffix gains at most one token in any round, at most $T$ actual suffix-internal matches occur. At most $T$ cross the join, and at most $T$ moves use core-internal pairs, one type per round.

An occurrence of a chosen unequal pair is always selected. An unselected $X X$ shares a token with a selected $X X$ by maximality within the run. If its three cuts lie in $I$, that selected pair meets $I$ too, since it shares two cuts. Count all noncontained triples meeting $I$ whether or not selected. This proves the $8T$ bound, including for occurrences followed into representatives.

At a binary join at most $2T$ moves use occurrences internal to the parent but to neither child. For the two child comparisons add at most $2 times 2T times 8T$ moves by the covers. Follow a pre-round occurrence of each chosen type from the root to a charge or into a child representative as before. With at most $g$ joins the number of steps is at most
$ g(2T+32T^2) <= 2^14 g H^2. $
Length one needs no steps. This proves Lemma 4.

== Greedy moves and residual length

Continue any greedy schedule to one token. Stop it provisionally the first time its chosen score has maximum at most one. The prefix is an ordinary Re-Pair run of cost $R=2u+M$. At this point every disjoint count is at most one. The property persists since a single replacement creates just one fresh token and no new pair of old symbols. Thus even when scores switch, reaching one takes
$ u+M-1 >= (R-1)/2 $
steps in total.

On the strings of Theorem 1 this exceeds $b_*$ by a factor $2^(Omega(sqrt(log N)))$. At budget $k=2^14 g(V) H^2$ a comparator reaches one. Greedy still leaves at least $1+(R-1)/2-k$ tokens, since each further move removes at least one. This is at least $g(V) 2^(Omega(sqrt(log N)))$ for sufficiently large $N$. The budget depends on the family. The assertion concerns remaining length and steps to one token, separately from the fraction of achievable savings \[6\].

#pagebreak()
= 18. Counting the remaining rules

The lower proof counts just one part of the computation. In fact, on this family every allowed run satisfies
$ log(R(V)/g(V)) = d log(2/sqrt(3))+O(log d). $
Thus the gap in Section 16 cannot be closed by counting more of the greedy steps on these particular inputs.

*Lemma 5.* Partition an input of length $N$ into intervals. Give each interval an activation time before the run or just after a whole scan. Both ends must be token cuts then, and the current tokens between them must form a power $U^k$, $k>=1$, of a nonempty token word. Let $P_0$ sum the specified base lengths $abs(U)$, once per interval. Let $Q$ bound the number of moves making any match in an interval before its activation, including the move ending at that activation. For $H_0=1+floor(log N)$,
$ R <= 2Q+100 H_0 P_0. $

*Proof.* Let $v$ be the largest raw count just before a move. This maximum cannot increase. No old pair gains an adjacency and any new pair has raw count at most the number of new symbols, by charging a designated coordinate. Every move makes at least $v/2$ matches under either score by the run calculation in Section 17.

Group moves by $F/2<v<=F$ for powers of two $F>=2$. There are at most $H_0$ such epochs. At any starting time within one epoch take the tokens then as base letters. Until its end each move joins at a fixed ordered base pair, namely the last and first letters of its two inputs expanded to the base. A move consumes more than $F/4$ distinct seams of this type. No seam can be consumed twice, and each type has at most $F$ seams at the chosen start. Thus at most three moves split at any one type.

== A periodic part of each interval

At activation mark the whole interval as a core with a two-sided periodic background of period $p=abs(U)$. The core will remain a contiguous factor of its current background and can only shrink in original coordinates. Retire empty cores. Other activated tokens are free. No match crosses into an interval still awaiting activation since both its ends must survive until then. A match crossing from a core to its outside creates a free token, also when joining two cores. At most two matches per move cross ends of any one core.

#pagebreak()
For a constant background use period one. At a self step on its symbol keep only the wholly internal matches as the new core. Its length is at most halved, and at most one unmatched internal token becomes free. At other steps retain the core after trimming crossings. At most $H_0$ period-one self steps are possible per core, including any last one emptying it.

On a nonconstant background replace all copies of an unequal pair, or pair from the left in each finite run for a self-pair. Let $a$ count matches per period by starting position modulo $p$. The output has period $p-a$, by translation through one old period. If $a=0$, no wholly internal match occurs. Just trim crossings.

If $a>=1$, discarding at most $8a$ whole internal outputs or survivors to the free part suffices to retain a factor of the new background. For unequal pairs only outputs or surviving single tokens covering an old end position might differ, at most two. For a self-pair $X X$ discard the internal outputs supported in the $X$-runs touching either end, without duplication. Each such run has length at most $2a+1$ since it lies in a finite cyclic run contributing at most $a$ disjoint matches per period. This discards at most $4a+2<=8a$. The remaining tokens are consecutive in the new background. The sum of $a$ over all nonconstant updates is at most $P_0$ by the decreases of period.

== Crossings and charges

For one core in an epoch take the later of activation and epoch start as base, ignoring portions with no core. The then core of period $p$ has at most $p$ internal pair types. Each subsequent crossing of a core end during the epoch splits either inside this base core or at one of its two ends, since one token is still inside the core. Each of the two original end cuts can be consumed just once. Thus at most $3p+2$ moves make such crossings, at most two per move. The total number of crossing matches $C$ is at most $10 H_0 P_0$.

The number $D$ of discarded or unmatched tokens made free is at most $8P_0+H_0 P_0$. If $J$ matches join two free tokens, the final free count is $C+D-J$ minus the crossings that consumed a free token. Thus $J$ and the final free count are at most $19 H_0 P_0$ each. Each move outside $Q$ has a crossing, period decrease, period-one self step or free-free match. This counts at most $31 H_0 P_0$ moves. At termination a core of period $p>=2$ has at most $p+1$ tokens or two disjoint copies of a pair one period apart would remain. A constant core has at most three. The total cost is at most $2Q+84 H_0 P_0$.

#pagebreak()
== The actual output on the binary examples

Set $L=K W 2^d$. The following pieces partition the entire input. Apply Lemma 5 to them at different times. Each interval is measured in original bit positions. Its ends are intact at activation because the defining scans have not crossed the indicated pieces and earlier cleanup cannot reach them.

- Activate any initial zeroes and each of the 16 calibration blocks after the first 24 prescribed moves. They are powers with base lengths one and at most $4096+6$, respectively.
- At completion of level $j$, activate the $6N_(j+1)$ blocks of its list. Each is a power of a two-token word consisting of a separator and a newly made label. There were $N_(j+1)$ prescribed moves at that level.
- Activate each guarded record of batch $h$ at the completion of that batch. Every repetition is identical because the guards have stayed intact. An individual record now has period three including guards. A path record has one token per site, also at sites with a pure tile omitted, plus the connectors and two guards. Its period is at most $K+2$. The batch takes $(K+1)W + K W m_h (2p-1)$ prescribed steps.

All other moves take place in already activated pieces by the separation proofs. Thus the prescribed counts suffice for $Q$. We have $sigma<=g(P)<=2^36 d^3 L$ by $W<=192 times 2^d$, and $m_h p<=48 times 2^d$ since $m_h<=96 times 2^(d-1-h)$. Using the record counts of Section 9 and $sum_(j=1)^t N_j<=120 sigma$ gives
$ P_0+Q &<= 25+16(4096+6)+1560 sigma + sum_(h=0)^(d-1) Delta_h, \
 Delta_h &= 180 K W m_h + 96(2d+4)(K+2) W m_h p \
 &quad + (K+1)W + K W m_h (2p-1) <= 2^16 d L. $
Here $p=2^h$ in each summand. We used $K+2<=2K$ and $2d+4<=3d$. Summing the per-stage bounds gives $sum_(h=0)^(d-1) Delta_h<=2^16 d^2 L$. Therefore $P_0+Q<=2^50 d^3 L$. As $H_0<=2^16 d^2$, Lemma 5 and Section 10 give
$ 96L <= R(V) <= 2^73 d^5 L. $
Now $log L=d log(8sqrt(3))+O(1)$. Subtracting the grammar estimate of Section 16 proves the claimed formula. Equivalently,
#highlight[
$ log(R(V)/g(V))=(log(2/sqrt(3)))/128 sqrt(log N)+O(log log N). $
]
This determines the leading exponent on the example. The general upper question remains separate.

#pagebreak()
= 19. Scope and finite checks

The $Omega(log n \/ log log n)$ lower bound reported by Kozma and Voderholzer \[4, p. 3\] is the one from \[1, 2\]. Section 2 isolates a limit on that proof strategy. The larger lower bound here uses many stages of crossings. A rule becomes unavoidable because of the number of occurrences in the input records, even though those records share most of the same text.

The example requires very large lengths. Its guarantee applies to the stated digram algorithm on one string. It does not address the variant that extends repeated substrings before substitution, or the behavior of a learned vocabulary on new data.

The proofs do not depend on computer experiments. The accompanying programs check the following finite cases.

- The degree arithmetic for $4<=d<=100$ and 768 path bodies at $d=4$, $K=256$, $W=576$.
- All representative bodies in a reduced system with $K=6$, $W=36$, final degree six and three choices per list. Across the four stages the largest internal rival counts divided by $F$ were $0$, $0$, $0.803255$ and $0.669379$, rounded to six places.
- The 24 formal orders for the last four little codes, three direct binary preparations on approximately 125,000 bits each and five separate finite alphabet expansions.
- The one-letter test with $B=4096$, $T_0=2000$, $b=5 thin 384 thin 014$ and $E=538 thin 401 thin 500$. Exact scans on a compressed representation of $264 thin 747 thin 098 thin 176 thin 014$ bits keep both original junction cuts through termination under raw, disjoint and alternating scoring. With the tested tie rule all 20 definitions are complete after 513, 497 and 513 steps respectively.
- Shrinkage of the comparison rounds on all 1,022 nonempty binary strings of length at most nine.

= References

#refs(items)

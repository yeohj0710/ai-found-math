#import "style.typ": *
#import "figures.typ": spanview, triple
#import "references.typ": bib
#let title = "Long factors and the approximation ratio of Re-Pair"
#show: article.with("en", title, [Re-Pair and the smallest grammar])
#opening([Long factors and the \ approximation ratio of Re-Pair], [GRAMMAR COMPRESSION])

On a word of length $n$, the size of a Re-Pair grammar divided by the minimum grammar size is at most $2^(O(sqrt(log n log log n)))$ as $n$ grows. This rules out a loss of $n^c$ along an unbounded sequence of lengths for any fixed $c>0$. The exponent scale exceeds that of the lower bound in \[5, Paper 2, Theorem 1\] by a factor of $sqrt(log log n)$.

= 1. Result

For a nonempty word of length $n$ over any finite alphabet, let $g$ be the smallest size of a grammar spelling it. There is one definition per variable, with no dependency cycles. The size is the sum of the lengths of the right-hand sides, including that of the designated start. Terminals can appear directly. All logarithms are binary and $H=1+ceil(log n)$.

Initially the tokens are the letters of the word. A pair is an ordered pair of adjacent tokens. Its raw count includes overlapping occurrences. Its disjoint count is the maximum number of pairwise disjoint occurrences. Write $f$ for the largest disjoint count, zero for a one-token sequence.

While $f >= 2$, select any pair of raw count at least $f$. In a scan from the left, take each available match, skipping its two tokens, and replace all matches by copies of a single fresh label with that pair as its definition. At $f <= 1$ one may stop or continue making such moves up to a single token. Write $R$ for twice the number of scans plus the length of the remaining list.

#statement[
#label[Theorem.] Uniformly over words, alphabets and allowed choices,
$ frac(R,g) <= 2^(O(sqrt(H log(2H)))). $
In particular the approximation ratio is $n^(o(1))$. This includes maximizing either the disjoint or the raw count, switching between those conventions arbitrarily and resolving ties arbitrarily. For full greedy byte pair encoding (BPE) on one word under the same scan rule, let $u$ count all scans that introduce a rule, not the replacements inside them. Then $(2u+1)\/g$ obeys the displayed bound. Reversing the word, every ordered pair and every grammar right-hand side gives the same result for a fixed right scan. Scan directions may not be mixed. The same bound holds for replacing a substring of maximum disjoint count as specified in Section 10.
]

The proof needs no external results. We use two scales of frequency. On a small scale a long token has a rigid tree of internal boundaries. On a larger scale, if two copies lose agreement along a stretch with many surviving boundaries, some boundary in one copy must persist for the rest of that larger scale. The rigid trees let us use this persistent boundary for many copies at once. We pass between larger scales by bounding the number of distinct long factors in the word of maximal runs. This lets the positions used to compare copies change from block to block.

#pagebreak()

== Earlier bounds and scope

Re-Pair is due to Larsson and Moffat \[1\]. Charikar et al. \[2, Sections VI.D and VI.G, Theorem 9\] obtained $O((n \/ log n)^(2\/3))$ for the rule choosing a longest substring of maximum disjoint frequency across all right-hand sides. Section 10 permits any maximizing length on the current word. Earlier lower bounds include the binary $Omega(log n \/ log log n)$ result of Bannai et al. \[3\].

The comparison closest to the present question is the public study \[5\]. Paper 4 there gives $O(n^(1\/3) (1+log n)^3)$ with disjoint counting and $O(n^(1\/3) (1+log n)^4)$ with overlaps. Paper 2, Theorem 1 gives binary words of every sufficiently large length $n$ forcing a ratio of $2^(Omega(sqrt(log n)))$ even with changes of counting convention. The proof uses neither. Whether the extra factor $sqrt(log log n)$ is necessary is open.

We use the surviving-cut idea of \[4, 5\] and give the substring simulation of \[5\] in Section 10. The counting in Sections 3 to 8 is new. Savings under a fixed merge budget \[6\] are another objective.

= 2. Cuts and counts

Cuts are the positions between input letters, including the two ends. A cut survives when no token crosses it. Time counts completed scans. A token is identified by its interval and label. Cuts never return. Two actual token occurrences in the same run, even at different times, are disjoint or one is a tree node of the other. Indeed a later scan only unites whole current tokens. At any starting time take the tokens as base letters. Every subsequent token has a fixed expansion and binary tree over these letters, including the times of its internal nodes. Indeed the scan creating a label fixes both children and their order.

Between two surviving cuts the history agrees with applying the same list of substitutions there in isolation. No match crossed either end, so each scan reached the first token free to match it. Consequently, in copies of a common base sequence, two aligned cuts surviving in both copies force equality of their histories, labels and cuts between them. We call this replay. It also holds for copies of the same input substring, possibly overlapping. We use the word seam for a cut between consecutive base letters. A match of two tokens removes the seam at their split. All matches of one scan have the same ordered base pair at that seam.

Write $f_i$ for $f$ after $i$ scans. On a run of $t$ identical labels the self-pair has raw count $t-1$ and the scan takes $floor( t\/2)$ matches. For unequal labels all occurrences are disjoint. Thus a scan from time $i$ takes between $f_i\/2$ and $f_i$ matches, exactly $f_i$ when its labels are different. The $f_i$ do not increase. Old labels acquire no new adjacencies to one another, and a new pair has raw count bounded by the number of new tokens, by fixing one coordinate.

If a pair has raw count at most $d$, none of its cuts can disappear in subsequent scans each taking more than $d$ matches. The projected splits of one such scan would require more than $d$ different occurrences. While a cut survives the raw count of the current pair there cannot increase, by the same projection. A label with at most $d$ remaining copies cannot be used in these scans either.

Fix an observation time $j$ no later than the first $f <= 1$. A mark is a cut at $j$ with unequal neighbors. If a stretch consists of copies of one token at some time before or at $j$, the tokens wholly inside it at $j$ have at most $H$ unequal adjacencies. In fact they have a constant prefix followed by at most $floor(log n)$ other tokens. A scan may remove material at either end of the stretch. Internally, operations involving the suffix do not increase its length. Only doubling the constant prefix with at least one wholly internal prefix match can add a leftover to the suffix. Then the new prefix length is at most half the old one. An empty prefix stays empty. This proves the assertion.

#pagebreak()

= 3. Short ranges of frequencies

An epoch is a consecutive segment of scans with pre-scan maxima $f_i$ in $lr((3U\/4,U])$. Use the epoch-start tokens as base letters, with unit lengths in these coordinates. The end time is $h$. Each label born in this epoch has at most $U$ copies at birth. Any use as an operand takes more than $3U\/4$ copies, also for a self-pair since each match then takes two copies. Consequently each fresh label has at most one consuming scan in the epoch.

Temporarily omit doublings of labels born in the epoch. Their results have at most $U\/2$ copies and are inert, and their operands have no other use after doubling. Omitting the scans therefore has no effect on the remaining matches. More explicitly, each omitted result stands for two tokens untouched by every later retained scan, which cannot create adjacencies of old tokens across them. No later scan can use the omitted result or either restored token type. The resulting list will be called the intermediate list, with intermediate tokens and cuts. It is obtained by a common list of substitutions, so replay applies. To recover the list at $h$, perform the omitted doublings. They involve different types and do not affect one another's matches.

In a common intermediate interval with surviving intermediate ends, the cuts and adjacent labels at $h$ strictly inside the interval are determined by the intermediate list and two bits, indicating whether the two ends are crossed in these doublings. A crossing uses exactly the endpoint token and a copy of its own label outside. Delete any such endpoint tokens and scan the remainder internally. If the interval has one token there is no strict interior intermediate cut to consider.

#statement[
#label[Lemma 1 (trees in an epoch).] In the intermediate history a fixed ordered type of unequal base seam is split by at most one scan. Two nodes of the intermediate trees, in aligned coordinates and containing the same unequal seam strictly inside, lie one inside the other. The smaller is a subtree of the larger at these offsets, with identical labels if the intervals agree.
]

#label[Proof.] Each retained scan with unequal base split takes more than $3U\/4$ matches. Indeed the only self-pairs retained are pairs of identical base letters. There are at most $U$ occurrences of the unequal base type, and two scans would use disjoint sets of occurrences. At the given seam in the two copies the same scan must therefore have formed the same node, with the same offsets. From this new label there is at most one next parent and only one role in it, since fresh doublings were omitted. Following this unique path proves the assertion. $square.stroked.small$

A nonconstant intermediate node is born in a scan on different labels, so it has more than $3U\/4$ disjoint occurrences at birth. It contains no four equal consecutive base letters, which would supply two disjoint base self-pairs per occurrence. A constant intermediate node has length at most three by the same argument for lengths above two. At $h$ any node has no six consecutive equal base letters, since a scan takes more than $3U\/8$ matches.

#pagebreak()

== Endpoints of a common path

If two aligned copies retain intermediate cuts on both sides of a fixed center, we can control their common paths as follows. Use a common interval $[l,r]$ at epoch start. In a collection of copies take $a$ the largest first intermediate cut in this interval and $d$ the smallest last one, assuming $a<d$. In each copy take the last intermediate cut at or before $a$. There are at most four choices. Indeed if $a=l$ there is just one. Otherwise some intermediate token $P$ starts before $l$ and ends at $a$. A token starting at the chosen cut $v<a$ and crossing $a$ overlaps $P$ without containment. By Lemma 1 the overlap is constant, hence $a-v <= 3$. Likewise the first cut at or after $d$ has at most four choices. The same argument for either side alone works if the chosen extremal cut itself is an endpoint in some copies. Thus at most $4^2$ intermediate paths, specified by endpoints, and two more bits suffice to know all cuts and pairs at $h$ strictly between $a,d$.

= 4. Comparing paths inside one long token

Here and below ordering the endpoints of a token specifies the base letters between those cuts. The left and right versions of the following comparison both use scans from the left.

#statement[
#label[Lemma 2 (path comparison).] Work in $[l,r]$ as above. From one side, let the first intermediate cuts of two copies $A,B$ be $p,q$, with $p$ no farther in than $q$. Let $z$ be a common intermediate cut farther in than $q$. Suppose a third copy has an intermediate token $P$ starting outside that side of the interval and covering everything up to $z$, possibly ending there. If $q$ is at least four base letters in, the number of intermediate tokens of $B$ between $q,z$ is at most three times the number of intermediate tokens of $A$ meeting that stretch in positive length.
]

#label[Proof.] The token of $B$ projecting in from outside and ending at $q$ (starting there for the right version) is denoted by $Q$. Both $Q$ and $P$ contain an unequal seam in their overlap. Thus $Q$ is a proper subtree of $P$ by Lemma 1. Talk about subtrees in the coordinates of this one $P$.

Let $x$ be the first cut common to $A,B$ from $q$ towards $z$, including $q$ itself. From $x$ to $z$ the tokens agree by replay, so suppose $x !=  q$. Let $I$ be the stretch between $q,x$, and write its endpoints in ordinary left-to-right order as $u<v$. Every intermediate token of $B$ meeting $I$ in positive length lies in $I$. All such tokens of $A$ lie between $p$ and $x$, within $P$. Any nonconstant node there is a subtree of $P$ by Lemma 1. In particular no such node in $A$ can cross $q$, since it would contain $Q$ and reach outside the common interval.

We show that every merge of $B$ within $I$ is a node of $P$. Until the earliest exception, all nodes of $P$ contained in $I$ whose scans have passed have been built in $B$. To see this, induct on the scans. The two children have been built, and no compatible merge could have taken them earlier, since in $P$ their parent is formed only now. A self-match skipped because of a neighbor would require a conflicting match at the same scan, also an exception. The ends of $I$ survive in $B$.

#pagebreak()

== A constant stretch within a nonconstant token

We need two facts about a base letter $a_0$. If its doubling is selected in the epoch, every maximal stretch of two or three copies of $a_0$ inside $P$ contains one of these matched pairs as a subtree. Otherwise each of the more than $3U\/4$ disjoint occurrences of $P$ at birth supplies an extra disjoint base pair, disjoint from all the more than $3U\/8$ actual matches. No actual match can partly cross an endpoint of such a $P$, and inside it a match would be a node of its tree. The total exceeds $U$. Similarly, if a triple of this letter is built, each such triple inside $P$ must be that node. Count one disjoint base pair from each built triple and one from each copy of $P$ if it lacks the indicated triple node. A built triple meeting that stretch cannot partly cross the boundary of $P$, by the nesting of actual token occurrences. Inside $P$ it must use those very three letters, since a run has length at most three. These arguments also apply when the scan in question follows the birth of $P$, since earlier tokens cannot be split.

It follows that the earliest exception can only be a doubling on two letters of a triple for which $P$ paired the other two. Write the exceptional pair as the interval $[i,i+2]$, counting base letters from their left cut. It cannot grow later in an intermediate node inside $P$: any nonconstant continuation or a triple would have to be a subtree of $P$.

== The three possible exceptions

First dispose of $i=u$ when $u=x$ is the common left end. Here $A$ must take the same pair. Its first letter cannot have been absorbed to the left. An earlier absorption of the second to the right would be nonconstant, as the base doubling has not yet occurred. It would be a node of $P$ starting at $x+1$, contained in $I$ because it cannot cross $q$. Hence $B$ would also have made it. Both copies therefore take the pair and keep it as an intermediate token. The common cut $x+2$ contradicts the definition of $x$ from the right.

If $P$ paired the first two of the triple and $B$ the last two, the first letter cannot be outside $I$. That would put $i=u$, and the only remaining case $u=q$ would have a pair in $P$ crossing the edge of its long subtree $Q$. To skip that first letter in $B$ it had to be absorbed earlier. A fourth equal letter immediately before the triple is impossible within $P$, and no match crosses $u$ in $B$. The earlier absorption would conflict with the pair in $P$, contrary to earliest exception.

If $P$ paired the last two and $B$ the first two, $P$ had already absorbed the first letter to the left. Again no fourth letter could account for the alignment, and no match crosses the left endpoint of $P$. The first parent of that letter has an unequal split at $i$ and ends at $i+1$. If it lies inside $I$ it was already built in $B$. Otherwise it starts before $u$. Neither copy can make this parent: when $u=x$ that cut survives in both, and when $u=q$ the parent contains $Q$, so reaches outside the common interval and past $p$. By uniqueness at the unequal split, $i$ then survives in both copies. This contradicts the choice of $x$, since $i=x$ was already handled if $x=u$.

This proves the claim about $B$. So $B$ builds every subtree of $P$ contained in $I$. Each nonconstant intermediate token of $A$ meeting $I$ is one such subtree and has no interior cut of $B$. Each constant one covers at most three base letters. Counting pieces of $B$ in these tokens, and then the common suffix or prefix to $z$, gives the bound. $square.stroked.small$

#pagebreak()

= 5. A cut that must stay

Restrict the sequence to the scans up to observation $j$. Put each scan into a dyadic bin $lr((2^(i-1),2^i])$ according to its pre-scan maximum $f$, with $1 <=  i <=  H$. Divide each bin geometrically in three, splitting at ratios $2^(1\/3)$. Each nonempty part is an epoch of the preceding kind, since $2^(-1\/3)>3\/4$. In descending order, group the dyadic bins into blocks of $b$ bins for an integer $b >= 1$, with possibly a shorter last block. Empty ranges of bins are set aside. Thus a block has at most $3b$ epochs, and throughout its pre-scan maxima are in $lr((T,2^b T])$, where $T$ is the lower endpoint of its lowest bin.

All scans in this block make more than $T\/2$ matches. At the end $h$ of an epoch within the block call an interior cut *protected* if its current pair has raw count less than $T\/2$ in the full token sequence. Such a cut survives to the end of the block. A common protected cut, once found for a class of copies, stays common that long.

#statement[
#label[Lemma 3.] At epoch start let two copies $A,B$ of an interval be aligned with both ends surviving. Consider any consecutive set of cut positions in the interval. Suppose that in $A$ the set contains at least
$ K=100(H+1)2^b $
marks, i.e. cuts at time $j >=  h$ between different tokens. If no cut in the set survives in both copies at $h$, it contains a protected cut of at least one of the copies at $h$.
]

#label[Proof.] All these marked cuts have disappeared in $B$ during this epoch. At every earlier time in the epoch the ones still present in $B$ form an interval in their ordered list, by replay with $A$. Divide the pre-scan maxima of the epoch into bins of width $T\/8$, using the at most $8 dot  2^b$ bins of this width in $lr((0,2^b T])$, open at the left. The steps in one nonempty bin form a phase. A phase removes at most two consecutive pieces from the list. Some piece therefore contains more than $2H+4$ marks.

Let $p<q$ be its extreme marks, and use the tokens at the start of the phase as the new base letters just for this proof. Both copies agree between $p,q$ at phase start. Write $S$ for the maximum at that time. Every pair selected during this phase has raw count at least $S-T\/8$, and every unequal base seam type occurs at most $S$ times. Assume there is no protected cut of either copy in the specified set.

== The earliest difference

There is an interior mark $y$ with neither $[p,y]$ nor $[y,q]$ constant at phase start. Otherwise the marks are covered by a constant prefix and suffix with marked ends, each containing at most $H+2$ marks by Section 2. Let $[u,v]$ be the maximal constant run through $y$ if $y$ is between equal base letters. In that case $p<u<y<v<q$. If the seam at $y$ is unequal put $u=v=y$. Consider all base cuts from $u$ to $v$, inclusive.

#pagebreak()

Take the earliest scan in the phase after which any of these cuts has different status in the copies. Such a scan exists because of $y$. Let $c$ be one such cut. Write $P$ for the base expansion of the match removing $c$ in the copy that loses it. This expansion cannot be constant. For an unequal base seam at $c$ this is immediate. Otherwise a constant match there must be inside the run $[u,v]$. Just before the scan the two copies agree on the status of every cut of that run including its ends. Every token wholly within it is determined by consecutive surviving cuts and replay. A token spelling only that base letter cannot extend across the unequal seams at its ends. Hence all pure operands for the scan in the run are identical in the two copies, and even a self-pair starts its matching there in exactly the same way. This contradicts the difference at $c$.

== Counting undesignated seams

We give the counting detail used below. At an instant of the phase fix a current token label and an internal offset where its phase-base expansion has an unequal seam. Designate that seam in every current occurrence of this label. Suppose this designates at least $S-T\/8$ seams. If another occurrence of the seam, at $e$, is not so designated, then either it is still a cut, with current pair of raw count at most $T\/8$, or it is inside a token with at most $T\/8$ remaining copies. Indeed in the first case every occurrence of the current pair projects to an undesignated seam. In the second case every occurrence of that token at this offset does so. These projections are injective, and there are at most $T\/8$ undesignated seams. Thus the cut or the token is fixed for the rest of the block. If $e$ and a still surviving cut $c$ are both strictly between $p,q$, a protected cut at $h$ results between $e$ and $c$, inclusively. In the token case take its end toward $c$, which cannot pass $c$. Its frequency bound holds also for the pair there.

If the scan makes at least $S-T\/8$ actual matches, choose an unequal seam $e$ inside $P$ strictly between $p,q$. Use $c$ itself if unequal, otherwise use a bounding seam of the constant run reached by $P$. Designate this seam in every new token just after the scan. The other copy retains $c$, so its corresponding seam cannot be designated, as the designated token would cross $c$. The preceding count is a contradiction. This deals with every scan except possibly a self-pair.

== A self-pair with too few matches

For that case write $P=Z Z$ in token notation. The token $Z$ is nonconstant over the phase base and was born in this phase. Just before the scan there are at most $S$ copies of $Z$ and at least $S-T\/8$ raw $Z Z$ occurrences. Thus there are at most $T\/8$ runs of $Z$. Each boundary between a $Z$-run and another token type has a pair of raw count at most $T\/8$, and remains protected. If $A$ has the raw pair $Z Z$ at $c$, this run must cover $[p,q]$, since any edge strictly inside would give a protected cut. Both $p,q$ are surviving cuts of $A$, so the uniform bound of Section 2 contradicts the number of marks.

It remains that $B$ takes the match while $A$ does not even have the raw pair at $c$. If the base seam at $c$ is unequal, all raw $Z Z$ occurrences project to distinct occurrences of that type. Every occurrence of the different current pair at $c$ in $A$ projects outside them, so its raw count is at most $T\/8$. This freezes $c$. If the seam at $c$ is equal, one of the two indicated $Z$ tokens is missing in $A$ just before the scan. On that side of $c$ the missing $Z$ in the alignment extends across an unequal seam strictly inside $(p,q)$, since $Z$ is nonconstant and $c$ is inside $[u,v]$. Designate that offset in every current $Z$. There are at least $S-T\/8$ of them. In $A$ the aligned seam is undesignated and $c$ still survives. The same counting detail gives a protected cut. This finishes the proof. $square.stroked.small$

#pagebreak()

== Density of protected cuts

We need a density version when one copy has been covered by a single intermediate token.

#statement[
#label[Lemma 4 (many protected cuts).] Use the same aligned interval and epoch. Suppose a nonconstant intermediate token $P$ of $B$ covers a stretch. In an interval of cut positions strictly inside this stretch suppose $A$ has $t >= 100K$ cuts at $h$, whether marked or not. At least $t\/24$ of these cuts are protected. If $j$ is the end of the block, strictly between the extreme protected cuts there are at least $t\/100$ marks of $A$ at $j$.
]

#label[Proof.] Inside $P$ no four consecutive epoch-base letters agree. No unequal epoch-base seam type occurs twice, since the more than $3U\/4$ disjoint occurrences of $P$ at birth would then supply more than $U$ copies of that type. Thus no four consecutive identical tokens with the same expansion over the epoch base can fit inside the stretch, at any later time in either copy. This assertion about spellings also applies at any time in the epoch once the indicated tokens exist.

Order the $t$ cuts. As in Lemma 3 their losses in $B$ occupy at most $16 dot 2^b$ pieces, each lost in a single phase. Within each piece take consecutive disjoint groups of twelve cuts, leaving fewer than twelve unused there. Each group gives a protected cut in $A$ between its extremes $p,q$ inclusively. Indeed apply the single-phase argument of Lemma 3. The fifth cut is an interior $y$ with at least four whole phase-base tokens on each side within $[p,q]$, so neither side is constant. That argument only needs $p,q,y$ to survive in $A$ through $h$, except for the uniform-run contradiction in the case of a self-pair. Here if a run of copies of $Z$ covers $[p,q]$ in $A$ just before the scan, it contains at least eleven whole such copies there, since all twelve cuts survive. This contradicts the spelling constraint above. No cut of $B$ survives in the group at $h$.

We have obtained at least $t\/12-16 dot 2^b >= t\/24$ distinct protected cuts. They survive to $j$. The interval between their extremes contains at least $t\/24-1$ whole tokens at $j$, and a run of these has length at most three. Thus at least $(t\/24-1)\/3-1 >= t\/100$ marks lie strictly between those extremes. $square.stroked.small$

== A finite example for Lemma 2

#triple()
#note[Each box represents one token, labeled here by its expansion. The three rows show aligned occurrences after ten legal scans. In $B$ the first 6 is already in the token 123456 when the rule for 66 is applied. In $A$ the scan takes the first two sixes. The cut before 7 is common to $A$ and $B$. In $P$ even that cut has disappeared.]

To reproduce this example, take 80 copies of 01234566678, one each of the strings in rows $B$ and $A$, two copies of 0123456667, one of 012345666, two of 0123456 and one each of 12345, 1234, 123 and 12. Append a different private letter after every copy and concatenate. Grow 12 to 123456 one letter at a time, prepend 0, make 66, then append 66, 7 and 8 to 0123456 in succession. The disjoint maxima are 90, 89, 88, 87, 86, 85, 85, 83, 82 and 80. This is an illustration only.

#pagebreak()

= 6. Keeping a fraction of the marks

For this section let $s,j$ be the start and end of a single block. Time $h$ still denotes the end of an epoch in it. In Sections 6 to 8 the observation at the end $j$ of the block is fixed. Set
$ B_0=10^6(b+1)K. $
Fix copies of a word in the tokens at $s$. Align them and specify a central position $x$ in common coordinates. It can be any input cut in this word and need not survive. Alternatively $x$ may be one endpoint known to survive in every copy through $j$. In that case we work on the other side only and keep $x$ as the endpoint on the inactive side.

On each active side assume every copy has at least $M >= B_0$ marks at $j$ on that side of $x$ in the word. Count the outer endpoint if marked, and exclude $x$. The lower bound $M$ may be different on the two sides but is fixed over the copies.

#statement[
#label[Lemma 5.] There is a partition into at most $(1+600b)^2$ classes. Each has common surviving cuts at $j$ bracketing $x$ in the word. On each active side there are at least $M\/5000$ marks at $j$ strictly between that side's cut and $x$ in every copy.
]

#label[Proof.] At each epoch start each group has two common surviving cuts $l,r$ bracketing $x$, initially the word ends. We may fix a side by choosing a common protected cut, keeping it to the block end. An inactive side is already fixed. On each unfixed side we will either fix the side with the required guarantee, or lose at most $1001K$ marks, counting all marks strictly outside the new interval. Thus each unfixed side still has at least $M-3b(1001K)>0.99M$ marks.

Compute both side refinements on the old group and take their joint partition. A fixed side keeps its cut. For an unfixed left side let $a$ be the largest first intermediate cut in $[l,r]$. It is strictly before $x$ since the marks survive. The smallest last intermediate cut $d$ is beyond $x$, or at $x$ for an inactive right side.

#step("1", [Long paths in the overhanging token])

First select copies with at least $M\/2$ intermediate cuts in $[l,a]$. Separately select those with at least $1000K$ but fewer than $M\/2$. For each set use its own threshold $N=M\/2$ or $1000K$. If the set is nonempty, $a-l >= 4$ in epoch-base coordinates. An intermediate token $P$ of some copy starts before $l$ and ends at $a$.

Partition the set by the last intermediate cut $z <= a$, at most four choices by Section 3. Within each part let $q$ be the largest first intermediate cut. The copy attaining $q$ has at least $N$ intermediate cuts between $q,z$ inclusively. If $q-l<4$, partition by the first cut, at most four possibilities. Each resulting class has a common intermediate path from that cut to $z$, with at least $N-1$ tokens.

If $q-l >= 4$, apply Lemma 2 with the copy attaining $q$ as the later starting path and use $P$ as the covering token. Each copy has at least $(N-1)\/3$ intermediate tokens meeting the stretch between $q,z$. Partition by the last intermediate cut at or before $q$, at most four choices by Section 3 applied with the extremum $q$. There is a common intermediate path from that cut to $z$ with at least $(N-1)\/3$ tokens.

#pagebreak()

In both cases the path lies within the projection of $P$. Refine by the two end bits from Section 3. There are at most $4 dot 4 dot 4=64$ classes per set. All cuts and adjacent labels at $h$ strictly inside the path are common, and there are at least $((N-1)\/3-2)\/2-1 >= N\/10 >= 100K$ such cuts. Indeed only the two endpoint tokens can be taken outside the path, and the omitted scans only double. By Lemma 4 there are protected cuts in the strict interior, common throughout the class. Take the leftmost, fixing this side. When $N=M\/2$, the second conclusion of Lemma 4 gives at least $M\/2000$ marks at $j$ strictly after it and before $x$. In the other set we have lost at most $M\/2$ marks, since the intermediate cuts in $[l,a]$ bound all such losses.

#step("2", [Protection farther in])

In the remaining copies fewer than $1000K$ intermediate cuts lie in $[l,a]$. Separate off those with a protected cut at $h$ strictly between $a,x$ leaving at least $M\/4$ marks at $j$ strictly between it and $x$. By Section 3 the endpoint choices at $a,d$ and the two bits give at most 64 classes with identical cuts and adjacent labels at $h$ in $(a,x)$. In each take the first protected cut there from the left. For every member this works at least as well as its own qualifying cut. Fix this side.

#step("3", [Residual copies])

Leave all remaining copies together on this side. For each take the $K$-th mark at $j$ after $a$, before $x$. There is no protected cut of this copy in the interval from just after $a$ through that mark. Such a cut would leave at least $0.99M-1001K>M\/4$ marks. For any two residual copies take the earlier of their two indicated marks. The interval from just after $a$ through that position contains at least $K$ marks of one and no protected cut of either. By Lemma 3 there is a common cut at $h$ in it. Before the first common cut in $[l,r]$, at most $1001K$ marks of either copy have been lost. This also holds for a copy paired with itself.

== A common cut for the whole group

Apply the same rule from the right with the order of spatial positions reversed. Lemma 2 provides the comparison for that side with the same scans. In any joint group, on a side still unfixed there is one cut common to the whole group with the same loss bound. For the left side take $A,B$ whose first common cut $y$ is latest. Any other $C$ shares a cut at or before $y$ with $A$ and one on the right, by the opposite side construction. Replay makes $y$ a cut of $C$. At least one of $A,C$ and $B,C$ has first common cut $y$. Otherwise the later of those two earlier cuts would, by replay to $y$, belong to both $A,B$. Thus the loss bound applies to $C$ as well. Use $y$ on the left and proceed symmetrically on the right if needed.

The remaining reserve suffices also on a side never fixed, excluding at most one mark at the chosen endpoint. On each side a branch is described by no fixing event or the first fixing epoch and its class. Each of at most $3b$ epochs offers at most $64+64+64 <= 200$ fixing choices, and the residual group is unique on each side. This proves the bound. $square.stroked.small$

#pagebreak()

#statement[
#label[Corollary 6.] If $M >= 10B_0$ on each active side, a partition into at most $(1+600b)^(O(1))$ classes retains at least $3M\/4$ marks on each active side in the sense of Lemma 5.
]

#label[Proof.] Start with Lemma 5. The number of marks strictly inside the common endpoints on each side of $x$ is shared by replay. If on the left this number is less than $3M\/4$, more than $M\/4-1$ marks remain strictly before the present left cut within the original word. Take the common subword from the original left end to that cut. Use Lemma 5 afresh from time $s$ with the cut as its fixed right endpoint and lower bound $floor(M\/5)$ on the left. This adds at least $M\/30000$ marks to the common interior. Repeat until the threshold is reached. The number of repetitions is bounded by an absolute constant. The same procedure extends the right side without losing anything already secured. Each subword used has block-start endpoints since its new endpoint survives to $j$. $square.stroked.small$

= 7. Long factors in the sequence of runs

At time $i$ replace each maximal run of tokens by a single letter consisting of the token label and the exact run length. Call the resulting word $V_i$. Its length is one more than the number $m_i$ of unequal adjacencies. Write $d_(i)(q)$ for the number of distinct length-$q$ factors of $V_i$, zero if $q>abs(V_i)$. Define the threshold and the normalized count by
$ Q=100 B_0, quad Delta_i=max (\{1\} union \{d_(i)(q)\/q : q>=Q, q in ZZ\}). $
Here $b,K,B_0$ are fixed for the whole run. Only observations change.

== A covering by first occurrences

We record a covering fact. For a power of two $D >= Q$ in $V_s$, the starting boundaries of the first occurrences of all factors of lengths in $[D,6D]$ are within $D$ of a set of $O( Delta_s)$ boundaries. Coordinates here count run letters. Choose a maximal subset of such starts separated by at least $D$. For each selected start choose one witnessing factor. Except for $O(1)$ starts within $8D$ of an end, extend this occurrence to a word of length $8D$ by moving its start back by any of $0, dots.h,D-1$ and completing on the right. The new starting positions are distinct by separation. The resulting words are all distinct too. A later equal word would have its chosen factor also at the corresponding offset of the earlier word, contradicting first occurrence. Thus there are at most $d_(s)(8D)\/D <= 8 Delta_s$ nonexceptional starts. Maximality gives the assertion.

== The initial count from the grammar

At time zero,
$  Delta_0=O(g). $
Indeed at most $g$ reference joins suffice for the input. Remove empty expansions and aliases in a minimum grammar, binarize long productions into at most $g$ concatenations in total, and fix one occurrence of every such expansion and its join. Every input factor of length at least two occurs across one of those joins, strictly internally. Descend in the expansion tree from the start as long as a child contains the factor. The stopping production works at the same offset in its fixed occurrence. Now take a $q$-run factor away from the ends of the input and add a single letter on each side. In the reference occurrence the $q$ interior runs remain maximal, with all their lengths unchanged. One of their letters is adjacent to the join. For a fixed join there are at most $2q$ choices of these consecutive runs, by which run contains that adjacent letter. The two end factors add at most two choices.

#pagebreak()

= 8. Transfer across one block

#statement[
#label[Lemma 7.] If $s,j$ are the beginning and end of a block, then
$  Delta_j <= (2H)^(O(1)) Delta_s $
for $1 <= b <= 2H$.
]

#label[Proof.] Fix $q >= Q$. Write the marks at $j$ in increasing order as $y_1, dots.h,y_(m_j)$, where $y_i$ is between the $i$-th and $(i+1)$-st runs. Consider a factor consisting of runs $i+1, dots.h,i+q$. We count the $O(H q)$ starts within $20H q$ marks of either end directly. Otherwise all indices below are present.

Assign each mark to the run of $V_s$ containing the input letter immediately on its right. The assignments are nondecreasing. Any one run receives at most $H+2$ marks. Indeed the tokens wholly inside it at $j$ satisfy the uniform bound of Section 2 and at most two further cuts meet the edges of their sublist. If that sublist is empty at most one such cut occurs.

For an integer $t$ let $D_t$ be the number of consecutive runs of $V_s$ from the one assigned $y_(i-t)$ through the one assigned $y_(i+t)$, both included. Take
$ t=4(H+2)q+4u q, quad  u in ZZ, quad 0 <= u<H . $
For at least one choice,
$ D_(t+4q) <= 2D_t, quad  D_t >= 8q. $
Indeed $H$ successive doublings would exceed $n$. The second inequality follows from the $2t+1$ assignments. Also $t+4q <= 20H q$.

== Choosing one boundary on a grid

Let $D$ be the largest power of two at most $D_t$, so $D >= Q$. The outer interval $J$ of $D_(t+4q)<4D$ run letters contains the marks from $y_(i-t-4q)$ through $y_(i+t+4q)$ as input cuts, possibly at its left end. We specify a word of consecutive runs of $V_s$ containing $J$, with a specified boundary $x$ of these runs strictly between $y_(i-t)$ and $y_(i+t)$. We do this using $O( Delta_s)$ tests per scale $D$, each test specifying a single word and a single boundary in it.

If $J$ is within $D$ runs of either end of $V_s$, use the prefix or suffix of $6D$ runs, or the whole word if shorter. Use all internal grid boundaries at spacing $D\/4$ in that test as possible choices of $x$. There is such a boundary strictly between the two indicated marks since their assigned runs span at least $D$ letters.

#spanview(false)
#note[*Two ways of counting.* Here $x=y_(i+2q)$. The six entries above the spans are differences of mark indices at the end of the block. The dark green $q$ is the target. Both spans count runs at the start of the block, including the two assigned end runs. The spacing is schematic.]

#pagebreak()

Otherwise extend $J$ by $D$ runs on each side. The resulting factor has length between $D$ and $6D$. Take its first occurrence and a boundary from the covering fact in Section 7 within $D$ of the start of this occurrence. Round the ends of the occurrence inwards to the grid at spacing $D\/4$ based at that boundary. This leaves $J$ intact in the original occurrence when we transfer the offsets back. Choose $x$ on the same grid strictly between the two inner marks in the transferred coordinates. There are only constantly many choices of the two rounded ends and $x$ relative to the selected boundary, since all are within $8D$ of it. Thus the claimed list of tests suffices. A word of run letters determines the token word and its input coordinates relative to its own start, including $x$.

== The rank of the boundary

For each test also specify $t$ and one more integer. Let $p$ count all marks in the input strictly before the chosen $x$ in the actual occurrence and put
$ e=p-i, quad  v=q floor(e\/q) . $
We have $-t <= e<t$, $v <= e<v+q$ and $v >= -t$. There are $O(H)$ choices for each of $t,v$ since both are multiples of $q$.

Apply Corollary 6 to all occurrences using this specification. On the left and right of $x$, respectively, we may use
$ M_L=t+3q+v, quad  M_R=t+3q-v . $
In fact $J$ supplies at least $t+4q+1+e$ marks on the left and $t+4q-1-e$ on the right, allowing one at $x$. Each stated lower bound is at least $3q$.

All of $y_i, dots.h,y_(i+q)$ are strictly inside the common cuts obtained in each class. To see this on the left, the number of marks from $y_i$ up to but excluding $x$, if $y_i<x$, is $e+1 <= v+q<3M_L\/4$. On the right, the number strictly after $x$ through $y_(i+q)$, if $x<y_(i+q)$, is at most $q-e <= q-v<3M_R\/4$. If the indicated mark lies on the other side or at $x$, the corresponding endpoint condition is automatic.

== Recovering the complete runs

Replay determines the whole list strictly between the common cuts. In particular the target factor of $q$ complete runs is determined by its offset in the common mark list. There are at most $q$ possibilities, since the rank of $y_i$ relative to $x$ is specified by $e$, which has $q$ choices in its bin. This is why knowing the lengths of all runs, including the large ones, costs no extra factor here.

There are at most $H$ scales $D$. Counting tests, the two integer choices, the polynomial number of classes from Corollary 6 and the $q$ offsets gives $d_(j)(q) <= (2H)^(O(1)) Delta_s q$, including the starts near the ends. This proves the lemma. $square.stroked.small$

#note[*Relation to substring complexity.* The measure $delta$ in \[7, §II\] maximizes the number of distinct factors divided by their length. Here we use only lengths at least $Q$ in the word of maximal runs and include 1 in the maximum. The estimate relating this quantity before and after a block is proved above.]

#pagebreak()

= 9. From factors to grammar size

Take $b=ceil(sqrt(H log(2H))) <= 2H$. For any observation time $j$ we can truncate at $j$ and apply Lemma 7 to the successive blocks, at most $ceil(H\/b)$ of them. Thus
$ log Q=O(b+log(2H)), quad 
  Delta_j <= O(g)(2H)^(O(1+H\/b)). $
A given length-$Q$ factor of $V_j$ occurs at most $f_j$ times. Its first two different run labels give the same ordered pair at distinct cuts, and such occurrences are disjoint. Hence
$ m_j &<= Q+f_j d_(j)(Q) <= Q(1+f_j Delta_j) \
     &<= C g max(1,f_j), quad C=2^(O(sqrt(H log(2H)))) >=1. $
This includes $abs(V_j)<Q$ and the case of a single token.

== Charging scans to unequal adjacencies

Consider an epoch with upper endpoint $U$ and starting time $s$. Each scan on different labels makes more than $3U\/4$ matches. For such a scan whose expansion contains an unequal base seam, charge the actual split in each match if that seam is unequal. Otherwise charge the nearest unequal seam inside the match, breaking ties to the left. The signed distance from the split is at most five since no epoch token can contain six consecutive equal base letters. Each base seam and signed distance specify a single split position, removed only once. Thus these scans number at most $11m_s\/(3U\/4)$.

If the expansion in a different-label scan is constant, say a power of $X$, all matches lie within the original $X$-runs of this epoch. Each such run supplies at most $H$ unequal adjacencies just before the scan, by Section 2. Thus $X$ has more than $3U\/(4H)$ runs. There are $m_s+1$ runs altogether. A fixed $X$ can support at most four such scans, since each removes more than $3U\/4$ different base seams $X X$, and at most $2U$ exist. This adds $O(H(m_s+1)\/U)$ scans. Using $f_s <=  U$ and summing over at most $3H$ epochs bounds the number $J$ of different-label scans before the first $f <= 1$ by $O(H^2 C g)$.

There are at most $g$ distinct input letters. A self-pair scan doubles the spelling of a label. No other scan can double that label again, since the scan leaves no such adjacency and old labels never become newly adjacent. The self-pair scans form chains from the letters and the $J$ other outputs, of length at most $H$ each. At the first $f <= 1$, each run has length at most three, so the length $m$ is at most $3(1+C g)$. If $u$ scans preceded this point we have $2u+m <=  g thin 2^(O(sqrt(H log(2H))))$, also when $n=1$. All further scans to a single token each take exactly one match. They give at most $u+m-1$ scans overall and size at most $2u+2m-1$. This proves the theorem for pairs. $square.stroked.small$

#pagebreak()

= 10. A most frequent substring

Among all substrings of at least two current tokens, choose any with a maximum number of disjoint occurrences. Replace it in a full left scan by a fresh label, charging its length, and stop when the maximum is below two. Include the last list in the cost. A left scan of a fixed substring realizes the disjoint maximum, since taking the earliest finish leaves the most room for later matches.

We give the pair simulation to specify the transfer precisely. Let the scan take $v >= 2$ disjoint copies of a word $W$. The maximum disjoint count for pairs is $v$, since any fixed pair position in $W$ witnesses that many matches, and every pair was eligible as a substring. If $W$ has unequal neighbors, take one such pair. Exactly its $v$ indicated occurrences exist, since none can overlap. After that greedy scan the new label occurs just once in each selected copy and nowhere else. Extend it in the copies one neighbor at a time. Each scan makes $v$ matches, still a disjoint maximum by monotonicity. This contracts exactly the selected copies.

For a constant $W$ its length is at most three, as four letters would supply two disjoint pairs per copy. Only a triple $a a a$ needs explanation. The sums of $floor( t\/3)$ and $floor( t\/2)$ over maximal $a$-run lengths $t$ are both $v$. Equality in each run requires $t=1$ or $3$. Double $a$, then join each doubled token with the trailing $a$.

The simulated scan uses $abs(W)-1$ binary rules, with cost $2(abs(W)-1) >=  abs(W)$. The lists agree up to renaming after every simulated substitution and stop together. This proves the remaining assertion. $square.stroked.small$

== Proof status

The proof is independent of computation. Two fresh AI readers examined the mathematical argument in English, including both directions of Lemma 2, the protected cut count and the long-factor transfer. Neither found a mathematical gap. No human expert review or formal verification of this bound is claimed.

= References

#references(bib("en"))

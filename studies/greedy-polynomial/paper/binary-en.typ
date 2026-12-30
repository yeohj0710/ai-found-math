#import "style.typ": *
#import "figures.typ": pilottable, connector

= 9. Binary simulation and separation

Use the model of Section 1. Fix either stopping rule, the same on both inputs. A word here is nonempty. The number of letters of an alphabet counts only letters actually used, unless we explicitly reserve a set of symbols for a construction.

#statement[
*Binary simulation theorem.* Fix any integer $r>=128$. There is a constant $C_r$ such that for every word $W$ of length $n$ on $s$ letters, and every integer
$ N>= C_r n s^(1+log_r 2), $
there is a binary word $B$ of exact length $N$ with
$ g(B)<= C_(r)(g(W)+s log_(2)(2n)+log_(2)(2N)). $
In every execution of Greedy on $B$, the output size is at least the output size of some execution of Greedy on $W$. This holds for arbitrary ties and arbitrary maximum disjoint families.

*Corollary.* For every $epsilon>0$ and every sufficiently large $N$ there is a binary word of length $N$ on which every execution has approximation ratio $Omega_(epsilon)(N^(1/24-epsilon))$. In particular the lower bound $Omega(N^(1/25))$ holds.
]

Here and below $r$ is the radix of a construction. For a current word of length $ell$ and maximum disjoint count $c$, use score $T=(ell-1)(c-1)$.

*Separation observation.* At any stage partition each right-hand side into nonempty pieces and assign the pieces to groups. Suppose the ordered pair straddling each cut occurs only once in the entire list of right-hand sides, and no ordered pair internal to a piece occurs internally in two different groups. Then each eligible choice operates within a single group. Put its new definition in that group. The conditions persist.

Indeed a repeated word cannot cross a cut, and its initial pair determines its group. A pair involving the fresh symbol expands at its join to the previous pair there, by taking the last old letter on the left and the first on the right. In particular an updated cut pair still corresponds to a unique old cut and cannot occur elsewhere. The new rule copies only pairs internal to its own group. No new internal pair involving the fresh symbol occurs outside its group. These statements prove persistence, also for cuts whose pair is unchanged.

Consequently if a group initially consists of a single piece $W$, steps operating within the group, in order, give a full Greedy execution on $W$. Indeed their global counts are exactly the local counts and the choices maximize locally. The stopping rule is also satisfied locally at global termination. Count the current length of the piece as that of its start rule and all rules assigned to the group as its other rules. This gives the output comparison, even though the letters used to denote $W$ may have their own definitions elsewhere.

We first produce a word over a bounded alphabet in which the algorithm exposes $W$ as a separate piece. We then make Greedy build that bounded alphabet from binary input. All constants in these constructions may depend on $r$.

#pagebreak()

= 10. A sequence of alphabets

Put $K=2r$. For each $j>=0$ let
$ D_j={(b,p,q,w): b in {0,1}, quad p,q in ZZ slash K ZZ, quad w in {0,dots.h,r-1}^j}. $
Call $b$ the type. Use disjoint alphabets at different heights. For a digit $d$, write $f_(b)(d)=(b+1)d+b$ and $g_(b)(d)=(b+1)d$, computed modulo $K$. A letter $z=(b,p,q,w d)$ in $D_(j+1)$ expands to the ordered pair $L(z)R(z)$ in $D_j$, where
$ L(z)=(0,p,q+f_(b)(d),w), quad R(z)=(1,p+g_(b)(d),q,w). $
The pair determines $z$. It identifies $p,q,w$, hence the increments and their difference $b$, then $d$. Multiplication by 2 modulo $2r$ is injective on the digit range. Each letter of $D_j$ occurs as a child of precisely $2r$ letters, from the choices of $b,d$ on the single possible side.

Call a pair so obtained a prescribed pair at height $j$. In a full expansion at height $j$ from any higher level, types alternate 0 and 1, starting with 0. Every pair of type 01 is prescribed. In particular, expand from height at least $j+a$. If a subword in the expansion is itself an aligned full expansion through $a$ levels of one letter, every other occurrence in the same expanded list is aligned to the same block size $2^a$ and decodes to that same letter. For $a=1$ use the types and injectivity. Compress these aligned pairs back to their parents and apply induction.

#step("10.1", [A count at the middle of a block])

Fix $a>=2$. For an expansion of one letter $z in D_(j+a)$ down to $D_j$, its central ordered pair is
$ R^(a-1)(L(z)), quad L^(a-1)(R(z)). $
At most $2r^(a-2)$ choices of $z$ give a fixed pair. Both final words of digits specify the same length-$j$ prefix. Fix the type $b$ and the $a-2$ erased digits other than the last digit $d$ and the penultimate $d'$. The difference of the two $p$ coordinates, taken right minus left, and that of the two $q$ coordinates, taken left minus right, give, up to known additive terms,
$ (b+1)d-d', quad (b+1)d-2d'. $
In fact the second step out of the left child uses $g_(0)(d')$ and that out of the right child uses $f_(1)(d')$. Later types are fixed. Subtraction determines $d'$, and then $d,p,q$ are determined.

We will also use two consecutive letters $z,z'$ at height $j+a$ having the same $b,q,w$ (here $w$ is the full digit word), with the $p$ coordinate changing by $delta in {-1,0,1}$. At their junction the two letters seen at height $j$ are $R^(a)(z),L^(a)(z')$. For any fixed such pair at most $6r^(a-2)$ ordered top pairs are possible. Fix $delta,b$ and the $a-2$ other erased digits. The two coordinate differences, now taken left minus right for $p$ and right minus left for $q$, give up to known terms
$ (b+1)d+2d', quad (b+1)d+d'. $
Again the two missing digits and the coordinates follow.

#pagebreak()

= 11. Training words over the bounded alphabet

Take $t>=1$ least with $K^2r^t>= s+1$. Map the letters of $W$ injectively to type 0 of $D_t$ and reserve one more letter $G$ of this type. We will use $G W$ at height $t$. At height $t+2$ divide $D_(t+2)$ into pairs with fixed $b,q,w$ by pairing $p=2i,2i+1$, $0<= i<r$. Denote their number by $P$. We have $P=O_(r)(s)$ and $2^t=O_(r)(s^(log_r 2))$, including the case $t=1$.

Let $F$ be the least power of two at least $1024(n+1+P)$. In particular $F=O_(r)(n)$. For each top pair use a block of $2F$ symbols on those two letters. The binary pattern is the initial segment of the sequence $tau(i)$ equal to the parity of the sum of the binary digits of $i$, starting at $i=0$. Map 0 to the even member of the pair and 1 to the odd member. Since
$ tau(2i)=tau(i), quad tau(2i+1)=1-tau(i), $
each member occurs $F$ times. Concatenate all blocks once in any fixed order.

For use below, two occurrences of a word of length $u>=1$ in this binary pattern have start distance at least $u/5$. A triple of equal letters is impossible because it contains a full aligned pair. An alternating word of length five would have the same letter at three indices spaced by two, forcing a triple of equal letters in the sequence at the preceding scale by the displayed equations. Thus a word of length at least five has an equal adjacent pair, which must start at an odd index. Two occurrences have an even shift. Taking the letters at even indices and dividing indices by two gives a repeat of length at least $floor( u/2)$ at half the shift. After $m$ such halvings until $floor( u/2^m)<5$, the original shift is at least $2^m>u/5$. This also covers short words without halving.

Expand the top list to $D_0$, and append the expansion of $G W$ down to $D_0$. Call the resulting word $A$. It is alternating in type, with initial type 0 and final type 1. Its length is
$ 2F P thin 2^(t+2)+(n+1)2^t=O_(r)(n s^(1+log_r 2)). $
Also
$ g(A)=O_(r)(g(W)+s log_(2)(2n)). $
Store the expansions of the alphabets by a total of $O_(r)(s)$ two-letter rules, summing a geometric series. For each top pair store the repeated doubling substitution $0 arrow.r.bar 01, quad 1 arrow.r.bar 10$ on that pair up to length $2F$ with $O(1+log F)$ symbols by storing both types at each doubling. The equations for $tau$ show that this is the desired block. Use the grammar of $W$ with each letter replaced by its expansion variable, and join the blocks and the expansion of $G W$.

#pagebreak()

= 12. Forced heights on $A$

Consider the state at the start of height $0<= j<t$, where the current start list is the stated two expansions down to $D_j$. The only other rules are distinct prescribed pairs over lower alphabets. This holds at $j=0$. Write
$ h=t+2-j>=3, quad H_i=(2r)^(t+2-i) F quad (j<= i<= t+2), quad H=H_(j+1). $
In the training portion viewed at height $i$ each letter occurs $H_i$ times by the child count. Every prescribed pair at $j$ thus has disjoint count at least $H$, and score at least $H-1$. The suffix representing $G W$ has length $B_j=(n+1)2^(t-j)$ at this height, with $B_j<= H/1024$.

We bound occurrences within training, even counting overlaps. First, each occurrence of a fixed pair of type 10 is either at the middle of a unique lowest expansion through $a$ levels, $2<= a<= h$, or at a junction of successive top letters. For an internal boundary within one top letter, take the least binary expansion node containing both children at the boundary, meaning the two observed leaves. Its central pair is the given one. Within a top block the two successive letters meet the same-coordinate condition of Section 10. Between top blocks there are fewer than $P$ boundaries. Thus the count is at most
$ sum_(a=2)^h 2r^(a-2) H_(j+a)+6r^(h-2) F+P <= H (2/r + 6/(2^(h-1)r) + 1/1024) < H/32. $
Every factor of length 2 through 6 occurring in training, other than a prescribed pair, contains such a junction. Its length times its count is less than $H/4$.

For length $ell>=7$ choose the largest $a<= h$ with $2^(a+1)-1<=ell$. Then $a>=2$. Any occurrence in training contains an aligned block of $2^a$ letters. By Section 10 its relative location gives such a block with identical ancestor in every other occurrence in training. If $a<h$, length times count is less than
$ 4 times 2^a H_(j+a) = 8/(r^(a-1)) H < H/4. $
If $a=h$, suppose there are at least two occurrences within training. Fix all $u>=1$ consecutive whole top letters inside one occurrence. They must repeat at other top positions. A word crossing between different top blocks cannot repeat, since the blocks use disjoint alphabets and each bridge occurs once. Hence the $u$ letters all lie in one fixed top block, $u<=2F$. Their count is at most $1+10F/u$ by the separation of $tau$. The length is at most $(u+2)2^h$. Length times count is at most
$ 36 times 2^h F = 72/(r^(h-1)) H < H/4. $

#pagebreak()

#step("12.1", [The suffix and partial substitutions])

Now include the suffix. For a nonprescribed word of length $ell<=2B_j$ with at least two occurrences wholly in training, the internal contribution to length times disjoint count is below $H/4$. With at most one such occurrence it is at most $2B_j$. Outside these occurrences at most one disjoint occurrence crosses the boundary and the others use total length at most $B_j$. Thus the score is below $H-1$. When $ell>2B_j$, every disjoint occurrence has its initial $ceil(ell/2)$ symbols inside training. These prefixes have length at least three. For an eligible word the prefix repeats wholly inside training, so its length times count is below $H/4$. Doubling gives a score below $H-1$.

The comparison persists while just some prescribed pairs have been contracted. A chosen pair leaves no literal occurrence on the start list and has only its single definition among the rules over $D_j$. All these definitions are distinct, of length two. Earlier rules over lower alphabets also supply no eligible factor. Each pending pair retains all its occurrences, since the aligned pairs are disjoint. Expand newly formed symbols in a different start-list competitor back into their pairs. The length cannot decrease and disjoint occurrences remain disjoint in the height-entry list. If a new symbol was used, the expanded word has length at least three. Thus the previous bound excludes every competitor except a pending pair. Every maximum family of a pending pair consists of all its occurrences.

This proves completion at every height, with no early stop, in an arbitrary order within a height. At height $t$ cut off $W$ from the rest, keeping $G$ with training. Training alternates types through height $t$, ending in type 1. The cut pair has type 00 and uses the reserved $G$ on the left. It is unique. Every internal pair in $W$ has type 00, absent in training and at the preceding contact with $G$. Older rules use disjoint alphabets. The separation observation applies and gives the claimed execution on $W$ within $A$.

= 13. A ternary sequence for separating copies

We need a fixed infinite sequence $sigma$ on three digits with the following properties.

+ Any prefix of length $m>=1$ has a grammar of size $O(1+log(m+1))$.
+ For all sufficiently large $f$ and $1<= u<= f/1024$, each length-$u$ digit word occurs in the first $f-1$ positions at most
$ (4f)/(5(u+1)) $
times, even with overlaps. The single-digit proportions there tend to $1/3$ each.

#pagebreak()

#step("13.1", [Spacing and short words])

Here is a construction. Write $v(i)$ for the exponent of 2 in the positive integer $i$. Define
$ S(i)=( i mod 8192, quad v(i) mod 2, quad (i/2^(v(i))) mod 16384). $
In the list $S(1),S(2),dots.h$, two occurrences of the same length-$u$ word have distance at least $2048u$. For $u<4$ use the first coordinate. Otherwise put $k=floor(log_2 u)-1>=1$. If the positive shift has valuation $a<k$, the initial occurrence contains an index of valuation $a+1$, since $u>=2^(a+2)$. Its shifted index has valuation $a$, a contradiction. Thus the shift is divisible by $2^k$. Use an index of valuation $k-1$, which keeps this valuation when shifted. Its odd part forces divisibility of the shift by $16384 times 2^(k-1)$, enough since $u<2^(k+2)$.

Put $b=32, Q=3^b, D=2b=64$. Encode the finite range of $S$ injectively by numbers $e(S)$ in $[0,Q)$, possible since even $8192 times 2 times 16384<Q$. For $i=1,2,dots.h$ append the two $b$-digit base-three representations with leading zeros of
$ i mod Q, quad (i+e(S(i))) mod Q $
to obtain $sigma$. The two halves together recover $S(i)$.

Each half, sampled at its fixed position in consecutive blocks, is asymptotically uniform on all $Q$ words. The first half is uniform by periodicity. For the second, restrict first to $v(i)<m$ for fixed $m$. On this set $S(i)$ is determined by $i mod 2^(m+14)$. For each such residue the progression visits all residues modulo the odd number $Q$ equally in a full cycle, since its step is invertible modulo $Q$. Thus the encoded shift preserves uniformity there. The discarded proportion is at most $2^(-m)$ in the limit. Letting $m$ grow proves the assertion.

For $1<= u<=4D$, fix a digit word of length $u$ and group starts by position modulo $D$. In a fixed position the word specifies at least $min(b,ceil( u/2))$ consecutive digits of a single half, since if it contains no whole half it meets at most two halves. Thus the upper limiting frequency, averaged over positions, is at most $3^(-min(b,ceil( u/2)))$. When $u=2$, use instead the bound $(1-1/b)/9+1/(3b)$, since only a fraction $1/b$ of starts cross a half boundary. After multiplication by $u+1$ these bounds are strictly below $4/5$. For $u=1$ the product is $2/3$, for $3<= u<= 2b$ it is at most $5/9$ by grouping lengths $2i-1,2i$, and for $2b<u<=4D$ use $257/3^(32)$. Finitely many words and positions are involved, so the stated bound holds for all sufficiently large $f$ in this range.

#pagebreak()

#step("13.2", [Longer words and a small grammar])

For $u>4D$ a word in one position class determines at least $u/(2D)$ consecutive whole blocks. The spacing already proved for $S$ gives spacing at least $1024u$ within that class in digit positions. Over all classes the count is at most
$ 64(1+f/(1024u))<=f/(8u) quad (u<=f/1024). $
This proves the frequency claim.

For the grammar, group the encodings of indices in the open interval $(z 2^p,(z+1)2^p)$. At height zero this is empty. At positive height join the two groups of height $p-1$ with parameters $2z,2z+1$, inserting the block for $(2z+1)2^(p-1)$ between them. Omit empty groups. For fixed $p$ the midpoint encoding depends only on $z mod (16384 Q)$. Hence the same holds for the entire group by induction, with a constant number of possible rules per height. To take a prefix, start with $z=0$ and the least sufficient height. Keep whole subgroups and truncate only along the one path containing the end, spending a constant per level including any partial digit block. This proves property 1.

= 14. Scores in a single training block

We work with two forms of a word $P_0$ of length $L$. The symbols $0,1,X$ used below are distinct. In each form $m>=10^6$. Write $emptyset$ for an empty connector.
#pilottable("en")
One block consists of $f$ consecutive copies of $P_0$ separated by the connectors from the first $f-1$ digits of $sigma$. The displayed copies are disjoint. In the argument below $f$ is sufficiently large for Section 13, for every digit count to be at least $f/4$, and for $f>=10^4(L+10)$.

Consider an eligible competitor $Q_0!= P_0$ of length $ell$. Suppose a maximum disjoint family of its occurrences lies in a collection of intervals consisting of this block and at most $f/100$ additional positions in total. These intervals can include continuations of the block on both sides. We claim
$ T(Q_0)<(L-1)(f-1). $

For $ell>=4f$, the total usable length is at most $(L+2)f+f/100$. The score is at most that length minus $ell$ by disjointness, proving the claim. For $ell<4f$ let $q$ count the disjoint occurrences of the family wholly in the block. There are at most two straddling its ends and all wholly outside use at most $f/100$ positions. Therefore
$ T(Q_0)<=(ell-1)q + f/100+(ell-1). $
This suffices immediately for $q=0$.

#pagebreak()

#step("14.1", [Complete gaps and partial copies])

Call the run of length $m$ in each copy its central run. Between successive central runs the entire intervening word, called a gap here, is $0 thin C thin 0$ in I or $1 thin 0 thin C thin 0 thin 1$ in II, where $C$ is one connector. These gap words occur only as the indicated gaps. In I consecutive zeros at distance at most three enclose exactly a connector when the intervening symbols are all ones. In II, between the flanking ones, the only possibilities are $00,010,0 X 0$. An internal 1 used as connector cannot itself start such a gap word, since after the next $01$ comes a long run of zeros. Different gaps are separated by the long central runs.

If $Q_0$ contains $u>=1$ complete gaps, it specifies $u$ consecutive ternary digits, and the start of their list fixes the occurrence start. It meets at most $u+1$ central runs, with possible partial gaps at the two edges. Thus
$ (u-1)m<=ell<=(u+1)m+5(u+2)<= (u+1)(L+10). $
From $ell<4f$ and $m>=10^6$ we have $u<= f/1024$. Section 13 gives
$ T(Q_0)<=(4/5)(L+10)f+f/100+4f<(L-1)(f-1). $

If there is no full gap, $ell<= L+10$. A word consisting solely of the central-run letter has $(ell-1)q<= m f$ when $ell>=3$, as all such occurrences lie in the central runs. For length two use $q<=(L+2)f/2$. Any word of length less than 16 containing a different letter has $q<= 4f$, by the number of letters outside the central-run alphabet in the block. All these bounds suffice in the score inequality above, since $m<= L-2$.

It remains to consider $ell>=16$ with a letter different from the central-run letter and no full gap. Each occurrence in the block meets exactly one central run, in at least three consecutive symbols. Three such consecutive symbols occur only there. The word shows at least one end of that run through the change of letter, so its offset relative to that copy is fixed and $q<= f$. For $ell<L$ this suffices. For $ell>= L$, as the word is not $P_0$, its fixed offset forces at least one extra symbol outside the copy on a specified side. In I that extra symbol distinguishes the empty connector from the other two. In II it distinguishes all three. An outer edge without a connector cannot supply that symbol to a wholly internal occurrence. Thus $q<= 3f/4$. Again the score is strictly below $(L-1)(f-1)$. This proves the estimate.

#pagebreak()

= 15. Binary realization of an alternating alphabet

We give a construction for the word $A$ in Section 11. Enumerate the letters of $D_0$ by distinct names $Y_1,dots.h,Y_M$, so $Y_M$ has type 0 and differs from the initial letter of $A$. This is possible because there is more than one letter of type 0. Here $M=2K^2$ depends only on $r$. Use the following intended words.
$ X &arrow.r 0 thin 1^(m_0) thin 0,\ Y_i &arrow.r 0 thin 1 thin 0^(m_i) thin 1 thin 0 quad (1<=i<=M), quad m_i=10^6+i. $
We write the intended symbol and its defining word separately by context. Put $L_i$ equal to the length of that word, and $L_(max)=max_i L_i$. Prepare a block as in Section 14 for $X$ using form I, and one for each $Y_i$ using form II. Arrange the blocks in this order, with a single 1 between successive blocks. Immediately after the last block put $A$, with no separator. Allow a final $0^p$ with $0<= p<= L_0+1$. Expand the $Y_i$ in $A$ and every $X$ connector in the later blocks to their binary spellings. This is the binary input.

For block $i$ let $B_i$ bound the total binary length after the block, allowing the maximum suffix $0^(L_0+1)$, plus $sum_(j=0)^M L_j+10$ for earlier definitions and a margin. Use sufficiently many copies $f_i$ for Section 14, also requiring $f_i>=10^4(B_i+L_(max)+1)$. These choices are possible from the last block backwards. We address exact lengths below.

#step("15.1", [The initial choice])

In the binary input the long 1-runs flanked by zeros and of length $m_0$ are precisely those of the displayed $X$ copies and of the $X$ connectors expanded in the other blocks. All other 1-runs have length at most two. These indicated occurrences are disjoint, including their two zeros. Indeed neighboring long runs within the first block have at least the final and initial zeros of consecutive copies between them. A later $X$ connector has the zeros of the enclosing copies next to its own. By Section 14 with outside length at most $B_0$, every competitor has smaller score. Hence all those occurrences are replaced by $X$.

#connector("en")

#pagebreak()

#step("15.2", [The stages introducing $Y_i$])

Just after $X$ has been made, and before making $Y_i$ in its turn, use the following description. The finished prefix contains the completed blocks and the separating 1 up to the current block, as possibly compressed. It has no zero. The unfinished blocks contain exactly the displayed words for their copies, and their connectors are still the empty word, 1 or $X$. The current spelling of $A$ uses each already made $Y$ as a single symbol and the other letters in their displayed forms. The optional final zeros are untouched. Within this unfinished part of the start list the only adjacent pairs of two nonzero symbols are pairs of distinct $Y$'s in $A$, since the latter alternates in type and each displayed word begins and ends with 0.

Allow intervening choices on nonzero words of length at least two without an adjacent pair of distinct $Y$'s. Call their new variables private, hence also nonzero. The finished prefix and all private definitions use only nonzero symbols with no pair of distinct consecutive $Y$'s. The definition of $X$ has two outside zeros surrounding a nonempty list made from 1 and private variables, with no $Y$. The existing $Y$ definitions remain the displayed words. These properties hold at the start. An allowed intervening choice operates only in the finished prefix, private definitions or the interior of the $X$ rule. The current block begins with 0. Replacing by a private variable and recording the defining word preserve all these conditions. In particular the separator 1 at the end of the finished prefix may be included in a private variable, but this end is never a $Y$.

A nonzero word with an adjacent pair of distinct $Y$'s can occur only inside the current spelling of $A$. Its score is at most $B_i$ by packing. For an eligible competitor containing 0, take a maximum disjoint family. In the start rule at most one of these occurrences crosses from the finished prefix into the current block or beyond. If it does, its nonzero part in the prefix has length at most $B_i+2$. Indeed a second disjoint occurrence cannot cross the cut, and must give the same nonzero initial segment. In the unfinished start list a nonzero run has length at most one except in the spelling of $A$, and in the definitions containing 0 their total length is covered by $B_i$. There is no zero in the private rules or finished prefix. Thus we can cover the family by the current block together with at most $2B_i+2<= f_i/100$ further positions. This includes the portion after the block and all relevant definitions. Section 14 excludes every such competitor other than the scheduled word.

#pagebreak()

#step("15.3", [Completion of a block])

The word for $Y_i$ itself occurs precisely at the displayed copies in its own block and the corresponding positions of $A$. It requires a run of exactly $m_i$ zeros flanked by ones with one further zero outside each flank. The central runs have distinct assigned lengths for different $Y$'s. Any other zero runs have length at most two, except possibly the final one which has no following 1. The previous $Y$ definitions have other central lengths and the $X$ rule has no long zero run. The indicated copies are disjoint, including at contacts of two displayed forms. All maximum families therefore act identically on them.

The scheduled score exceeds one, so the algorithm cannot terminate before this step. Intervening choices cannot continue forever. Upon making the choice, the block becomes copies of $Y_i$ with its stated connectors, containing no pair of distinct $Y$'s. The preceding prefix ends in a non-$Y$ symbol, and if $i<M$ the next separating 1 is now included at the end of the prefix. Thus the description holds inductively up to and including the introduction of $Y_M$.

#step("15.4", [The contact with $A$])

Immediately after the last of these choices, the spelling of $A$ is one contiguous piece of the start right-hand side. Its left cut is $Y_M$ followed by a different type-0 letter. That pair occurs only at the cut, since $A$ alternates and the finished prefix and all definitions contain no adjacent distinct $Y$'s. If there is a final zero suffix, the right cut is a $Y$ followed by 0. This pair also occurs only at its cut. The $X$ and $Y$ definitions contain no $Y$ and the private definitions contain no zero. Every internal pair of $A$ is a pair of distinct $Y$'s. Apply the separation observation with $A$ as one group and everything else as the other. The execution on $A$ now follows independently, so Sections 10 to 12 supply a full execution on $W$.

= 16. Exact length and grammar size

Choose $B_i$ to be exactly the sum specified above using the maximum allowed suffix. From $i=M$ down to $i=1$ take the least integer $f_i$ satisfying the displayed lower bounds and a common fixed threshold for Section 14. This threshold is independent of $W$. The number of blocks, all word lengths and all expanded connector lengths are bounded in terms of $r$ alone. By backwards induction $f_i=O_(r)(abs(A)+1)$ at these stages and the total binary length following the initial block is $O_(r)(abs(A)+1)$. This holds for its minimum sufficient initial count $f_0$ as well.

#pagebreak()

#step("16.1", [Padding and the ratio])

For every $N$ above a suitable constant times $abs(A)+1$, fix the later blocks and, with $p=0$, take the greatest $f_0$ giving length at most $N$. We use prefixes of one infinite sequence. Increasing $f_0$ by one increases the initial block length by $L_0$, $L_0+1$ or $L_0+2$. Thus the deficit is a valid choice of $p$. The size conditions still hold for all blocks. Section 11 shows that $N>= C_r n s^(1+log_r 2)$ suffices for an appropriate $C_r$.

Use a grammar for $A$ and substitute a fixed binary expansion variable for each $Y$. For a block of $f_i$ copies, keep one initial copy and apply to the first $f_i-1$ connector digits the map sending a digit to the binary spelling of its connector followed by one copy. Every image is nonempty and has length bounded in terms of $r$. This map is realized in the grammar from Section 13 simply by giving a definition to each digit image. Thus all blocks together use $O_(r)(1+log N)$ more symbols. The intervening ones and the final zeros have bounded cost. This gives the asserted grammar estimate, after increasing $C_r$ if necessary, and proves the simulation theorem.

For the corollary, use the growing-alphabet words in Sections 2 to 8 without their optional padding. Their length is $O(V^(21))$, their grammar size is $O(V^3)$, and every execution gives output $Omega(V^4/d)$ for $V=2^d$. The number of used letters is at most the grammar size, as each must appear on some right-hand side. Hence simulation is available at all lengths $N>= K_r 2^((24+3log_r 2)d)$ for a constant $K_r$ depending only on $r$. For sufficiently large $N$, choose the greatest such $d>=5$. Then
$ V=Theta_(r)(N^(1/(24+3log_r 2))), quad g(B)=O_(r)(V^3 d). $
The ratio is therefore $Omega_(r)(N^(1/(24+3log_r 2))/((log_2 N)^2))$. Given $epsilon>0$, choose a fixed $r$ large enough that $1/(24+3log_r 2)>1/24-epsilon$. The strict difference absorbs the logarithmic factor. This proves the binary lower bound. $square.stroked$

#note[The binary argument uses no external result. The parity sequence in Section 11 is the Thue-Morse sequence. Its grammar and the separation estimate used here were proved there.]

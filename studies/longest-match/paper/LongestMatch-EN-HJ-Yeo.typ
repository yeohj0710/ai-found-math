#import "style.typ": *
#import "figures.typ": example, placements
#import "references.typ": bib
#let title = "The approximation ratio of LongestMatch under different occurrence choices"
#show: article.with("en", title, [LongestMatch and the smallest grammar])

#opening([The approximation ratio of LongestMatch\ under different occurrence choices], [GRAMMAR COMPRESSION])

At each step LongestMatch chooses a longest string occurring twice disjointly in the right sides of the current grammar and replaces disjoint copies. We bound the loss for all choices of occurrences. On binary words with three runs, a complete scan from either end has bounded approximation ratio. If every maximum family of disjoint copies is equally likely at each step given the past and the chosen string, the logarithm of the worst expected ratio is of order $sqrt(log n)$. All logarithms have base two.

= 1. Model and bound

A grammar for a nonempty finite word is an acyclic list of definitions of variables by words of terminals and earlier variables. A designated start variable spells the input. The size is the sum of the lengths of all right sides, including the start rule. Write $g$ for the smallest size, $n$ for the input length and $H=1+ceil(log_2 n)$.

Begin with a single rule defining the start variable by the input. A repeat is a word of at least two current symbols with two disjoint occurrences on the right sides. Each occurrence lies in one right side. Occurrences in different right sides count as disjoint.

Choose a longest repeat and any family of at least two pairwise disjoint occurrences of it. Replace them simultaneously by a fresh variable. Give that variable the chosen word as its definition. Keep the definitions in acyclic order. Stop when no repeat remains. Ties are arbitrary.

#statement[
  *Theorem 1.* For every integer $b>=1$, put $D=2^b$ and $K=ceil(H/b)$. The output size $R$ satisfies
  $ R <= 6^K (1+48 g D^2)+2g. $
  With $b=ceil(sqrt(H))$, this gives
  $ R/g <= 2^(O(sqrt(log(2n)))) = n^(o(1)). $
  The bound is uniform over finite alphabets and all the stated choices.
]

The usual scan of each right side from the left takes a maximum disjoint family. Taking the earliest possible interval leaves at least as much space as starting later, and the same reasoning applies to the remainder. The theorem allows smaller families too.

#note[Research draft. Each proof had two independent AI readers. No human expert review or formal verification has been completed. The proof is self-contained.]

#pagebreak()

= 2. Terminal pieces

*Every selected word consists of terminals.* Suppose there is a selection containing a variable and take the earliest one. Choose one variable position in that word and call its variable $X$. Trace the two disjoint occurrences of the selected word back to the instant just after the introduction of $X$.

All intervening steps replaced terminal words. Undo one such step by expanding its fresh variable everywhere it was inserted. Neither tracked occurrence can lie in the definition being removed, which consists of terminals, since both still contain $X$. Thus they remain identical and disjoint, of length at least two.

Now undo the step introducing $X$. Neither tracked occurrence lies in its definition. Expand *every* $X$ in both occurrences to its defining word. The two resulting substrings are identical and disjoint. Each is longer than the defining word, since there was another symbol besides the designated $X$. This contradicts the choice of a longest repeat when $X$ was introduced.

#step("2.1", [Changes to the pieces])

Call each nonempty maximal stretch of terminals in a right side a *piece*. Count identical pieces separately. A step with $r>=2$ replacements of length $L$ removes the selected intervals from the pieces and keeps the nonempty components separately. It also adds one piece of length $L$, the new definition. This describes the pieces exactly, since a variable now separates the components.

Every piece spells a substring of the original input, by induction. The number $P$ of pieces grows by at most $r+1$ in this step. No variable occurrence is ever removed, so their current number is the total number $S$ of individual replacements so far.

The terminal count falls by $(r-1)L$, proving termination. Chosen lengths cannot increase. A longer repeated terminal word after this step could not use the new piece, so it would already have occurred twice disjointly before the step.

#step("2.2", [Reference joins in the input])

At most $g$ fixed joins in the input suffice to represent every substring of length at least two by an occurrence strictly crossing one of them. In a minimum grammar, remove empty values and aliases. Express each right side of length $k>=2$ by $k-1$ binary concatenations. Fix one occurrence of every used concatenation and its join in the input.

Follow the given substring down the expansion tree as long as a child contains it. Where this stops, the substring uses letters from both children. Transfer its offset to the fixed occurrence of that concatenation. In particular there are at most $g$ distinct two-letter substrings.

#pagebreak()

= 3. A packing bound for long pieces

Suppose at some instant the pieces contain no two disjoint identical substrings of length $M>=2$. Let $w>=1$ be an integer. For disjoint intervals of length $M+w$ in these pieces, the number of intervals is at most
$ g ceil((M+w)/w). $

Indeed, for each interval take a reference join crossed by an occurrence in the input, as in Section 2.2. Record the join and the number of letters before it in that occurrence, rounded down to a multiple of $w$. Equal records would give reference occurrences with starts differing by less than $w$. They overlap in at least $M$ letters. Transferring the overlap back to the two intervals in the current pieces gives a disjoint repeat of length $M$, a contradiction.

In each piece of length at least $M+w$, pack full intervals of length $M+w$ consecutively from its start. The remainder is shorter than one such interval. Hence the sum of the lengths of all these pieces is at most
$ 2(M+w) g ceil((M+w)/w). #h(12pt) "(1)" $

= 4. Replacements with a long remainder

Group chosen lengths into blocks $[a,D a)$ with $a=2D^i$ for integers $i>=0$. At most $K$ blocks occur since $2D^K>n$. They occur in descending order. Count a replacement of length $L$ in the block as *large* if its piece just before the simultaneous replacement has length at least $L+a$. Count each selected occurrence separately. Let $E$ be the total number of large replacements in this block.

Put $w=a/2$. Split the block into $2(D-1)$ intervals $[M-w,M)$. Just before the initial step of a nonempty interval there is no disjoint repeat of length $M$, by the selection rule. No definition added during the interval has length $M$ or more.

Every large replacement in the interval uses a piece of length at least $L+a>=M+w$. Its material therefore comes from pieces already of length at least $M+w$ at entry to this interval. Old pieces only split and shorten, and every new definition is too short. The large replacements use disjoint intervals in this old material as each removes its symbols.

Each uses at least $M-w$ letters. By (1), their number in the interval is at most
$ (2(M+w))/(M-w) g ceil((M+w)/w) <= 4g(2D+1), $
since $3w<=M<=2D w$. Summing over intervals yields $E<=24g D^2$.

#pagebreak()

= 5. The count across length blocks

Within one block call pieces of length at least $a$ active and let $A$ count them. Suppose a step has $r$ replacements, $e$ of them large. Each of the other $r-e$ replacements is alone in its piece, whose length is below $L+a<=2L$. Its remainders have total length below $a$. That active piece disappears. A piece supplying $k$ large replacements can add at most $k$ active pieces on balance, as it leaves at most $k+1$ components. The new definition contributes one active piece.

#example("en")
#note[Here $a=4$, $L=6$ and both displayed occurrences of #text(font: sans, weight: 600)[abcdef] become $X$. The two old pieces together keep the same number of active pieces. The new definition adds one.]

As $r>=2$, we have
$ A_"after"-A_"before" <= 1-(r-e)+e <= -r/2 + 2e. $
At block entry the active count is at most the whole piece count $P_0$. Summing the inequalities gives a bound of $B<=2P_0+4E$ individual replacements in the block.

Write $Phi=P+S$. Its increase per step is at most $2r+1<=5r/2$. Thus
$ Phi_"end" <= Phi_"start" + 5/2 B <= 6 Phi_"start" + 240g D^2. $
Starting with $Phi=1$, the geometric sum for at most $K$ blocks gives $Phi<=6^K (1+48g D^2)$. At termination pack disjoint pairs from the start of every piece. No two packed pairs agree, so there are at most $g$ of them by Section 2.2. At most one letter per piece remains. This gives $R<=S+2g+P$, proving the theorem. #h(3pt) $square.stroked$

= Occurrence choices

Sections 6–10 consider families of *maximum cardinality*. The usual left scan is one such choice. Uniform placement gives all such families the same probability, conditional on the past and the chosen word. Choices among longest words may still depend on the past.

Under worst or uniform maximum placement we obtain matching orders for the logarithm of the worst ratio or the worst expected ratio, respectively. We use a three-run family in which the difference between two run lengths can split into two shorter runs.

#pagebreak()

= 6. Binary words with three runs

Set $W=sqrt(2 log n)$. Consider the words $a^u b^v a^w$ with $u,v,w>=1$ and $u+v+w=n$.

#statement[
*Theorem 2.* The largest $R/g$ on these words over all maximum placements is $Theta(2^W/W)$. A complete scan from either end gives $R/g=O(1)$ on all of them, even if the direction varies between steps.

*Theorem 3.* Put $N=floor(n/6)$ and $s=floor(sqrt(log n)/5)$. For every sufficiently large $n$, uniform placement on
$ a^(3N) b^(n-5N) a^(2N) $
gives $R>=2^s$ with probability at least $1-2^(-s)$.
]

Here $g=Theta(log n)$. Repeated doubling and binary expansion suffice for the upper bound. A definition of length $l>=1$ increases the maximum expansion length so far, initially one, by a factor at most $l<=2^l$. This proves the lower bound after empty definitions are removed.

#step("6.1", [The two independent sets of run lengths])

All selected words contain only terminals. The transitions $a b$ and $b a$ occur just once each at the start. Neither can be in a repeat, and a replacement of a power of one letter creates neither transition, including in the new definition. Thus every move on one letter uses its longest eligible power and leaves the other letter's run lengths unchanged. The algorithm cannot finish while either letter still admits a move.

For one letter keep the positive lengths of its maximal runs in all right sides, counting multiplicities. Let $h,t$ be the two largest lengths, with zero for missing entries. Two disjoint copies use one run or two, so the length to use is
$ l=max(floor(h/2), t) $
if $l>=2$. Otherwise the letter is finished. A maximum family takes $floor(x/l)$ copies in each run of length $x$. The definition adds one run of length $l$.

- If $h>=2t$, then $l=floor(h/2)$. The largest supplies two copies, leaving at most one letter. Every other supplying run has length $l$ and vanishes. The maximum drops to $l$.
- If $h=t$, all runs of length $h$ become one of that length.
- If $t<h<2t$, call the move a *split*. The runs of length $t$ become one of length $t$. The largest supplies one copy and can leave any nonnegative lengths $x,y$ with $x+y=h-t$, omitting zeros. The maximum drops to $t$.

#pagebreak()

= 7. The upper bound on three runs

#placements("en")
#note[In a split with $h=13$ and $t=8$ both placements replace two copies. At the top five letters remain together. At the bottom the remainder splits into lengths two and three.]

Write $J$ for the number of moves, $P$ now for the total number of runs and $S$ for the total number of variable occurrences on all right sides. In a move with $r$ replacements, $P$ grows by at most $3-r$. A split affects $r$ runs and returns at most three. Halving affects $r-1$ runs and returns at most two. The equal case returns one for $r$. Hence $S<=3+3J$ and $P<=3+J$. Every final run has length at most three, giving
$ 2J<=R<=S+3P=O(1+J). $

For a complete directional scan a split leaves one remainder $h-t<h/2$. In all three cases the sum of $floor(log x)$ over run lengths $x$ drops by at least one. Thus $J=O(log n)$, proving the directional assertion.

#step("7.1", [Counting splits by the largest length])

For any maximum placements there are at most $2(1+log n)$ halvings by monotonicity of each maximum. The equal case decreases $P$ by at least one. Each other case increases it by at most one. We need only bound splits.

Set $K=ceil(W)$ and $A_(K+1)=2$, $A_i=2^i A_(i+1)$ for $i=K,dots,1$. Then $A_1=2^(1+K(K+1)/2)>n$. For each letter, group moves by the current maximum in $[A_(i+1),A_i)$. In interval $i$ the sum of $h-t$ over splits is at most $A_i$, since these are actual drops of the maximum. Hence at most $2^i$ split remainders of length at least $A_(i+1)$ appear.

Give each run an identity. Keep one when equal lengths coalesce. In a halving keep the largest identity for the new definition, dropping any others merged into it. A leftover letter cannot split. In a split retire the largest identity, assign new ones to the remainders and keep one length-$t$ identity for the definition. Lengths never grow along an identity.

Each split uses up an identity present at entry or one of the $2^i$ possible qualifying births. For $p_i$ runs of length at least two at entry and $B_i$ splits, including empty intervals,
$ B_i<=p_i+2^i, quad p_(i+1)<=p_i+B_i<=2p_i+2^i. $
Starting at $p_1<=2$ gives $p_i=O(i 2^i)$ and $J=O(K 2^K)$. Divide the size bound by $g$.

#pagebreak()

= 8. A schedule of successive splits

Fix $m>=30$ and form the positive integers
$ h_(m+1)=3, quad h_(m+2)=dots=h_(2m+2)=1, $
$ h_i=h_(i+1)+h_(2i+1)+h_(2i+2) quad (i=m,m-1,dots,1). $
They strictly decrease through index $m+1$. To allow the prescribed placements we verify $h_i<2h_(i+1)$ for $1<=i<=m$. For $i>=2$ with $2i+2<=m$,
$ h_(i+1)-h_(2i+1)=sum_(j=2i+3)^(4i+2) h_j > h_(2i+3)+h_(4i+5)+h_(4i+6)=h_(2i+2). $
The sum has $2i>=4$ terms, so monotonicity suffices. For $2i+2=m+1$ the same sum is $2i>3$. If $2i+1=m+1$ the two children sum to four and $h_(i+1)>=5$. For larger $i$ their sum is two and $h_(i+1)>=3$.

For $i=1$, expanding $h_2$ and $h_4$ reduces the claim to $h_6>h_9+h_10$. Expanding from 6 to 9 and 10 to 13 reduces it to
$ sum_(j=14)^18 h_j > sum_(j=21)^26 h_j. $
Indeed $h_14-h_21=sum_(j=29)^42 h_j > h_26$ since $h_26=h_29+sum_(j=53)^58 h_j$. The other four comparisons follow by monotonicity.

Begin with $a^(h_1)b^v a^(h_2)$, $v>=1$. Just before local move $i$ on $a$ the lengths are $h_i,dots,h_(2i)$. In the largest run take the length-$h_(i+1)$ occurrence leaving lengths $h_(2i+1)$ and $h_(2i+2)$. Use the second run exactly. This is a maximum family and gives the list for the next move. Thus there are at least $m$ moves.

#step("8.1", [The length required])

Put $U=2m+2$. Telescoping gives $h_i=3+sum_(j=2i+1)^U h_j$ for $i<=m$, and the upper inequality holds later too. Expanding gives an upper bound on $h_1$ of three times the number of chains $1=i_0$, $2i_(q-1)<i_q<=U$ for $1<=q<=l$, over all $l>=0$. Put $d_q=i_q-2i_(q-1)>=1$. Then $sum_(q=1)^l 2^(l-q)d_q<=U$. The boxes $product_q (d_q-1,d_q]$ are disjoint inside this nonnegative real simplex. Rescaling its coordinates gives
$ h_1<=3 sum_(l>=0) U^l/(l! 2^(l(l-1)/2)). $
The unit simplex has volume $1/l!$ by ordering the coordinates of the unit cube and taking differences. The empty chain contributes one.

Take $m=floor(W 2^W/128)$ for sufficiently large $n$. Then $U<=W 2^W/32$. Factor $2^((W-3)l)$ out of $U^l$. The exponent $(W-3)l-l(l-1)/2$ is at most $(W-5/2)^2/2$. The remaining exponential series has argument $U/2^(W-3)<=W/4$. Thus
$ h_1<=3 times 2^((W-5/2)^2/2) exp(W/4)=o(n). $
Use $v=n-h_1-h_2$. Since $R>=2m$, this proves Theorem 2. #h(3pt) $square.stroked$

#pagebreak()

= 9. Uniform maximum families

Use $N,s$ of Theorem 3 and put
$ M=2^s, quad epsilon=M^(-4), quad delta=epsilon^2/2, quad A=3N, quad T=A delta^s. $
For sufficiently large $n$, $T>100 epsilon^(-2)$ and $T delta>100 epsilon^(-1)$ since $A>=n/4$ and $log n>=25 s^2$. Follow only the $a$-runs. Stop the analysis after $M-1$ successful splits, when the largest length drops below $T$, or at the first failed split as defined below.

#step("9.1", [Separation under halving])

Track runs of length at least two. Each has a birth length $z$ and current length $floor(z/2^r)$ for some integer $r>=0$. Initially $z$ is the run length. Halving increments $r$ on the largest identity. A split retains the second identity for the definition and creates new ones for the remainders with their current lengths. The following bounds exclude ties while the analysis continues.

Require distinct tracked identities with birth lengths $z,z'$ to satisfy
$ abs(z-2^k z')>=epsilon max(z,2^k z') quad (k in ZZ). #h(12pt) "(2)" $
The initial $3N,2N$ satisfy (2) for $epsilon<1/4$. Apply (2) after rescaling by the respective powers of two, also allowing one more doubling of the second number. Rounding costs at most three. For the two largest lengths $h,t$ with $h>=T$, we obtain
$ h-t>=epsilon h/2, quad abs(h-2t)>=epsilon h/2. $
Similarly no two lengths at least $T delta$ can agree.

#step("9.2", [Success of a split])

We maintain at least two tracked runs and a minimum length at least $delta$ times the largest. This holds initially. When $h>2t$, the separation guarantees that halving leaves the same identity strictly largest. The others do not change.

In a split the runner-up $t$ is distinct from all other lengths by (2) and the minimum bound. Write $G=h-t$. The choice in the largest is uniform over $G+1$ placements, since the only other occurrence in the packing is the whole second run. Thus $x$ is uniform on $0,dots,G$ and $y=G-x$. Call a split successful if
$ x,y>=epsilon G $
and (2) continues to hold, including the new identities. The two lengths are then at least $delta h$ by separation. The minimum bound persists, and the tracked count increases by one. The largest remains eligible whenever it is at least $T$.

#pagebreak()

= 10. The probability of many splits

We have $G>=epsilon T/2>=1/epsilon$. The probability of a remainder below $epsilon G$ is at most $4 epsilon$. For positive lengths up to $n$ it suffices to check (2) for $abs(k)<=H$. Reversing the order of the pair amounts to replacing $k$ by $-k$ after rescaling.

For a new length $x$ and old length $z'$, failure at fixed $k$ implies $2^k z'<=2G$ and $abs(x-2^k z')<2 epsilon G$. This excludes at most $4 epsilon G+1$ integers. The same bound works for $y$ and for comparing the two new lengths to each other. In the latter case the expression inside the absolute value is $x-2^(k) (G-x)$, with slope at least one. Each test fails with probability at most $5 epsilon$.

There are at most $M+1$ tracked identities before and after the splits in the analysis, up to a failure. Sum over the comparisons involving a new length, the choices of $k$ and at most $M-1$ split trials. The probability of any failure is at most
$ 100 H M^2 epsilon<=1/M $
for sufficiently large $n$, since $H=O((s+1)^2)$. Conditional bounds suffice. Intervening moves on $b$ do not affect them.

#step("10.1", [Successive thresholds])

We show that dropping below $T$ without failure forces enough splits. Consider the earliest passages of the largest length below $A delta^j$, $j=1,dots,s$. Take the initial state as passage zero.

At passage $j-1$ the minimum is at least $A delta^j$. For passage zero this holds initially. Otherwise, just before crossing the preceding threshold the maximum is at least $A delta^(j-1)$. Each retained or newly created length that is tracked is at least $delta$ times this old maximum. Indeed a halved largest stays larger than the previous second, and a successful split satisfies this bound directly.

Of the $p$ identities at passage $j-1$, at least $p-1$ have been removed by a split by passage $j$. Any one not removed must have been halved. A halved identity stays the unique largest until it is split, so at most one such identity can remain. Hence the count at passage $j$ is at least $2p-1$.

From the initial two, passage $s$ would give at least $2^s+1=M+1$ identities, requiring at least $M-1$ successful splits. The process is finite and cannot finish on $a$ above the threshold. Thus outside the failure event there are at least that many splits in any case, and $R>=2(M-1)>=M$. This proves Theorem 3. #h(3pt) $square.stroked$

#pagebreak()

= 11. Comparison of the bounds

Let $rho(n)$ maximize $R/g$ over inputs of length $n$, ties and maximum placements. Let $rho_("unif")(n)$ maximize the expected ratio with uniform placement over inputs of this length and rules for choosing a longest word. Since $g$ is fixed by the input, the expectation is taken over placement and any other internal randomness.

#statement[
*Corollary.* Maximizing over all finite alphabets, or over inputs from any fixed alphabet of size at least two,
$ log rho(n) = Theta(sqrt(log n)), quad log rho_("unif")(n) = Theta(sqrt(log n)). $
]

Theorem 1 supplies both upper bounds. Theorem 2 supplies the worst-placement lower bound on just three runs. For the other lower bound, Theorem 3 gives expected size at least $(1-2^(-s)) 2^s$ on a word of grammar size $O(log n)$. Taking logarithms proves the claim. The order for worst placements persists if subfamilies of size at least two are allowed.

#step("11.1", [The left scan])

A word can have a unique longest repeat yet admit different maximum placements. The distinction matters in the classic global algorithm of Charikar et al. \[1\], which scans the other right sides from the left. Its upper bound follows from Theorem 1. Our lower bounds use the freedom to place one occurrence in the interior of a run. Theorem 2 gives a constant ratio for the left scan on *all* three-run inputs considered here. The growth rate for that scan on general inputs remains open in this work.

= Prior work

Charikar et al. \[1\] give the general bound $O((n/(log n))^(2/3))$ for global algorithms and the lower bound $Omega(log log n)$ for LongestMatch. The terminal-piece property from their analysis is proved in Section 2. A longest disjoint repeat meets their maximality condition. See \[2\] for the approximation questions and \[3\] for unary inputs. The inputs of Sections 6–10 use two letters. The proofs are self-contained.

#references(bib("en"))

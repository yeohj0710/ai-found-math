#import "style.typ": *
#import "references.typ": references
#show: article.with(
  title: "Common cuts and the approximation ratio of Re-Pair",
  short: "Common cuts and the approximation ratio of Re-Pair",
)

#front[Common cuts and the \ approximation ratio of Re-Pair]

#lead[Abstract]
We bound the size of the grammar produced by Re-Pair by
$O(g n^(2\/5)(1+log n)^(4\/5))$, where $g$ is the smallest grammar size for
a word of length $n$. For $g=n^(o(1))$ the output size itself is $n^(o(1))$.
We also bound the tokens left by byte-pair encoding on weighted words.
The proof compares copies of the same grammar variable. It locates the
steps at which a cut survives in one copy and disappears in another.
The drop in score over a range of steps bounds the weight of earlier pair occurrences missed by a later merge. A separate count handles the exceptions caused by overlapping matches.

= #tag[1]Grammar size

A straight-line grammar has one nonempty production per variable, acyclic
dependencies and a designated start variable. Its size is the sum of the
lengths of all right-hand sides, including the start production. Write $g$
for the smallest size for the input word.

Re-Pair #citekey(1) replaces a most frequent adjacent pair $X Y$ by a fresh
symbol $Z$ and records $Z -> X Y$. At exhaustion the remaining word forms
the start production. Count either a maximum set of disjoint matches or all
matches with overlaps, using one convention throughout. Always replace
disjoint matches by scanning from left to right.

#panel[
  #lead[Theorem 1]
  For every nonempty word of length $n$ over any finite alphabet the
  ratio of the output size to $g$ is
  $ O(n^(2\/5)(1+log n)^(4\/5)). $
  Ties are arbitrary. Exhaustion means that the largest count is below
  two, using either count for this test. The result also holds for the
  maximum-frequency substring rule of Section 11. In all these cases the
  size itself is at most
  $ exp(O(sqrt(ln(2n) ln(2g)))). $
]

#pagebreak()
= #tag[2]Weighted pair merges

Charikar et al. #citekey(2) proved a general $O((n/(log n))^(2\/3))$ upper
bound for global algorithms. Their Re-Pair variant can substitute a longer
substring. Bannai et al. #citekey(3) give a binary lower bound
$Omega((log n)/(log log n))$ that applies also to the pair rule.
Theorem 1 improves the upper exponent for Re-Pair. The exact order remains open.

== The training words

Byte-pair encoding (BPE) can operate on a list of words with weights given
by their counts #citekey(5). Let $S_i$ be a finite nonempty list of nonempty
words with positive real weights $a_i$. Use a common grammar with one
designated output variable per word. Equal words may share an output. Let
$g$ be the smallest total size, counting each production once. Write $L$
for the sum of the lengths of the distinct input words and $D=1+log_2 L$.

A pair's score is the sum of its counts inside the words, each multiplied
by that word's weight. Fix one of the two counting conventions of Section 1.
Select an occurring pair of maximum score, with ties arbitrary. Replace its
disjoint matches from the left inside each word by one common fresh symbol.
No match crosses a word boundary. Stop after any desired number of steps or
when all words have length one.

Write $T_(j,i)$ for word $i$ after $j$ steps, $T_(0,i)=S_i$, and $T_j$ for
the list. Exclude the one token that must remain in each word. Set
$ E_j=sum_i a_i(abs(T_(j,i))-1), quad N=E_0. $

#panel[
  #lead[Theorem 2]
  For every executed budget $j>=1$, with an absolute constant $C$,
  #display(1)[$ E_j <= C N g^(5\/2) D^2 j^(-3\/2). $]
  If $g=j^(o(1))$ as $j$ grows, then $E_j/N$ eventually falls below every
  fixed inverse power of $j$.
]

We first prove a bound on $E_j$ in terms of earlier scores. Section 9
derives #num(1) and the polynomial ratio. Section 10 uses the same bound
again with a shorter summation interval to handle small grammars.

#pagebreak()
= #tag[3]The initial length estimate

Let $f_j$ be the maximum score at $T_j$, with an empty maximum equal to zero.
The scan attains the disjoint count. Matches of a pair of unequal symbols
cannot overlap. A run of $b$ identical symbols gives $b-1<=2 floor(b/2)$
matches with overlaps. Thus the total weight of the copies created at step
$j$, from $T_j$ to $T_(j+1)$, is $E_j-E_(j+1)$ and lies between $f_j/2$
and $f_j$.

No adjacency between old labels is created. For a new pair involving the
fresh label, fixing one place where it occurs in the pair bounds even the
overlap count by the number of new tokens in each word. Hence $f_j$ never
increases. Summing the last half of the drops gives
#display(2)[$ j f_j <= 4 E_(floor(j/2)). $]
Also $j<=L$ since each step saves at least one token among the distinct words.

== Replay between surviving cuts

Identify each cut between tokens, including a word end, by its offset in
the input. A removed cut never returns. On a block whose outer cuts survive,
replay the fixed substitution list in isolation. This reproduces its history
#citekey(6). At each scan neither cut is crossed, so the inside is processed
from its first token. This applies between any two stages, also for equal
symbols. In particular distinct labels have distinct raw spellings. Once
the isolated spelling has become a single token, it admits no further merge.

Binarize a smallest grammar with $O(g)$ symbols and keep reachable variables.
For $k>=2$, a raw factor of length $k$ crosses a join of a binary rule after
descending through children as far as possible. The rule and offset determine
the factor. Thus there are $O(g k)$ such factors. Letters obey the same bound.

Pair the tokens in each $T_(j,i)$ from the left. Their pair weights sum
to at least $E_j/2$ since $floor(m/2)>=(m-1)/2$. Pairs of a fixed raw
spelling have the same labels by replay, so have weight at most $f_j$ in
total. Those longer than $K>=1$ use disjoint raw intervals of total weight
in letters at most $2N$ in initially nonsingleton words. Hence
$ E_j <= 4 N/K + C_0 g K^2 f_j. $
Take $K=c sqrt(j/g)$ so the second term is at most
$E_(floor(j/2))/16$ by #num(2). For $K<2$ use $E_j<=N$. Otherwise use
$floor(j/2)>=j/3$ and induction on $j$ to get
#display(3)[$ E_j <= C_1 N sqrt(g/j) quad (j>=1). $]

#pagebreak()
= #tag[4]A symbol that occurs three times in a row

Call $X$ a *cube label* if three consecutive $X$ tokens occur in a word at
some stage. A *special step* creates a label with raw spelling equal to two
or three copies of the raw spelling of a cube label. These definitions use
the complete execution. They do not require the triple to be present at the
step that creates the new label.

#lead[Lemma 3] There are $O(g D)$ cube labels and $O(g D)$ special steps.

== A record in the original grammar

For a witness $X^3$ let $p$ be the raw length of $X$. Descend to a binary
grammar join crossed by the witness. Record the rule, the integer $h>=0$
with $B=(9/8)^h<=p<(9/8)B$, and $floor(4l/B)$, where $l$ is the number
of letters of the witness left of this join. Since $l<=3p$, there are only
a bounded number of choices for the last entry. There are $O(g D)$ records.

Consider two witnesses with the same record and periods $p,q$. In the fixed
rule their left endpoints differ by less than $B/4$, so their overlap is
at least $3 min(p,q)-B/4>=p+q$. Their infinite periodic extensions agree
in both directions. Indeed the $p$-periodic sequence agrees with its shift
by $q$ over $p$ positions. It is therefore also $q$-periodic, and agreement
over $q$ positions suffices.

== The same period at different stages

Let the witnesses be $X^3$ at time $s$ and $Y^3$ at time $s'>=s$. Repeat
the isolated histories of one copy of each spelling periodically up to $s$.
The seams survived in the finite witnesses. The periodic token sequences
agree up to a shift at every stage by induction. For an unequal pair there
is no choice of phase and no match crosses a seam. For a self-pair on a
nonuniform periodic sequence, each run is finite and is paired from its left
end. A run meets at most one seam, so the pairing there is realized on
consecutive copies. In the uniform case, if the symbol is doubled, each
copy has an even count. Otherwise the isolated scan on two copies would
cross their seam. Either phase gives uniform output.

At $s$ all tokens on the first side are $X$. The other copy consists only
of $X$ tokens too. Since $q<2p$ it consists of one $X$. This cannot change
before $s'$, so $Y=X$. The record determines the label. Each such label
allows at most two special steps by uniqueness of raw spellings. #endproof

#pagebreak()
= #tag[5]The last rule with three common cuts

Fix $j>=1$ with $E_j>0$. Call time $j$ final for this count. An internal
cut of $T_(j,i)$ has weight $a_i$. Their total weight, called mass below,
is $E_j$. A given ordered pair at such cuts has total mass at most $2 f_j$,
including overlapping occurrences.

Give each distinct output a dedicated start by a unit rule used by no
other variable. This adds only $O(g)$ symbols. A cut at an offset in a
variable $V$, possibly at its end, is *common* at a given time if it
survives at this offset in every occurrence of $V$ in all expansion trees.
Commonness can only be lost. If two cuts are common, then every surviving
cut between them in one copy is common, by replay. Thus common cuts form
a consecutive sublist of the surviving cuts in a copy.

== Assigning a cut only once

For a final internal cut $b$ let $b^-,b^+$ be the immediately preceding and
following final cuts, allowing word ends. Start at the dedicated start,
where all three are common. Descend into a child containing the full interval
$[b^-, b^+]$ whenever the three cuts are common there. A terminal rule cannot
contain two tokens. In the stopping rule $V$ the three cuts are common, so
a representative copy gives the correct pair of labels in every copy.

If the interior of the interval crosses a join of $V$, at most two surrounding
pairs per join are possible. The two-token windows in the representative
start at successive boundaries. Otherwise the triple is in a child $U$,
but some cut of the triple is not common there. If $b$ is common in $U$,
it must be the first or last common cut of $U$, giving at most two choices
per reference. These cases cost $O(g f_j)$ together.

== The two remaining lists

Fix one reference to $U$ in $V$. In a representative of $V$, list the
final cuts inside that occurrence of $U$, allowing ends, which are common
in $V$ and not common in $U$. This gives at most two consecutive lists
of final cuts. Indeed, the restrictions to $U$ and to common cuts in $V$
are intervals in the list of cuts. Removing the common sublist of $U$
leaves at most two intervals. Every remaining cut assigned here belongs
to one of them. At time zero all the listed offsets were common in $U$.

#pagebreak()
= #tag[6]Cuts lost during a phase

Divide the steps $0,...,j-1$ into consecutive groups called phases. A listed
cut survives in the representative at time $j$, yet at some step it ceased
to be common in $U$. Group the cuts by the phase of that first loss.

#lead[Lemma 4]
Within each list the cuts that lose commonness in one phase form at most
two consecutive pieces. Each piece contributes at most two pair types at
its ends. A phase of one step contributes only these end types unless the
step is special. For a special step taken alone, each piece contributes
$O(D)$ types in all.

At any time the offsets still common in $U$ form a consecutive sublist.
Two such common cuts bracket identical histories so far, and all listed
cuts survive in the representative. Thus each phase removes at most the
two ends of the former sublist. For the first and last cut of a removed
piece, count a pair only if the cut was assigned to this reference. Its
three-cut window is then common in $V$. At every interior cut of the
piece both of its immediate final neighbors were common in $U$ at the
start of the phase.

== What a single step can do

Suppose a single step crosses an interior cut of the piece in another
copy of $U$. Its adjacent tokens just before the step are the same in
the representative, since the neighboring final cuts are common in $U$
until then. An unequal pair would also merge there. For $X X$ a different
pairing requires a run of three or more $X$ tokens in some copy. This
step is special.

Write the cuts of the piece as $b_1<...<b_h$ with $h>=3$. The interval
from $b_1$ to $b_(h-1)$ just before the step consists of $X$ tokens only.
Otherwise a non-$X$ token there fixes the pairing at $b_(h-1)$ in every
copy, since the whole interval from $b_1$ to $b_h$ agrees. Both endpoints
of the shorter interval survive to time $j$ in the representative.

Replay on that uniform interval has $O(D)$ distinct adjacent pairs. Track
a uniform prefix and an initially empty tail. Any step other than doubling
the prefix label can use at most its last token, consuming a tail token,
so tail length cannot grow. Doubling a prefix of length $l$ keeps
$floor(l/2)$ equal tokens and adds at most one leftover. At most $O(D)$
doublings occur before the prefix has fewer than two tokens and may be put
in the tail. Count the uniform pair, pairs meeting the tail and at most
three cuts outside the interior of this interval. #endproof


#pagebreak()
= #tag[7]How much a phase can miss

Consider a phase of nonspecial steps beginning at $s$ and put $F=f_s$.
A selected pair with overlapping occurrences would make its step special.
Thus at every step $r$ of this phase the created tokens have mass exactly
$f_r$, under either scoring convention.

Expand the two children of the new label of step $r$ back to time $s$.
Their concatenation is a word $P$ of time-$s$ tokens. The division between
the children singles out an adjacent pair $X Y$ at a fixed offset of $P$.
The copies created at $r$ occupy disjoint time-$s$ intervals spelling $P$.
Call the sites of $X Y$ at the indicated offset in them *successful*.

#lead[Lemma 5]
Suppose $f_r>F/2$. The final cuts assigned to interiors of pieces for
this phase, with first loss of commonness at $r$, have mass at most
#display(4)[$ 2(F-f_r). $]

== Identifying a missed site

Take one such cut $b$ in an actual copy of $V$. In a copy of $U$ that
loses this cut at $r$ it is a successful site. At time $s$ the whole
interval between its two final neighbors agreed in all copies of $U$, by
Lemma 4. So the actual cut also had pair $X Y$ at time $s$. It cannot
itself be successful, since it survives.

Suppose the actual site shares a time-$s$ token with a successful one.
Then $X=Y$ and the successful site is shifted by one token. Its full
occurrence of $P$ merges into a single token, so it cannot cross any of
$b^-, b, b^+$. It touches a token next to $b$. Thus it abuts $b$ on one
side and lies inside $[b^-,b^+]$. Translating this occurrence one token
towards $b$ stays inside the same window, since there is a token on the
other side. The translate is precisely the interval occupied by $P$ in
the other copy, by the fixed offset.

By agreement on the window, $P$ agrees with its own one-token shift.
Hence $P=X^k$ with $k>=2$, and a triple of $X$ occurs at time $s$.
If $k>=4$ the successful copies together give at least $2 f_r>F$ disjoint
matches of $X X$. If $k=2,3$ the step is special. Both are impossible.

Among all sites of $X Y$ sharing no token with a successful one, select at
least half the mass disjointly by taking alternate starts within each word.
Together with the successes their disjoint mass is at most $F$. Subtract
$f_r$ and double. Each actual final cut is assigned once, and distinct cuts
of a word give distinct earlier sites. This proves #num(4). #endproof

#pagebreak()
= #tag[8]The count across all phases

If $f_r<=F/2$, the argument identifying the actual pair $X Y$ still applies.
Counting all its sites charges at most $2 F$ to step $r$. We use this weaker
bound only in a range with low scores.

#panel[
  #lead[Proposition 6]
  For every integer $0<=u<=j$ and $1/j<=epsilon<=1/2$,
  #display(5)[$ E_j<=C_2 ((g u+g D/epsilon+g^2 D^2) f_j+epsilon E_u). $]
  The constant $C_2$ is absolute and common to all inputs.
]

Give each of the first $u$ steps its own phase. Do the same for every
special step. For the remaining steps, divide the scores from $E_u$ down
to $E_u/j^2$ into consecutive ranges of ratio $1+epsilon$. Give lower
scores a single further range. Indeed $f_r<=E_r<=E_u$ for $r>=u$ even
with overlaps, by counting all adjacent sites. The case $E_j=0$ is
immediate, so we may assume $E_u>0$.

Scores are nonincreasing. Since $ln(1+epsilon)>=epsilon/2$ and $j<=L$,
there are $O(D/epsilon)$ ranges. Separating the special steps splits a
range at most once per such step. This yields $O(u+g D+D/epsilon)$ phases.
There are $O(g)$ references. Lemma 4 gives $O(g f_j)$ mass for ends of
pieces per phase. The $O(g D)$ special steps contribute at most
$O(g^2 D^2 f_j)$ in total. This includes their interiors.

In an ordinary range, $F<=(1+epsilon) f_r$ within a phase, so #num(4)
costs at most $2 epsilon f_r$ per step. These scores are actual drops and
sum to at most $E_u$. For the low range use at most $2 E_u/j^2$ per step,
hence at most $2 epsilon E_u$ in all. Adding the costs of Section 5
proves #num(5). #endproof

== Example of a missed site

Give the words $a b c d$, $z a$, $z a b$, $z a b c$, $z a b c d$
weights $1,1,1,1,8$. Grow a token from $z$ by appending $a$,
$b$, $c$, $d$ in turn. The successive maximum scores are
$11,10,9,8$. At time zero the pair across the third merge's cut is $b c$.
Nine units of its mass lie in successful copies of $z a b c$. The unit
in $a b c d$ survives. A rule for $a b c d$ can occur both as an
output and inside $z a b c d$. The cut between $b$ and $c$
ceases to be common at the third step.


#pagebreak()
= #tag[9]The polynomial bounds

The two terms in #num(5) control different costs. Narrower score ranges
lower the mass of missed sites and increase the number of phase ends.
The index $u$ lets us treat an initial part of the execution exactly.

== The weighted excess

Consider $j>=B g^2 D^2$. Choose
$ u=floor(c j/g), quad epsilon=A g D/j. $
First take a small absolute $0<c<1$ and a large $A>=1$, then take $B$
sufficiently large. This ensures $u>=c j/(2g)$,
$1/j<=epsilon<=1/2$ and
$ 4 C_2 (c+1/A+1/B)<=1/16. $
The three parts of the coefficient of $f_j$ in #num(5), before $C_2$,
are at most $c j,j/A,j/B$ respectively. Apply #num(2). The last term
uses #num(3) at $u$, giving
$ epsilon E_u <= (A g D/j) C_1 N sqrt(g/u)
    = O(N g^2 D j^(-3\/2)). $
We have proved
#display(6)[$ E_j <= E_(floor(j/2))/16+O(N g^2 D j^(-3\/2)). $]

For $1<=j<B g^2 D^2$, the right side of #num(3) is at most
$C_1 B N g^(5\/2)D^2 j^(-3\/2)$, since the extra factor needed is
$j/(g^2 D^2)$. In the other range use induction on $j$ in #num(6).
Since $floor(j/2)>=j/3$, the first term costs at most $3^(3\/2)/16<1$ of the inductive bound. Taking the absolute constant sufficiently large proves #num(1).
#endproof

== The size of a single grammar

For one word of weight one, $N=n-1$ and $L=n$. Extend the chosen pair
rule all the way to one token in $R$ steps, allowing matches that occur
only once. When $R>=2$, each remaining step at time $floor(R/2)$ removes
at least one token. Therefore
$ R/2<=E_(floor(R/2))<=C n g^(5\/2) D^2 (R/3)^(-3\/2). $
Raising the resulting inequality for $R^(5\/2)$ to power $2/5$ yields
$R=O(g n^(2\/5) D^(4\/5))$. The cases $R<2$ are immediate.

Once the largest disjoint count is at most one, that remains true by the
fresh-symbol argument in Section 3. Every subsequent step removes exactly
one token. At either exhaustion test, stopping at $j$ therefore costs
$2j+1+(R-j)<=2R+1$. This proves the polynomial ratio for pairs. #endproof

#pagebreak()
= #tag[10]Small grammars

We give the quantitative estimate behind the second part of Theorem 2.
Write $ell(x)=max(0,ln x)$. For absolute $a,K>0$ we claim
#display(7)[$ E_j<=N G(j), quad G(j)=exp(-a (ell(j/(2g)^K)^2)/(ln(2g))). $]

In dependency order a rule of length $l$ increases the largest expansion
length seen so far, starting at one, by a factor at most $l<=2^l$.
There are at most $g$ distinct outputs, so $L<=g 2^g$ and $D<=3g$.

For $j>=B g^5$ choose new absolute constants $c,A,B$ and set
$ v=floor(j/(4g)), quad u=floor(c j/g^2), quad epsilon=A g^3/j. $
With $0<c<1$ small, $A>=1$ large and then $B$ large, we have $v>=j/(8g)$,
$u>=c j/(2g^2)$ and $1/j<=epsilon<=1/2$. Summing just the last $v$ drops
gives $f_j<=2 E_(j-v)/v<=16g E_(j-v)/j$. Substitution in #num(5) gives
the coefficient $16 C_2(c+3/A+9/B)$ or less for $E_(j-v)$. Make it at
most $1/8$. With $A'=C_2 A$ this yields
#display(8)[$ E_j <= E_(j-v)/8 + A' g^3 E_u/j. $]

Choose $K$ so that $(2g)^K$ exceeds both $B g^5$ and $(8 A' g^3)^2$
for all $g>=1$. Up to that threshold #num(7) follows from $E_j<=N$.
For $1<=i<=j$, factor the difference of the squares of the two positive
parts to obtain
$ ln(G(i)/G(j))<=2a ln j ln(j/i)/ln(2g). $
At $i=j-v$ use $ln(j/i)<=1/(2g)$ and $ln j<=3g ln 2$ to get at most
$3a$. At $i=u$ use $ln(j/i)<=ln(2g^2/c)<=C_3 ln(2g)$. Take $a$ small
enough that $e^(3a)<=2$ and $2a C_3<=1/2$. Thus $G(j-v)<=2G(j)$ and
$G(u)<=sqrt(j) G(j)$. Since $A' g^3/sqrt(j)<=1/8$ above the threshold,
induction in #num(8) proves #num(7). For $g=j^(o(1))$ we have
$ln(2g)=o(ln j)$, giving the stated decay. #endproof

For one word and $R>=2$, $1<=E_(floor(R/2))<=n G(floor(R/2))$ gives
$ ln R <= ln 3 + K ln(2g) + sqrt(ln n ln(2g)/a). $
Use $g<=n$ from the literal grammar and the cost bound $2R+1$. The output
size is $n^(o(1))$ when $g=n^(o(1))$. #endproof


#pagebreak()
= #tag[11]The maximum-frequency substring rule

Start with the sole production for the input word. Score every substring
of length at least two by summing its disjoint counts over all right-hand
sides. Choose any substring $P$ of maximum score $f>=2$. Replace disjoint
matches from the left on each right-hand side by a fresh variable and record
a rule for $P$. An empty maximum is zero. Stop when no choice remains.

Choosing a longest such $P$ at maximum frequency gives the Re-Pair variant
of #citekey(2), Section VI.G, with the left-to-right convention of
#citekey(3), Section 3.3. The maximality test in #citekey(2), conditions M1 to M3, compares a
repeated substring of length at least two with *all* strictly longer
substrings in the grammar. It passes if every one has smaller disjoint
frequency. A longest frequency maximizer therefore passes. Conversely a
shorter maximizer fails because of that longest one.

== Why recorded rules stay fixed
The maximum over all substrings equals the maximum over adjacent pairs.
Every disjoint copy of a substring supplies a disjoint copy of each internal
pair. We maintain that every pair inside a non-start rule has disjoint
count one globally. Initially there are no such rules.

By the invariant, $P$ occurs only in the start. Each of its internal pairs
already has $f$ disjoint matches there within the chosen copies. No occurrence
disjoint from those copies can remain. Two disjoint matches within $P$ itself
would have supplied at least $2 f$ in the start. Substitution creates no new
adjacency of old symbols. Thus every pair of the new rule now has global
disjoint count one, and earlier pairs retain that property.

== A simulation by legal pair steps
Let $q=abs(P)$. If $P$ contains a pair of different symbols, that pair has
exactly $f$ occurrences, all at the designated offset in the chosen copies.
First replace it. Extend the fresh token through the rest of $P$, one
neighbor at a time in the same order in every copy. At each step there are
exactly $f$ matches because the current fresh token occurs only in the copies.
The maximum disjoint score never increases, so each step is legal.

If $P$ is unary then $q<=3$, since four letters would contain two disjoint
copies of the same pair. When $q=3$, $A A$ and $A A A$ have equal counts.
On each positive run length $r$, $floor(r/2)>=floor(r/3)$ with equality only
for $r=1,3$. Use $A A -> X$ then $X A -> Y$. The case $q=2$ is immediate.

The resulting word agrees up to renaming. Stopping agrees as well, and
$q<=2(q-1)$ compares the new rule cost with the simulated cost for $q-1$ steps.
This completes Theorem 1. #endproof


== Other objectives

Maximal repeats in the current text are studied in #citekey(4). Our
argument compares copies across stages of the original expansion trees.
The score of the global algorithm called Greedy #citekey(10) also depends
on the length of the chosen substring. The proof requires exact maximum
frequency and gives no bound here for that objective.

#pagebreak()
= #tag[12]Scope and verification

The fixed-budget result bounds the absolute weighted excess on the training
words. Work on savings #citekey(7) #citekey(8) and approximation of the best
remaining count at the same budget #citekey(9) asks different questions.
The bounds do not predict compression on other words or model quality.

The accompanying finite check follows the common cuts in shared grammar
rules. It exercises overlaps, phases, weighted charges and ties. Neither
theorem depends on computation.

= References
#references()

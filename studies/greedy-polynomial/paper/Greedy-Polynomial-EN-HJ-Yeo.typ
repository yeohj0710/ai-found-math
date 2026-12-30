#import "style.typ": *
#import "figures.typ": gap, scoretable
#import "references.typ": bib
#let title = "A polynomial lower bound for global Greedy on binary strings"
#show: article.with("en", title, [Global Greedy and the smallest grammar])

#opening([A polynomial lower bound for global\ Greedy on binary strings], [GRAMMAR COMPRESSION])

A margin can control how Greedy groups symbols along a whole row. On suitable inputs this effect, repeated, makes the final grammar larger than the smallest one by a fixed power of the input length. We then make Greedy build the necessary alphabet from two letters.

= 1. Model and result

A grammar for a word is an acyclic system of variables with nonempty right-hand sides over terminals and variables. A designated start variable spells the word. Size counts all symbols on all right-hand sides. Write $g(w)$ for the minimum size for $w$.

Global Greedy begins with one rule defining the start by the input. A factor $P$ of length $ell>=2$ in current symbols has count $r$ equal to the maximum number of disjoint occurrences across all current right-hand sides. Each occurrence lies within one right-hand side. Occurrences in different right-hand sides count as disjoint.

Among factors with $r>=2$, choose one maximizing $T(P)=(ell-1)(r-1)$. Replace a maximum disjoint family with a fresh variable and add a rule defining it by $P$. Keep all former rules available for editing. The size decreases by $r(ell-1)-ell=T(P)-1$. The full left scan gives a maximum family. In each right-hand side the occurrence that ends earliest can replace the initial member of an optimal family and leave all its later members available.

Each step preserves the word and acyclicity. A cycle using the new variable would give an old cycle by collapsing the two edges through it to one old dependency. Size never increases and the number of nonempty rules increases, so the process stops.

#statement[
  *Theorem for growing alphabets.* There exists $c>0$ such that for every sufficiently large $n$ some word $w$ of length $n$ gives final size $R$ satisfying
  $ R/g(w) >= c n^(1/21)/(log_2 n). $
  All ties and all maximum disjoint families are allowed, whether stopping at no eligible factor or at no positive saving.

  *Binary theorem.* With the same conventions, two letters suffice for a ratio $Omega_(epsilon)(n^(1/24-epsilon))$ for every fixed $epsilon>0$ and all sufficiently large $n$. See Sections 9 to 16.
]

#note[Research draft. Two independent AI readers checked each proof. No human expert review or formal verification. The arguments are self-contained.]

#pagebreak()

= 2. Rows and markers

We use the global score of Charikar et al. \[1, §§VI.D.1, VI.F\] and Hucke \[2, §2\]. Their left scan is one of our allowed placements. We also cover stopping when no positive saving remains. Hucke's construction motivates our use of auxiliary words to force choices and of factor counts after the choices. We alternate two gap lengths to keep shared gap factors below the prescribed score.

Take an integer $d>=5$. Put
$ V=2^d, quad k=V, quad e=2d, quad G=8V^2. $
For $0<=i<=k$ take a word $C_i$ of length $G$. For $1<=i<=k$ and $x in {0,1}$ take two letters $A_(i,x), B_(i,x)$ and a word $D_(i,x)$ of length $8G$. All positions in these separate words and all marker letters are mutually distinct terminals. Reusing one of the words reuses its letters.

Each binary seed of length $e$ gives a row by cyclic repetition up to length $k$, providing bits $x_1,...,x_k$. Its complete word is
$ C_0 A_(1,x_1) D_(1,x_1) B_(1,x_1) C_1 dots.h A_(k,x_k) D_(k,x_k) B_(k,x_k) C_k. $
Its length is $M=(9k+1)G+2k$. Call the words $C_i$ and $D_(i,x)$ *gaps*. Each has multiplier 1 or 8 according as its length is $G$ or $8G$. A marker $m$ has two specified neighboring gaps independent of the rest of its row. Write $alpha,beta$ for their respective left and right multipliers, either $1,8$ or $8,1$.

#step("2.1", [The two extensions])

For each bit string $s$ of length $h<=d$ define integers $L_s,R_s$ starting at $L_emptyset=R_emptyset=0$. For $h<d$, set $a_h=4^(d-h)$, so $G/4^h=8a_h$. Appending a bit gives
$ (L_(s 0), R_(s 0)) &= (L_s+5a_h, R_s+a_h), \
  (L_(s 1), R_(s 1)) &= (L_s+a_h, R_s+5a_h). $
Thus $L_s+R_s=G-G/4^h$. Let $U(m,s)$ consist of the last $alpha L_s$ letters of the left gap, then $m$, then the first $beta R_s$ letters of the right gap.

Take one *main record* for each row and each bit string $t$ of length $d$. In its complete word keep only the last $L_t$ letters of $C_0$ and the first $R_t$ letters of $C_k$, leaving everything in between intact. There are $N=V^3$ main records.

#statement[
  *Example of the two scales.* At $A_(i,x)$ a zero bit takes $5a_h$ letters to the left and $8a_h$ to the right. A one bit takes $a_h$ to the left and $40a_h$ to the right. At $B_(i,x)$ the long gap lies on the left.
]

#pagebreak()

= 3. Prescribed choices and their supports

Write $Y(m,emptyset)=m$. For $s$ of length $h<d$ and a bit $b$, prescribe the choice $P(m,s b)$ obtained from $U(m,s b)$ by contracting the indicated $U(m,s)$ to the symbol $Y(m,s)$. Its new variable will be $Y(m,s b)$, regardless of fresh names used in intervening steps.

The length of $P(m,s b)$ is $1+lambda a_h$, where
$ lambda=cases(5alpha+beta & "for " b=0, alpha+5beta & "for " b=1). $
This gives 13 or 41. Write $w_lambda=533/lambda$, respectively 41 or 13.

#step("3.1", [Processing order])

Order the choices by increasing $h$, then lexicographically by $s$, then by position $A_1,B_1,A_2,B_2,...,A_k,B_k$. At each position take marker value $x=0$ then $x=1$, taking bit $b=0$ then $b=1$ for each value. There are $J=8k(V-1)$ choices. Set
$ E=N+J, quad Z_star=10^4(M+J+1)(E+1), quad Z_h=4096^(d-1-h)Z_star. $
For rank $j$ starting at 1, prescribe support
$ F(m,s b)=w_lambda (Z_h+(J+1-j)(E+1)). $
It lies between $w_lambda Z_h$ and $1.0001 w_lambda Z_h$. The weights equalize the leading scores. The small rank adjustment will break ties in the intended order.

#step("3.2", [Auxiliary records])

In one auxiliary record put the following number of copies of $U(m,s b)$, taking terms beyond depth $d$ to be zero.
$ f(m,s b)=F(m,s b)-F(m,s b 0)-F(m,s b 1). $
It is positive. The two subtracted terms total at most $55Z_h/4096$ since their weights are 41 and 13.

Between copies $j$ and $j+1$ in that record use a single separator letter. Its name consists of the record index $(m,s b)$ and the pair
$ (nu_(2)(j), (j/2^(nu_(2)(j))) mod 256), quad 1<=j<f(m,s b), $
where $nu_(2)(j)$ is the exponent of 2 dividing $j$. Two separator letters are equal if and only if both the record index and the pair are equal. Use these letters nowhere else.

Concatenate all records in any fixed order with a distinct new guard between neighbors. This is one input word. Each guard has one literal occurrence and so cannot participate in a substitution, by induction.

#pagebreak()

= 4. Size and the comparison grammar

The largest $Z_h$ is $O(V^18)$ since $M,E=O(V^3)$ and $4096^d=V^12$. Level $h$ has $8k 2^h$ auxiliary records, each of length $O(G Z_h)$. Since $sum_(h=0)^(d-1) 2^h Z_h=O(Z_0)$, the input length is $O(V^21)$ including the $N$ main records of length at most $M$.

*The entire word has a grammar of size* $O(V^3)$. Store all prefixes and suffixes of all gaps by one-letter extensions at cost $O(k G)$. This stores whole gaps as well. Make the central part from the first to the last marker once for each of the $V^2$ rows, at cost $O(k V^2)$. Each main record now costs at most three references. Each auxiliary copy word $U(m,s b)$ also takes at most three symbols.

A record of $f$ copies with separators costs $O(1+log f)$ more. Consider $2^p$ copies after $u 2^p$ previous copies, omitting any separators outside this group. Its spelling depends only on $p$ and $u mod 256$. This holds for one copy. For $p>0$ join two half groups with parameters $2u,2u+1$ at height $p-1$, separated by the symbol for $(p-1,(2u+1) mod 256)$.

Tile the $f$ copies in decreasing powers from its binary expansion. Each group starts at a multiple of its own length in copies. Use only the needed groups and their recursive subgroups, of heights at most $floor(log_2 f)$. Join the references with their separators. The 256 choices per height are a constant. These records cost $O(J(1+log V))$, and concatenation with guards costs $O(N+J)$, giving the claim.

= 5. The prescribed history

Consider the choices up to the last prescribed one, allowing intervening steps confined to completed auxiliary records and their private rules, as justified below. A record for $U(m,t)$ completes at the choice for that word.

At the start of level $h$, an active record for $U(m,t)$ has $abs(t)>=h+1$. In each copy precisely $U(m,s)$ has become $Y(m,s)$ for the length-$h$ prefix $s$ of $t$. Raw letters beyond it are intact. If the next bit is zero the left overhang has at least $5alpha a_h$ letters and the right one has at most $beta(a_h+2a_h)<5beta a_h$. Here $G/4^(h+1)=2a_h$ bounds the remaining reach in small units. For bit one the roles reverse with the corresponding multipliers.

The longer required side always fits for the intended choice, as does its shorter side. Thus only the intended choice can apply. There is no other marker. Its application proves the description one level deeper or leaves a single symbol at completion.

#pagebreak()

#step("5.1", [Groups of copies])

Call the copies active at entry with marker $m$ and prefix $s b$ the group of $P(m,s b)$ at this level. Their number is $F(m,s b)$ by telescoping. Those from the record for $U(m,s b)$ itself are *simple*. Before that choice each simple copy is exactly $P(m,s b)$. Afterwards its record is completed. The other copies in this group number at most $55 Z_h/4096$.

#step("5.2", [Transmission through a main row])

In a main record at level entry all markers have become $Y(m,s)$ for the same prefix $s$ of $t$. Between successive markers a gap of multiplier $gamma$ has lost $gamma R_s$ letters at its left and $gamma L_s$ at its right, leaving $8gamma a_h$. The outer margins are $L_t-L_s$ and $R_t-R_s$. This starts at $h=0$.

#gap("en")

For next bit zero, the first marker takes the larger fraction on the left. Each following marker still has $7alpha a_h$ letters on its left, so does the same. For next bit one, the first marker lacks the required left margin for bit zero and takes the larger fraction on the right. Each next marker has $3alpha a_h$ to the left, too few for bit zero and enough for bit one. The final marker has sufficient right margin by the bit of $t$. This proves the induction. Other prefixes and absent marker values cannot affect the row.

For a fixed gap, use local positions measured from zero. At the same level the remaining intervals $[gamma R_s, gamma(G-L_s))$ for different $s$ are disjoint. In a parent of length $8gamma a_h$ the child intervals have lengths $2gamma a_h$ and offsets $gamma a_h$ and $5gamma a_h$. This proves disjointness by induction. Raw letters still in auxiliary copies also belong to these intervals for their respective prefixes.

= 6. Separation of completed records

On completion, single copies of the prescribed variable alternate with the record's private separators. Mark those separators private and also mark private each new variable chosen using any symbol private to this completed record. Such choices occur only there or in its private rules. Every factor of length at least two there uses a private symbol. This holds at completion and is preserved by replacing words with private variables and by copying the chosen word into a new definition. In particular no two nonprivate symbols become adjacent there. Choices without private symbols cannot affect these regions.

#pagebreak()

Outside those regions are the start rule with its main and active records and the definitions of prescribed choices already made. We rule out choices using active separators below. Subject to that, there are at most $J$ nonprivate definitions besides the start rule. Each has length at most $M$ and no repeated symbol within it. It began that way and every replacement uses a fresh symbol. The same distinctness applies separately to each main record and each copy within an active record.

Thus any factor of length at least two avoiding separators and private symbols has additional count at most $E=N+J$ outside the active copies. This allows arbitrary edits of nonprivate definitions by earlier prescribed choices.

= 7. Comparison with every competitor

Work just before rank $j$, assuming the indicated history so far. Set $a=a_h$, $Z=Z_h$. The scheduled choice has score at least
$ lambda a(F(m,s b)-1) = 533a(Z+(J+1-j)(E+1))-lambda a >= 533a Z. $
Every other pending choice of this level has exactly its prescribed support within active records by Section 5 and at most $E$ more occurrences. Its larger rank lowers the leading expression by at least $533a(E+1)$. The extra count and the subtraction of one cannot offset this, since $lambda<=41$. The choices are distinct by their marker symbols and extensions.

#step("7.1", [Factors containing active separators])

A factor using an active separator occurs only in its record of $f$ copies. Suppose it uses $u>=1$ consecutive separators in their order. Some index among them is a multiple of $2^floor(log_2 u)$. If this index has valuation $v$, in any other occurrence the corresponding index differs by a multiple of $256 times 2^v$ by the separator spelling.

Thus the first separator indices differ by at least $128u$. Fixing that index fixes the start position too. Hence $r-1<=f/(128u)$ even counting overlaps. An active copy has length at most $72a+1$, as the overhangs fit in $8a$ small units on each side with multipliers summing to 9. The factor has length at most $(u+1)(72a+1)+u$. We have $f<=42Z$, so its score is at most
$ 2u(72a+2) (42Z)/(128u) < 533a Z. $

#step("7.2", [Contributions outside the simple copies])

Disregard private competitors of completed records, handled in Section 6. A remaining word of length $ell>=2$ occurs only within active copies, main records or prescribed definitions. Put $l=ell-1$. A fixed current letter appears in copies of at most eight groups of this level. For a raw gap letter, the intervals in Section 5 select just one prefix. There are at most two ends, two marker values at each end and two directions for each marker.

#pagebreak()

For a current marker symbol there are at most its two directions, or just its own group if newly made in this level. These exhaust the letters in active copies. The contribution to $l r$ from nonsimple active copies is therefore less than
$ 72a times 8 times (55Z)/4096 < 8a Z. $
Main records and prescribed definitions contribute at most $M E<=Z/10^4$.

#step("7.3", [Simple copies])

A simple copy still active equals the complete word of its choice. Assign it the weight $w_lambda$ once for its group, so the simple count from that group is at most $1.0001 Z w_lambda$. We bound $l/a$ times the sum of weights of supporting groups. In the next two paragraphs arm lengths are in units of $a$.

In a short gap the long arm has length 5 and weight 41, the short arm length 1 and weight 13. Each end has at most two marker values. A word supported at both ends uses only long arms in their common length of 2. In a long gap, the arms have lengths 40 and 8 with weights 13 and 41. Each end has one marker value. Long arms overlap in 16 and a short arm cannot meet the opposite arms.

When a marker is present both directions support the word only in their common reach of $9a$ letters besides the marker. For one direction the table uses $l<=(lambda-1)a$.

#scoretable("en")

In each gap the three entries use a single end with only long arms, a single end allowing both lengths, and both ends, respectively. Thus including the case of no simple support,
$ T<=l r <= (520 times 1.0001 + 8 + 10^(-4))a Z < 533a Z. $

#step("7.4", [Nearly full words through a marker])

Suppose just one direction gives simple support and $l>(lambda-1)a$. No opposite copy, even nonsimple, can help. Its shorter reach in small units is at most $a+2a=3a$. For $lambda=13$ the simple arms have lengths $5a,8a$ on the short and long gap sides. The common reach is at most $3a+8a=11a$. For $lambda=41$ the arms are $a,40a$, giving at most $a+24a=25a$. If the opposite group has already contracted its marker, the new symbol cannot match this one.

Thus the count is at most $F+E$ for the support $F$ of the simple word. A proper subword has score at most
$ (lambda a-1)(F+E-1)<lambda a(F-1), $
since $F-1>(lambda a-1)E$ by the choice of $Z_star$ and $lambda a<=M$. The right side is attained or exceeded by that pending choice. Equal words were compared at the start of Section 7.

#pagebreak()

#step("7.5", [All executions])

This exhausts competitors apart from private choices of completed records. Each step therefore takes the next prescribed choice or leaves the main records, active records and prescribed definitions unchanged. For a prescribed choice all occurrences are disjoint by the guards, separators and distinct symbols within each copy, main record or prescribed definition. Every maximum family takes all of them. The next scheduled score exceeds one. Termination cannot interrupt the schedule, and finiteness proves that every execution completes it.

= 8. Distinct factors and the final size

Observe the start right-hand side immediately after the last prescribed choice. Interpret symbols $Y(A_(i,x),t)$ with $abs(t)=d$ as distinct letters indexed by $(i,x,t)$ and erase every other current symbol. Each main record contributes the contiguous word
$ (1,x_1,t)(2,x_2,t) dots.h (k,x_k,t). $
For each starting cell $1<=i<=k-e+1$ the next $e$ letters determine $i$, $t$ and the entire row seed, since its repetition has period $e$. Thus at least $(k-e+1)V^3$ different length-$e$ factors occur.

Regard each symbol present at observation except the start as a terminal, ignoring its own definition. Keep the final start rule and every rule introduced after observation. This acyclic grammar spells the observed start list over that alphabet. Each later replacement preserves this interpretation even if its word was also used in discarded rules. Now apply the letter map and erasure.

A grammar of size at most $R$ under this interpretation has at most $(e-1)R$ distinct factors of length $e>=2$. Descend the start derivation while one child contains a chosen occurrence. At the stopping node the occurrence crosses a join of a right-hand side with positive contributions on both sides. The join and the number of letters before it in the factor determine it by a suffix and a prefix, even with empty child values. There are at most $R$ joins and $e-1$ splits. Thus
$ R >= ((k-e+1)V^3)/(e-1) = Omega(V^4/d), quad R/g(w)=Omega(V/d). $

Choose $K>=1$ so input length is at most $K 2^(21d)$ for all $d>=5$. Given a sufficiently large $n$, take the largest such $d$ with $K 2^(21d)<=n$. Fill a deficit with a new guard, then copies of a new letter, using just the guard for deficit one. This unary part costs $O(1+log n)$ by doubling. Its steps stay in that part and its rules, so the proof still applies. Now $V=Theta(n^(1/21))$ and $d=Theta(log n)$, proving the result. $square.stroked$

#pagebreak()

#include "binary-en.typ"

#references(bib("en"))

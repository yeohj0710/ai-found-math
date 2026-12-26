#import "layout.typ": *
#show: body => doc(body, ko: false, title: "Height bounds for the lonely runner conjecture")
#strip[BOUNDED SPEEDS    /    26 DEC 2026]
#text(size:25pt,weight:700,fill:navy)[Height bounds for the\ lonely runner conjecture]
#v(5pt)
#text(size:11pt,weight:600)[HyeongJun Yeo, College of Pharmacy, Yonsei University]

On a circle of circumference one, $N-1$ runners start from a fixed observer at time zero. Divide their distinct positive integer speeds by their greatest common divisor $g$. Write $V$ for the resulting set, $U=max V$, $L=ln N$, and $norm(x)$ for distance to the nearest integer. A successful time $t$ for $V$ gives the time $t/g$ before normalization.

#key[
*Theorem 1.* For each row of the table, the stated upper bound on $U/N$ ensures a real $t$ with $min_(v in V)norm(t v)>=1/N$. The first row applies at every $N>=2$.
]
#table(columns:(1.22fr,1.6fr,1fr),
[Population],[Upper bound on $U/N$],[Proof],
[$N>=2$],[$2.0002$],[§§ 1 to 7],
[$L>=27$],[$2.00065-0.00935/L$],[§ 7],
[$L>=100$],[$2.002$],[§§ 8 to 11],
)

*Theorem 2.* Allow $U<=9N/4$. Each of the following three conditions suffices on its own. A prime is absent if it does not belong to $V$.

+ $L>=100$ and every odd speed is at most $2.00086N$.
+ $L>=500$ and a prime in $[2N-2 times 10^(-6) N/L, 2N+2 times 10^(-6) N/L]$ is absent.
+ $L>=1000$ and a prime in $(2N,2N+10^(-8)N]$ is absent.

*Theorem 3.* At $L>=24$ and $U<=9N/4$ a single absent prime in $[2N-.0015N/L,2N)$ also suffices. Section 14 uses two moduli to extend the lower side of the interval.

== Method and scope

The proof counts how often two speeds can occupy the same pair of opposite residues. A finite argument forces such repetitions. Integer weights control the number of times the proof can use one repetition. For very large populations, averaging over carefully chosen composite moduli improves the bound. Counting all speeds in each pair also allows an odd modulus below the largest speed.

These are computer-assisted partial results. No unrestricted height theorem or counterexample is obtained. In particular the extra hypotheses of Theorems 2 and 3 cannot be dropped here to reach $2.01N$.

#sec("01   /   METHOD")[Previous results and dependencies]
== Population conventions
Ren's Study H @ren uses the same population $N$, including the stationary observer. Its Theorem H.1 gives $U/N<=2.00005$ for all populations and $2.00050$ at $L>=850$. Theorem 1 multiplies the excess above two by four in the uniform statement. A different height obtained by reducing a pair of speeds to coprime terms need not equal $U$.

F. Peng @peng and Dumitru and Nacu @dn count $n=N-1$ speeds. A bound $(2+epsilon)n$ there means $(2+epsilon)(1-1/N)N$ here. Their large-population theorems give a positive constant without numerical values for both cutoffs. Peng also gives structure at equality. The $7N/3$ result of Dumitru and Nacu assumes proximity to one of two templates. Wu and Q. Peng @wu give explicit, much smaller excess and account for nonunits of composite moduli.

For $2N+1$ prime and absent, Silver @silver allows $U<=3N-1$. Bettner and Rizzo @br give that height when $2N-1$ is prime and absent. These special cases are stronger at their particular offsets. The bands in Theorem 2 allow a choice of offsets at a lower height.

#v(4pt)
#image("figure.svg",width:100%,alt:"Excess above twice the population under the two sets of assumptions")
#note[The bars represent $delta$ on separate linear scales. At $L>=850$ the comparison uses a common population range. Theorem 1 already allows $delta=.002$ at $L>=100$.]

== Inputs taken from Study H

Use Ren's Theorem H.1 for $U<=2N$. In addition we use three numerical facts from the indicated sections of version 1.1. Throughout these facts $p=2N+c$ is prime. The definition of $W_p$ is on the next page.

+ *Short prime offsets and small populations.* The interface table gives the conclusion for $1<=c<=29$, $U<p$, $N>=5000$. For $23<=c<=29$ its stated start is 320.
+ *Stronger bounds on the exceptional count.* At odd $31<=c<=169$, $N>=4c$, $U<=2N+4$, one has $abs(W_p)<=B(c)=floor(c/d)$ where $d=6,5,4$ in successive bands ending at $67,113,169$. We also use the finite implication behind this fact in § 4.
+ *Prime intervals from twenty million.* For any integer $20 000 000<=M<=6 times 10^11$, each odd class modulo 8 contains a prime in $(2.00005M,2.000125M]$.

#note[These inputs concern the first row of Theorem 1. The package checks our deductions and new computations. It does not replay the full computation in Study H. The last two rows and Theorem 2 do not use those three numerical inputs.]

#sec("02   /   LOCAL TESTS")[Counting repetitions]
Assume every time is blocked by some $v in V$ with $norm(t v)<1/N$. Equality suffices for success. In all local arguments $U<=9N/4$ and $N>=5$. For odd $p=2N+c$, $0<c<=N/8$, assume only that $p$ is absent. Then $2p>U$. Fold a nonzero residue $r$ to the integer $b in [1,(p-1)/2]$ congruent to either $r$ or $-r$. All subscripts of $H$ are folded.
$ H_b=abs({v in V: v equiv plus.minus b space ("mod" p)}), quad
W_p={b:H_b>0, H_(2b)>=2}, quad T_p=sum_b max(H_b-2,0). $
$ E_h={e in ZZ:0<e<h, 2 divides e, e in.not V, 2e in V}, quad beta_p=sum_(q divides p, q " prime") 1/q. $

#key[*Lemma 1.* $1+abs(W_p)+T_p<=abs(E_c)+p beta_p/2$. For a prime the last term may be omitted. In computing $H_b$ include $p+b$ if present.]

Call $b$ exceptional if $H_b=0$ and $H_(2b)<2$. Multiplication by two permutes the folded indices, even for composite $p$. Since $sum_b H_b=N-1$, the number of empty positions minus the number with at least two speeds is $(c+1)/2+T_p$. Exactly $abs(W_p)$ of the latter have nonempty predecessors. Thus the number of exceptions is
$ (c+1)/2 + T_p+abs(W_p). $

At most $p beta_p/2$ indices are not coprime to $p$, by counting multiples of prime divisors up to sign. At a coprime exception choose $a b equiv 1 space ("mod" p)$. At $a/p$, only residues $plus.minus 1,plus.minus 2$ after multiplication by $a$ can block. Hence there is a unique speed $y$ in the double class. Choose the sign of $a$ so $a y equiv 2 space ("mod" p)$.

At $(a+c/(N y))/p$ the speed $y$ reaches the threshold. A new blocker $w$ has $a w-k p=-j$ with $j>=3$ for the corresponding integer $k$. Smaller residues have been exhausted and larger positive ones cannot block. Multiplication by $y$ and $abs(j N-c w/y)<p$ give
$ 2w+j y=ell p, quad abs(j y-ell c)<2y, quad ell>=1. $

Thus $y<ell c$ and $w>ell N-y>ell(N-c)$, so $ell<=2$. In particular $y<p$. If $y=2b$ then $b<c$. If $y=p-2b$ is odd, $y<c$ since $ell=2$ requires even $j>=4$. Write $X_i$ for an exception at $i<c$ and $Y_i$ for one at $(p-i)/2$ with odd $i<c$. For a unit index $X_i$ needs $i$ absent and $2i$ present, whereas $Y_i$ needs $i$ present. Thus the odd pairs contribute at most $(c-1)/2$, and the remaining coprime exceptions belong to $E_c$. This proves Lemma 1.

#sec("03   /   LOCAL TESTS")[Missing steps and the finite implication]

== A center produces a speed
We use the test in F. Peng, § 5.3 @peng, with explicit endpoints. Suppose $1<=e<=N/4$, $e in.not V$, $3N/2<u<=2N$ and $gcd(u,e)=1$. Then at least one of $u-e,u,u+e$ is present. At $a/u$ with $a e equiv 1 space ("mod" u)$ only residues $0,plus.minus e$ before multiplication by $a$ can block. Since $2u-e>U$, the only candidates are $e,u-e,u,u+e$.

== An implication with 96 multiples
Assume $p=2N+c>U$, $0<c<=N/8$, every prime divisor of $p$ exceeds 96, $gcd(p,x)=1$, $c<=2x$ and $96x<=N-c$. Use $A_j$ for membership of $j x$ and $B_i$ for membership of $p-i x$. Let
$ J={1,...,26,28,29,30,34,36,38,40,42,44,46,48}. $
#key[*Lemma 2.* If $B_8$ holds, then $j x in W_p$ for at least one $j in J$.]

For $j<=48$, $A_j or A_(2j)$ holds. Write $d=j x$. If $d<=N/4$ take $(1+1/(3N))/d$. A multiple $k d$ with $k>=3$ has $1/N<=k/(3N)<=3/4$. A nonmultiple has displacement at most $3/4$ in residue units, leaving a distance at least $1/(4d)>=1/N$.

Otherwise put $D=p-d$, $a d equiv -1 space ("mod" D)$ and use $(a+1/N)/D$. Here $d>2c$, $gcd(d,p)=1$. A blocker requires $abs(s N+v)<D$, $v equiv -s d space ("mod" D)$. Since $D<2N$ and $4N-D>p$, we have $-3<=s<=1$. At 1 the smallest candidate $D-d$ exceeds $D-N$, and at 0 a multiple of $D$ is too large. At $-3$, $3d<D$, $3d+D>p$ and $3d<=3N-D$. The remaining cases give only $d,2d$, as $D+d=p$.

For $i>=2$, $j>=1$, $i+j<=96$ put $D=p-i x$ and $d=j x$. Then $N<D<=2N$, $0<d<D$, $2D-d>p$. At $a/D$ with $a d equiv 1 space ("mod" D)$ only $D,d,D-d,D+d$ can block. Keep the last only if $i>j$. When this inverse fails a prime $q divides j$ has $p equiv r x space ("mod" q)$ with $r=i mod q!=0$. Add such alternatives. For each $q$ at most one residue is possible. If $q divides x$ none is possible.

Deny a witness using $not A_(2j) or not B_(2j) or not A_j$ and its analogue ending in $not B_j$. Together with $B_8$, these premises yield a contradiction. The accompanying trace uses 477 premises and 327 deductions. Section 5 describes the verification.

#sec("04   /   FINITE RANGE")[Two additional speed positions]

For prime $p>U$, $H_i=1_V(i)+1_V(p-i)$. Write $X_i,Y_i$ as in § 2. Event $X_i$ requires $i,p-i,p-2i$ absent and $2i$ present. Event $Y_i$ needs $(p-i)/2,(p+i)/2,p-i$ absent and $i$ present. In particular $X_i,X_(2i)$ cannot both hold.

#key[*Lemma 3.* At $N>=8c$, odd $33<=c<=171$, $p=2N+c$ prime and $U<=2N+6$, we may use $abs(W_p)<=B(c-2)+1$, with $B$ from § 1.]

Use $c'=c-2$ and $N'=N+1$, keeping $p=2N'+c'$. In the finite clauses for $c'$ retain only subscripts below $c'$ and additionally turn off $X_((c-1)/2)$. At most two true events disappear. The odd group at $c-2$ costs at most one, and $X_(c-1)$ and $X_((c-1)/2)$ cost at most one together. We check the three geometric families of Ren's finite implication at the smaller offset. We only transfer the clauses.

== Two missing central representatives
Let $2-c'<=i<j<=c'-2$ be odd with $i+j<2c'-8$. Put $u=(p-j)/2$, $v=(p-i)/2$, $d=v-u$, $gcd(v,d)=1$. Then $2N+6<u+v<3N$. At the inverse of $u$ divided by $u+v$ the possible speeds are $u,v,2u,d$. If $X_d,Y_(abs(i)),Y_(abs(j))$ hold, they are all absent. For $2u=p-j$ use $Y_j$ if $j>0$, or $p>U$ if $j<0$.

== Two restrictions near the upper end
Take even $d$, $c'<2i<c'+d-4$, $j=i+d/2<c'$ and $gcd(d,p-2i)=1$. When $X_i$ is retained, $2i>c$ since the one intervening even value was removed. The center $u=p-2i$ lies in $(3N/2,2N)$ and $u+d>2N+6$. The events $X_d,X_i,X_j$ together contradict the three-candidate test.

For even $i$ with $c'<2i$ and $3i<2c'$, again $2i>c$ if $X_i$ remains. Use center $p-2i$, step $i$, coprime by primality. $X_i$ excludes $p-i,p-2i$, and $X_(3i/2)$ excludes $p-3i$. The incompatibilities and the guards depend on the same prime $p$. Ren's empty-group calculation at $c'$ therefore bounds retained exceptions by $(c'+1)/2+B(c')$. Restoring two events proves the claim by § 2. At $c=31$ a cap of 10 follows already from doubling pairs.

#sec("05   /   FINITE RANGE")[An exhaustive interval of populations]
At $N<5000$, integrality and $U<=2.0002 N$ give $U<=2N$. Use § 1. From 5,000 through 20,000,000 we group consecutive populations into blocks $[n,b]$. At each start choose the first prime in each odd class modulo 8 above $2n+floor(n/5000)$ by an ordinary sieve. Write $p_i=2n+C_i$ in increasing order, $h=C_4$. Stop at the last $b$ with $2b+floor(b/5000)<p_1$, subject to the end of the range. When $C_1>29$ shorten the block to keep $p_1-2b>=31$. Otherwise the short-offset input suffices for the entire block.

In every other block $C_i-2(b-n)<=p_i-2N<=C_i$ and $8h<=n$. The argument applies to each $V$ at the actual $N$. By Lemma 1 we must have an even missing speed below $C_1$. We exclude all such possibilities.

== Representatives and multiplicities
Pair each even $m<h$ with odd exponent of 2 with $2m$ if $2m<h$, using a singleton otherwise. Each pair has equal totient ratios and contributes at most one element to $E_h$. Let $P_c$ list all ratios $phi(m)/m$ of these representatives with $m<c$, in increasing order with repetitions. For $R=max_(e in E_h) phi(e)/e$ we have $R in P_h$ and
$ abs(W_(p_i))<= k_i= hash {r in P_(C_i):r<=R}-1. $
A negative cap excludes that $R$. For odd $c<=5201$ the checker verifies $k_i<=.68 C_i R$ at $c=C_i$ by testing the sorted lists.

At $n>=35000$ put $X=floor((n-h)/96)$. Use integer $D>=h/2$ and centers in the closed interval $[p_4-8X+h,p_1-8D-h]$. This lies within $(3b/2,2n]$ whenever used. For a maximizing $e$ the number of coprime centers is at least $A R$ by taking whole periods, where
$ A=8(X-D)+1+C_1-4h. $
For each center choose a required odd speed $v$ and the prime $p_i equiv v space ("mod" 8)$. Lemma 2 at $x=(p_i-v)/8 in [D,X]$ assigns the speed to a label $(p_i,j x)$ with $j x in W_(p_i)$. Each speed serves at most three centers. For $D>a X$, possible multipliers at a label lie in $(a j_*,j_*]$ where $j_*$ is the largest. First try $a=10/13,3/4,2/3,1/2,4/5$. If the resulting maximum multiplicity times $3 sum_i .68 C_i R$ is less than $A R$, the block is done.

Otherwise for each $0<=w<=10$ try $D=max(ceil(h/2),floor(X w/12)+1)$. Count all multiplicities of $y=j x$ in that band. For each possible $R$ add the $k_i$ largest counts for each prime. Three times the total must reach $A R$. A strict contradiction for every $R$ suffices.

#sec("05   /   FINITE RANGE")[Excluding one missing speed at a time]
In the remaining blocks let $P$ initially contain every positive even number below $h$. For prime $p_i$ consider only entries below $C_i$. Split them into maximal uninterrupted paths under doubling. From a path with $m$ vertices at most $ceil(m/2)$ positions can lie in $E_(C_i)$. Subtract one from the sum to bound $abs(W_(p_i))$, using any smaller applicable cap from §§ 1 and 4. Always use a cap valid throughout the interval of offsets, including 10 if the transferred range reaches 31. Write $K_i$ for these bounds.

For proposed missing $e in P$, use centers in $(3b/2,2n]$ coprime to $e$. For each of the three possible speeds at a center find an implication from its presence to at least one of a list of labels. Omit labels for zero caps. If lists of distinct centers are disjoint, their number of centers cannot exceed the sum of caps for the selected primes. Overlap within one center is harmless. A contradiction removes $e$ from $P$. Recompute caps after each batch. The first search uses centers $2n-r-8z$, $r in {1,3,5,7}$ and Lemma 2. It records a conflict for $x,x'$ if $j x=k x'$ for any $j,k in J$ at the same prime.

== The 63 implications
A row $(K,s,z,m,g,J')$ applies at $s x>=c$, $K x<=N-c$, and if $z=1$ also $(s-1)x<c-floor(b/5000)$. For each set bit $r=1,2$ of $g$, require $p ≢ r x space ("mod" 3)$. The conclusion is
$ B_m ==> exists j in J' : j x in W_p. $

Use the low clauses from § 3 when $2j<=K$. For $s<=j<=K$ add $A_j or B_j or B_(2j)$. Indeed $j x>=c$ and $p-2j x>=3c$ preclude both types of exception in § 2, so an empty position needs both successors. For $i>=s$, $1<=j<=K$, $2i+j<=2K$, take $D=p-i x$, $d=j x$. Again $N<D<=2N$, $0<d<D$, $2D-d>p$ and the inverse test and guards apply. For $z=1$ impose $not B_i$ for $i<s$, as $p-i x>U$. The remaining premises are $B_m$, the prescribed false guards, residue exclusions and denial of the listed witnesses.

For $A_j,B_i$ and guard $(q,r)$ the identifiers are $j,512+i,2048+q^2+r$. Lemma 2 separately uses $j,1024+i,4096+1024q+r$. To check an inferred clause, assume all its literals false. On the cited earlier rows repeatedly assert any last remaining literal until a row has no possible literal. This proves the new clause. Each trace ends with the empty clause.

#sec("05   /   FINITE RANGE")[The last 27 blocks]

Use nonnegative integer prices $a_u$ on centers and $b_R$ on implications $R$. For each possible speed, its total implication price must cover the sum of the prices of all centers where it could serve. Ignore candidates above $2b+floor(b/5000)$. If $4x$ and $8x$ have already been proved present, the presence of $p-8x$ alone implies the single label $(p,4x)$. The checker verifies both earlier deductions. In particular it never treats the conclusion currently under test as known.

For a label $(p_i,y)$ let $L_(i,y)$ be the sum of $b_R$ over all conditions listing it. If $e$ were absent, every center would use a present speed, and each implication on a present speed would require a true label. Summing the covering inequalities over present speeds, then charging each active implication to one true label, gives
#key[$ sum_u a_u <= sum_i K_i max_y L_(i,y). $]
For each rejection in the final blocks the certificate violates this inequality strictly. This extends Ren's integer pricing by allowing the one-label rule after earlier steps. At $n=15 697$ the proof establishes many multiples of four before returning to smaller positions. The smallest positive difference is 107, obtained from $746 763-746 656$ at $n=7841$, $e=14$.

== Finite verification totals
#table(columns:(2fr,1fr,1fr),
[Method],[Blocks],[Values of $N$],
[Short offsets],[23,999],[98,834],
[Maximum multiplicity],[2,384,941],[19,647,985],
[Largest multiplicities],[29,059],[231,836],
[Disjoint labels, Lemma 2],[2,014],[14,139],
[Further disjoint implications],[313],[2,069],
[Integer prices],[27],[138],
[*Total*],[*2,440,353*],[*19,995,001*],
)
The largest offset was 4,657. The 63 traces use 27,939 premises and 21,883 deductions. The 655 certificates use 42,651 centers, 126,235 ordinary implications and 2,250 single-label implications. These counts refer to the proof files. No exhaustive search over speed sets is required.

#sec("06   /   PRIME INTERVALS")[From twenty million to exp(27)]
Take four primes $p=2N+c>U$, one from each odd class modulo eight, with $0<c<=h$. Select $e in E_h$ maximizing $R=phi(e)/e$. Such an $e$ exists by Lemma 1. For $X=(N-h)/96$, choose $a X>=h/2$. With $p_+$ and $p_-$ the largest and smallest primes, consider centers in
$ [p_+-8X+h, p_--8a X-h). $
In §§ 6 and 7 this interval is in $(3N/2,2N]$. Its length is at least $8(1-a)X-3h$. For each coprime center choose a required odd speed $v$ and hence a prime $p equiv v space ("mod" 8)$. Then $x=(p-v)/8 in (a X,X]$. Lemma 2 gives the same labels as in § 5. Each speed serves at most three centers.

== An upper bound uniform in the totient ratio
For real $h>=5520$ and any $R$ bounding the totient ratios in $E_h$, pair positions as in § 5. The power of two in $m$ is denoted by $nu_2(m)$. A contributing representative $m$ satisfies $m/phi(m)>=1/R$. Expanding the odd part of this product with the Möbius function $mu$ gives
$ abs(E_h)<=2R sum_(m<h, nu_2(m) " odd") sum_(d divides m, d " odd") mu(d)^2/phi(d). $
At each odd valuation the count of odd quotients has error at most $1/2$. For odd $d$ at most $h/(3d)+(1+log_2 h)/4$ representatives are divisible by $d$. The product over primes $q>=3$ of $1+1/(q(q-1))$ is below 1.33 by direct factors through 100 and a remaining factor at most $100/99$. The latter follows by bounding the log tail by $1/100$. Expanding $d/phi(d)$ in the sum of $1/phi(d)$ over odd $d<=h$ gives at most $1.33(1+ln h)$ by a harmonic sum. Thus
$ abs(E_h)<=1.33R h (2/3+((1+log_2 h)(1+ln h))/(2h)) < 0.91 R h. $
The second term decreases from $h=5520$ onwards.

== The interval argument
For $20 000 000<=N<exp(27)$ take $M=ceil(2.0002 N/2.00005)$, $h=.000276N$, $a=10/13$. By § 1 the four primes can be chosen above $2.0002N$ and at most $2N+h$, including rounding. Using whole periods of length $e$, there are at least $(8(1-a)X-4h)R$ coprime centers. At most six multipliers occur at a label, so the number of centers is at most $3 times 4 times 6 times .91 h R$. This is impossible since
$ (8(1-a)X-4h-72 times .91 h)/N=12331/325000000 > 0. $

#sec("07   /   PRIME INTERVALS")[A bound from four primes for large populations]

Suppose $L>=27$. Use § 6 with $h=.00065N$, $a=2/3$ and $delta=.00065-.00935/L$. By Bennett, Martin, O'Bryant and Rechnitzer @bmor, Theorem 1.2 and Table 1, for odd $r$ and $u>=2261078657$ the sum of $ln q$ over primes $q<=u$ in class $r$ modulo 8 differs from $u/4$ by less than $.000584 u/ln u$. For $((2+delta)N,2N+h]$ the two errors total at most $.000584(4+.00130)N/L<.00935N/(4L)$. This proves existence in each class.

Set $A=8X/3-3h-.000003N$. There are at least $A R$ centers by inclusion-exclusion. Its error is at most $2^(omega(e))<=2 sqrt(e)$ where $omega$ counts distinct prime factors. Separate the factors 2 and 3 and use $2<=sqrt(q)$ for larger primes. Ordering the prime factors gives $1/R<=1+log_2 e$. The error fits the allowance at $N=5 times 10^11$ and the relative bound decreases thereafter.

== The contributions of 3 and 5
Put $T=1/(2R)$. Group representatives from § 6 by their factors at 3 and 5, with Euler factor $w$ and number $b$ of residue classes modulo 15. The pairs are
$ (w,b)=(1,8),(5/4,2),(3/2,4),(15/8,1). $
In each group put $H_0=b h/45$. For $gcd(d,30)=1$ at most $H_0/d+b(1+log_4 h)$ representatives are divisible by $d$, by summing over odd valuations. Thus there are at most $1.001H_0$ representatives. Their remaining Euler factors minus 1 sum to at most $.102H_0$. Indeed expand over $d>1$ with weights $mu(d)^2/phi(d)$ as in § 6. The product from primes at least 7 is below 1.10 by the same tail estimate, and the relative rounding cost is at most
$ 45(1+log_4 h)1.1(1+ln h)/h<.001 quad (h>=10^8). $
Use $eta=.102$ and the following two functions.
$ f_w(t)= cases(t &t<=(1+eta)w, eta w t/(t-w)&t>(1+eta)w), quad S(t)=1/15 sum_((w,b)) b f_w(t). $
A contributing representative needs odd factor at least $T$. Bound its group by its full count or, for $T>w$, by $.102 H_0/(T/w-1)$. Hence
$ abs(W_p)<=abs(E_h)<=2/3 times 1.001 S(T) h R. $
At $T>=2$ this is below $.31 h R$ by evaluating the coefficient at 2 and $1653/800$, using convexity in between and decrease afterwards. At most ten multipliers per label give $A<=120 times .31 h$, a contradiction.

#sec("07   /   PRIME INTERVALS")[Counting the fifth use of a label]
It remains to treat $1<=T<=2$. Count up to four preimages per label without further restriction. At multiplicity $k>4$, the excess satisfies $k-4<=binom(k,5)$. Each five-element subset $I subset.eq J$ used by the same label $y$ must satisfy
$ 2/3 X max I<y<=X min I, quad op("lcm")(I) divides y. $
There are exactly 678 such subsets with $3 min I>2 max I$. Counting multiples in each interval bounds the total excess per prime by $C X+678$, with
$ C=sum_I (min I-(2/3)max I)/op("lcm")(I)=306612533/44790183900. $
The center count now gives $A R<=12(4 abs(E_h)+C X+678)$. Consequently
#key[$ A<=32 times 1.001 S(T)h+24 T C X+(12 times 678)/R. $]
The last term is below $.000001N$ as $R>=1/4$. After increasing the last term to that value, the right side is convex in $T$ between successive breakpoints. At $1,551/500,551/400,1653/1000,2$ the left side exceeds it by at least
$ (62748801449/64260000000000) N>.0009 N. $
This proves the second row of Theorem 1. Since $.00065-.00935/27>.0002$, §§ 1 to 7 together prove the all-population bound.

== Why the next argument needs more moduli
The previous calculation treats all usable multiples in a band equally. For example, at $y=12x$ both $12$ and $8$ can contribute if the second root $3x/2$ is an integer in the same band. Whether that is possible depends on divisibility. The next sections price roots by their magnitude and by their common factors with a fixed integer. A weighted bound must continue to hold even if the required speeds are very unevenly distributed modulo this integer.
We therefore fix a speed before varying the modulus. We will need one modulus per reduced class of a large integer. Composites suffice once we budget separately for noninvertible residues and noninvertible roots.

#sec("08   /   COMPOSITE MODULI")[A sieve in two stages]

Let $L>=100$. To prove the third row assume $U<=2.002N$ and set
$ H=.002009, quad h=H N, quad eta=1.2 times 10^(-7), quad p_0=2N+h, quad X=(N-h)/96, $
$ Q=op("lcm")(J)=776363187600, quad M=8Q, quad B_*=(14 times 501)/(16 times 2^24). $
Dusart @dusart gives a prime in $(u,u+u/(25 ln^2 u)]$ for $u>396738$. Use $u=2.002N$. As $2.002/(25 times 100^2)<H-.002$, Lemma 1 gives $E_h!=emptyset$. For every reduced class modulo $M$ we will choose an integer $p$ in $(p_0-eta N,p_0]$ with no prime factor at most 96 and
#key[$ beta_p/R_e <=B_* quad (e in E_h, quad R_e=phi(e)/e). $]

== The range from 100 to 500
Take $Z=4096$ and $Y=2^24=Z^2$. The primes dividing $M$ are exactly the primes through 29. For sums and products over primes $q$, exact estimates give
$ B=product_(29<q<=Z)(1-1/q)>.42, quad S=sum_(29<q<=Z)1/q<.85, quad A(Z)=sum_(q<=Z)(ln q)/q>7. $
For $y>=Z$, $theta(y)=sum_(q<=y)ln q<1.4y$. Indeed put $m_j=ceil(y/2^j)$. Primes in $(m_(j+1),m_j]$ divide $binom(2m_(j+1),m_(j+1))$. Iterating to 1 bounds $theta(y)$ by $2y ln 2+2 ln(2y)$. As
$ sum_(q<=y) floor(y/q)ln q<=ln(floor(y)!)<= y ln y-y+1+ln y, $
we have $A(y)<=ln y+.5$. Partial summation gives
$ T=sum_(Z<q<=Y) 1/q<=ln((ln Y)/(ln Z))+1+(.5-A(Z))/(ln Z)<.92. $

Write $P=eta N/M$. In the given class a product $d$ of distinct sieving primes divides $P/d$ candidates with error at most one by the Chinese remainder theorem. Sieve through order 5 for primes in $(29,Z]$. By the alternating bounds the main coefficient is at least $B-S^6/6!$. For every $Z<q<=Y$, count survivors divisible by $q$ through order 4 at the smaller primes. The cost is at most $P(B+S^5/5!)/q+Z^4$. The number left is at least
$ P((1-T)B-S^6/6!-T S^5/5!)-Z^5-Y Z^4>P/40-Z^5-Y Z^4>0. $
Each count error is paid once per distinct product. A survivor has at most $(L+1)/ln Y$ prime factors. The product bounding $1/R_e$ through 400, times $exp(500/(400 ln 400))$ for larger factors, is below 14. This proves the required bound.

#sec("08   /   COMPOSITE MODULI")[The remaining logarithmic range]
For $L>=500$ take $Y=L^4$, $T=ln Y$ and $A=.3+ln(1+T)$. We show
$ sum_(29<q<=Y) ln((1-1/q)^(-1))<=A. $
Begin the full Euler product at exponent $1+1/T$. The product is at most $1+T$ by comparing its series with an integral. Moving the exponent down to one increases its logarithm by at most
$ 1/T sum_(q<=Y) (ln q)/(q-1)<= 2+2/T. $
Indeed, the part with denominator $q$ uses $floor(Y/q)>=Y/(2q)$ and the factorial bound. The remaining sum before division by $T$ is bounded by
$ sum_(n>=2) (ln n)/(n(n-1))=ln 2+sum_(n>=2)(ln(1+1/n))/n<2. $
Now subtract the log product through 29, which exceeds 1.84. Since $T>24$, this proves the claim.

== Choosing a surviving modulus
Let $m$ be the least even integer with $m>=4A$. Inclusion-exclusion through order $m-1$ gives main coefficient at least $exp(-A)-A^m/m!>exp(-A)/2$. Indeed $m!>=(m/exp(1))^m$ and $ln 4>1.38$ bound the subtracted term by $exp(-.38m)$, less than $exp(-A)/2$ for $A>3$. There are at most $Y^m$ distinct products. At $L=500$,
$ 24<T<25, quad A<3.56, quad (4A+2)T<.82L, quad A+ln(2M/eta)<.18L. $
The last two left sides divided by $L$ decrease. For the first use $(4A+2)(T-4)>16T/(1+T)$, and for the second use $4/(1+T)<A$. Therefore $P exp(-A)/2>Y^m$. Every required class has a survivor.

As $1/R_e<=1+log_2 e<=2L$, the final bound follows from the value at 500 and monotonicity,
#key[$ beta_p/R_e <= (2L(L+1))/(L^4 ln(L^4)) < B_*. $]
The first stage uses an elementary finite product rather than a prime count in a progression of modulus $M$. In the second stage the cutoff grows with the population, so a fixed lower bound on $R_e$ is unnecessary. Both calculations still hold for $M=16Q$, as used in § 12.

#sec("09   /   WEIGHTS")[How much one label can carry]

For $g divides Q$ and integer $r$, let $a(g,r)=0$ outside $1<=r<=7$. Inside that range use the table in #raw("packing.txt") in units of $10^(-5)$. Read its 104 given rows and complete it by increasing $g$. When a row is unspecified, take the greatest values allowed by 1, the entries at the immediate divisors and the remaining amounts in the following inequalities.
#key[$ sum_(j in J, j divides D) a(D/j,floor(s/j))<=1 quad (D divides Q, 0<=s<384, s in ZZ). $]
A new row occurs at most once per inequality. When filling it, count already processed terms and leave future terms at zero. The checker then tests all 2,211,840 inequalities, of which 17,094 are equalities. It also checks $0<=a<=1$ and $a(g',r)<=a(g,r)$ for $g divides g'$. No optimality of these weights is required.

Take a selected $p=2N+c$. For $X/8<=x<X$ with $p-8x in V$ and $gcd(x,p)=1$ we have $x>=c/2$ and $96x<=N-c$. By Lemma 2 assign $x$ to one $y=j x in W_p$. At fixed $y$ use $D=gcd(y,Q)$ and $s=floor(8y/X)$. Then $j divides D$, $D/j divides gcd(x,Q)$ and $floor(s/j)=floor(8x/X)$. Distinct $x$ use distinct $j$. By monotonicity their total weight is at most one. The positive nonunits below $X$ number at most $X beta_p$ by counting all multiples of the prime factors. Thus Lemma 1 gives
$ sum_(X/8<=x<X, p-8x in V)a(gcd(x,Q),floor(8x/X)) <= abs(E_h)+(p/2+X) beta_p <= abs(E_h)+1.02 N beta_p. $

== A fixed odd speed
Choose uniformly among the moduli, one per reduced class modulo $8Q$. For fixed odd $v$, the chance of $p equiv v space ("mod" 8)$ is $1/4$. Given this event, $x=(p-v)/8$ is uniform modulo $Q$ subject to $gcd(v+8x,Q)=1$. There is no restriction at 2. At an odd prime $q divides Q$ the excluded residue is nonzero when $q divides.not v$. The power of $q$ in $gcd(x,Q)$ then has the same law as at $v=1$. When $q divides v$, exclusion forces that power to zero. Local choices are independent. The monotonicity of $a$ therefore makes its mean in a fixed bin at least the mean $b_r$ at $v=1$.

Multiply the exact local counts to compute $b_r$. For the step function $b(z)=b_(floor(8z))$ with zero extension the integral and total variation are
$ B_0=40373844486114757/196199055360000000, quad D_b=3728555780665721/6131220480000000. $

#sec("10   /   LOWER BOUND")[From centers to a lower bound]

Fix $e in E_h$, $Delta=e/(8X)<1/16$ and $z_u=(p_0-u)/(8X)$. Take integer centers $u$ coprime to $e$ for which
$ 1/8 + Delta <= z_u < 1-Delta. $
As $2N+h-8X>3N/2$ and $h<X$, such a center lies in $(3N/2,2N]$. Before choosing $p$ select a speed $v$ among $u-e,u,u+e$ using § 3. It is odd since $e$ is even. Drop the center if any of these three candidates has coordinate $z_v$ in
$ [r/8, r/8+eta N/(8X)] quad (1<=r<=8). $
The corresponding intervals in $u$ have total length at most $24 eta N$. For all remaining centers the value $x/X=z_v-(p_0-p)/(8X)$ stays in the same bin as $z_v$ whenever $x$ is integral. Thus each selected speed has expected weight at least $b(z_v)/4$. A given speed can serve at most three centers.

== Allowing the least favorable choice
The step function $b_-(z)=min_(abs(w-z)<=Delta)b(w)$ has integral at least $B_0-Delta D_b$. Each jump can lower the larger side for length at most $Delta$. The interiors of the jump neighborhoods do not overlap. Up to endpoints $b_-$ vanishes off the chosen range. For every interval the count of integers coprime to $e$ is length times $R_e$ with error at most $2^(omega(e))<=2sqrt(e)$ by inclusion-exclusion. For the last bound handle the possible primes 2 and 3 together and use $2<=sqrt(q)$ for the others.
There are at most 16 breakpoints before the 24 deletions. Counting the separate intervals and endpoints costs less than $1000sqrt(N)$. Average the inequality in § 9. The sum over centers is divided by 12, and the two losses at nonunits together cost at most $1.02 N R_e B_*$. Since $1000sqrt(N)/(8X R_e)<10^(-8)$ by $1/R_e<=2L$, we have
$ abs(E_h)>= (8X R_e)/12 (B_0-(e D_b+24 eta N+12.24 N B_*)/(8X)-10^(-8)). $

The parenthesis exceeds $I_1=.198$ if $e<=h/4$, and $I_2=.187$ otherwise. Write $I(e)$ for the applicable value. Taking the strongest bound gives
#key[$ F=max_(e in E_h) 2R_e I(e), quad abs(E_h)>= X F/3. $]

#sec("11   /   UPPER BOUND")[Restrictions on the missing speeds]
Take even representatives in $[h/2,h), [h/8,h/4), [h/32,h/16),...$ and pair each with its half if even. This partitions the even integers in $(0,h)$. At most one per group belongs to $E_h$. Paired values have equal totient ratios. The representatives below $h/4$ and the rest have main counts $lambda_i h/3$ for $lambda_1=1/4$, $lambda_2=3/4$. A contributing representative $m$ in class $i$ must have
$ w(m)=product_(q divides m,q>2) q/(q-1)>=I_i/F. $
Here and below the product is over primes. In the upper group $I_2$ works for either member, including a possible half equal to $h/4$. Split each class by its set $S$ of prime factors from $P={3,5,7,11,13}$. Put
$ pi_S=product_(q in S)1/q product_(q in P without S)(1-1/q), quad w_S=product_(q in S)q/(q-1), quad w(m)=w_S L_m. $

In each of these 64 classes set $C=lambda_i pi_S h/3>10^(-9)N$. For $gcd(d,30030)=1$ the count of representatives divisible by $d$ differs from $C/d$ by at most $10^5 L$. Indeed use at most 30030 residue classes per interval, fewer than $L$ nontrivial intervals and a geometric tail of length below 2. Expand
$ L_m=sum_(d divides m,gcd(d,30030)=1) mu^2(d)/phi(d). $
Since $sum_(d<=h)1/phi(d)<=2L(1+L)$, the error in summing $L_m$ is at most $10^6 L^3<10^(-6)C$, also sufficient for the class size itself. Divide the main term by $C$ and extend to the product of $1+1/(q(q-1))$ over $q>=17$. Its log is bounded by
$ sum_(17<=q<=4096) 1/(q(q-1))+1/4096<.0174. $
Thus the mean of $L_m$ is below $1+xi$ with $xi=1/55$, including both errors. Write $z=1/F$, $a=w_S/I_i$. Markov's inequality on $L_m-1$ bounds the contributing fraction by $f_a(z)/z$, with
$ f_a(z)=cases(z & z<=(1+xi)a, xi a z/(z-a) & z>(1+xi)a). $
Combining with § 10 gives
#key[$ 1<=(1+10^(-6)) h/X sum_(i,S)lambda_i pi_S f_(w_S/I_i)(z). $]
The sum is convex between breakpoints, increasing before the first and decreasing after the last. Exact evaluation at the breakpoints gives a maximum at $5600/1089$. Including $h/X$ it equals $360012800/362270733$. Even after the count error this is less than one, proving the third row of Theorem 1.

#sec("12   /   PARITY")[Allowing larger even speeds]
For Theorem 2 allow $U<=9N/4$. Call an odd modulus free if it is absent from $V$. Let $q=2N+c$ be free with $0<c<=.001N$ and all prime divisors above 96. Put $Y=7N/768$. Use even roots $y$ with $c/2<=y<=Y$ and $gcd(y,q)=1$. Discard a root if $q+k y in V$ for any $1<=k<=96$. For each remaining root,
#key[$ q-8y in V quad ==> quad exists j in J : j y in W_q. $]

To reuse Lemma 2 check the extra possibilities. At $d=j y<=N/4$ the first test in § 3 permits equality. For $N/4<d<=48Y=7N/16$ put $D=q-d$ and use the same shifted test. In $abs(s N+v)<D$, $v equiv -s d space ("mod" D)$, a new value $s=-4$ requires $v>4N-D>2N$. But $4d<2N$ and $4d+D>U$. At $-3$ we have $3d<D$, $3d+D>U$ and $3d<=3N-D$. The cases $-1,-2$ add only $q$ and $q+d$, both absent. The cases $0,1$ work as before.

In the second test with $D=q-i y$, step $j y$, $i+j<=96$, we have $2D-j y>=2q-192Y>9N/4$. At $j>=i$ the extra candidate $D+j y$ is excluded by the choices of modulus and root. The prime guards still apply. A witness using only speeds below $q$ is also a witness with all speeds counted.

== First condition of Theorem 2
Suppose $L>=100$ and the odd speeds do not exceed $2.00086N$. In §§ 8 to 11 use
$ H=.00087, quad h=H N, quad X=Y/2, quad M=16Q, quad eta=.00000012. $
Dusart supplies a free prime just above $2.00086N$ and at most $2N+h$, giving $E_h!=emptyset$. The sieve in § 8 still works with doubled $M$. The chosen $q$ are odd and above $2.00086N$, so they are free and no root is discarded. Take $y=2x$ for $X/8<=x<X$ and use the weights for $x$, dividing the labels $2j x$ by two. Nonunits among the $x$ still cost at most $X beta_q$.

For odd $v$ the chance of $q equiv v space ("mod" 16)$ is $1/8$. Conditionally $x=(q-v)/16$ gives the same mean bound since 16 is a unit at every odd prime. Use $16X$ in place of $8X$ and 24 in place of 12, so $abs(E_h)>=X F/3$ still follows. The new expression
$ B_0-(e D_b+24 eta N+24.48 N B_*)/(16X)-10^(-8) $
permits $I_1=.195$ and $I_2=.189$. The maximum in § 11 is now $2240/429$, giving $89088/89375$ after multiplication by $h/X$. Even with the error factor $1+10^(-6)$ the product is below one.

#sec("13   /   ABSENT PRIMES")[Odd speeds above a missing prime]
Let $p$ be a free prime with $abs(p-2N)<.01N$. First take $p=2N+c$, $c>0$, and an odd speed $p+d$ with $d>=2c$. Then $d$ is even and $d<=N/4$.

+ If $d$ is absent, $2d,d/2$ are present by the low test. At center $p-d$ with step $d$ the missing $p$ leaves $p-d$ or $p-2d$. The first puts $d/2$ in $W_p$, the second puts $d$ there.
+ If $d$ is present and $H_(d/2)>0$, then $d/2 in W_p$.
+ If $d$ is present but $H_(d/2)=0$, center $p-d/2$ with missing step $d/2$ forces $p-d$, so $H_d>=3$.

These centers lie in $(3N/2,2N]$ and are coprime to their steps. A witness corresponds to at most two $d$ and a triple to one. Thus Lemma 1 implies
#key[$ abs({v in V:2 divides.not v, v>=2N+3c})<=2abs(W_p)+T_p<=2(abs(E_c)-1)<c. $]

Now take $p=2N-a$, $a>0$. An inverse at each index shows $H_b>=1$ since $p<2N$. Hence $sum_b(H_b-1)=(a-1)/2$. For every speed $p+d$, $1<=d<=N/4$, charge $d$ if $d$ or $p-d$ is present. Otherwise $2d$ is present and center $p-d$ with missing step $d$ forces $p-2d$. Charge $2d$. Two charges to $r$ require $r,p-r,p+r$ all present. The total is at most $(a-1)/2$. The remaining tail lies in $(p+N/4,9N/4]$ with at most $(a+1)/2$ odd integers. In all, at most $a$ odd speeds exceed $p$.

== A common count for both bands
Put $h=H N$ with $5520<=h<=.001N$ and take $e in E_h$ maximizing $R=R_e$. Suppose we have one free $q$ as in § 12 in each odd class modulo 16 in $(2N,2N+h]$. Use $beta_q<=B R$ for composites and zero loss for primes. Assume at most $T N R$ odd speeds exceed the least such $q$. Use centers coprime to $e$ in
$ [q_max-8Y+h, q_min-16Y/3-h) subset (3N/2,2N]. $
Whole periods give at least $(8Y/3-4h)R$ centers. Each requires an odd $v$ among $u,u plus.minus e$. Choose $q equiv v space ("mod" 16)$, giving even $y=(q-v)/8$ in $(2Y/3,Y]$. Discards require $q+k y$ with $k<42$ since $42(2Y/3)>N/4$, costing at most $42T N R$ roots per modulus. Nonunits cost at most $Y beta_q$. Per label at most nine $j in J$ fit, by counting $2j_*<3j<=3j_*$ for the largest $j_*$. A speed serves at most three centers. By $abs(E_h)<=.91h R$ and Lemma 1 we obtain
#key[$ (8Y)/(3N)-4H<=24(9(.91H+1.02B)+42T). quad "(1)" $]

#sec("13   /   ABSENT PRIMES")[Choosing eight free moduli]

== Second condition of Theorem 2

At $L>=500$ put $tau=2 times 10^(-6)$ and $H=.000096$. By the bounds on the previous page at most $tau N/L$ odd speeds exceed $2N+3tau N/L$. In each odd class modulo 16 the primes in $(2N+3tau N/L,2N+h]$ have log sum exceeding $tau N(L+1)/L$. Indeed Theorem 1.2, (1.10) and (1.11) of @bmor give the sufficient inequality
$ H/8-1/L ( (3tau)/8+(4+H+3tau/L)/840 ) > tau (L+1)/L. $
It holds at 500 and improves thereafter. Each log is less than $L+1$, so a prime is free in every such class. Any one gives $E_h!=emptyset$ by Lemma 1. As $1/R<=2L$, take $T=2tau$, $B=0$. In (1) the left side exceeds the right by $114727/112500000$, a contradiction.

== Third condition of Theorem 2

At $L>=1000$ put $tau=10^(-8)$ and $H=.00009$. The given free prime $p=2N+c$ gives $E_h!=emptyset$. Above $2N+3tau N$ there are at most $2tau N R$ odd speeds. Indeed if $c>=5520$ use $abs(E_c)<=.91c R$ since $R$ bounds every ratio in $E_c$. Otherwise $c<=2tau N R$ follows from $R>=1/(2L)$. For $T=2tau$ and $B=10^(-5)$ the contradiction in (1) has margin $453577/112500000$. It remains to supply the moduli.

In each odd class modulo 16 use $(2N+3tau N,2N+h]$. Set $P=(H-3tau)N/16$, $Z=10^9/R^2$, $D=ln Z$ and $A=2.1+ln(1+D)-ln 2$. By § 8 the Euler logarithm through $Z$ excluding 2 is at most $A$, since $D>20$. Sieving through order $m-1$ for the least even $m>=4A$ leaves at least
$ P exp(-A)/2-Z^m, quad exp(-A)/2>.12/(1+D)>=.12 R/22. $
Indeed $R(1+ln(10^9/R^2))$ increases to a value below 22 at 1. Also $D<=ln(4 times 10^9 L^2)$, whose upper bound is below 36 at 1000. At this bound $(4A+2)D<.82L$ follows at 1000 and continues by $(4A+2)(D-2)>8D/(1+D)$. Thus $Z^m<10^(-5)R P$.

Larger prime divisors have total reciprocal sum at most $P/(Z-1)+1+ln(3N)$ over all candidates, since each prime $r>Z$ occurs at most $P/r+1$ times. Discarding candidates with sum above $10^(-5) R$ costs less than $.00011 R P$ by $R>=1/(2L)$ and $L>=1000$. This leaves more than $.005 R P>2tau N R$ candidates in each class. At least one is free, completing Theorem 2.

#sec("14   /   TWO MODULI")[A longer interval below twice the population]

#key[*Theorem 3.* Suppose $L>=24$, $U<=9N/4$ and at least one prime $p$ in $[2N-.0015N/L,2N)$ is absent. Then there is a successful time.]

This argument allows 750 times the width of the lower half of the second interval in Theorem 2. At the single offset $p=2N-1$ the result of Bettner and Rizzo @br allows a higher maximum speed. We continue to argue under the failure assumption.

== Five inverse tests
Put $p=2N-a$. For $1<=x<=N/36$ let $A_j,B_j,C_j$ denote the presence of $j x,p-j x,p+j x$ respectively. Say that a class is repeated if $H_b>=2$. We claim that $B_4$ requires $C_14$, $C_18$ or a repeated class at $j x$ with
$ S={2,4,6,8,12,16,18,24,36}. $

For $i=2,4,6$ we have $A_i or A_(2i)$ by § 3. At $d=18x<=N/2$ we have $A_18 or A_36 or C_18$. For $d<=N/4$ use § 3 again. Otherwise take $D=p-d$, $b d equiv -1 space ("mod" D)$ and time $(b+1/N)/D$. A blocker satisfies $abs(s N+v)<D$, $v equiv -s d space ("mod" D)$ for an integer $-4<=s<=1$. Here $1.49N<D<1.75N$.

Values $s=1,0$ give nothing since $D-d>D-N$ and a positive multiple of $D$ is too large. At $s=-3,-4$ candidates up to $3d,4d$ respectively are too small since $3d<=3N-D$ and $4d<=4N-D$, while $3d+D>U$. The others leave $d,2d,p,p+d$ and $p$ is absent.

For each pair below take the inverse of $j x$ modulo $D=p-i x$. Indeed $gcd(x,p)=1$, each prime dividing $j$ divides $i$ and is smaller than $p$, $N<D<2N$, $0<j x<D$ and $2D-j x>=2p-48x>U$. Only $D,j x,D plus.minus j x$ can block.
$ (2,4), quad (12,4), quad (2,16), quad (8,16), quad (12,24). $

#sec("14   /   TWO MODULI")[A common set of centers]

Suppose $B_4$ holds and none of the conclusions holds. Then $A_4$ fails and $A_2,A_8$ hold. The first test forces $B_6$ since $B_2,C_2$ fail. Thus $A_6$ fails and $A_12$ holds. The second forces $B_16$, excluding $A_16$. The third and fourth force $B_18,B_24$ since $C_14,C_8$ fail. This excludes $A_24$. The fifth forces $B_36$ since $C_12$ fails. Neither $A_18$ nor $A_36$ can hold, a contradiction.

For fixed $j in S$, distinct $x$ give distinct signed classes since $p$ is prime and $x<p/2$. By § 13, among $1<=x<=N/36$ there are at most $9(a-1)/2+2a<13a/2$ instances of $B_4$. If $4x$ is absent, $B_4$ or $C_4$ holds. As $4x<=N/4$, the latter costs at most $(a-1)/2$ instances. Hence $4x$ is absent fewer than $7a$ times.

Set $h=.004N$. In each odd class modulo four, primes in $(2N,2N+h]$ have log sum divided by $N$ bounded below using the two classes modulo eight, as in § 7 @bmor, by
$ 2(.004/4-.000584(4.004)/L)>.0015(1+1/L). $
Each log is below $L+1$ so each class has more than $a$ primes. At most $a$ odd speeds exceed $p$. Each class thus has a free prime. Lemma 1 gives $E_h!=emptyset$. Maximize $R=R_e$ there, then choose a free prime $q=2N+c$ in this interval with $q equiv p+e space ("mod" 4)$.

If $e$ has $k>=2$ prime factors without multiplicity, $6 times 5^(k-2)<=e<h$. Thus $k<2L/3$, also for $k=1$. Ordering them gives
$ 1/R^2<=4 product_(j=2)^k ((2j-1)/(2j-2))^2<=4(2k-1)<16L/3, quad R L>2.1. $

#sec("14   /   TWO MODULI")[Counting the three possible speeds]

Choose all integers $x$ with
$ (a+c+e)/8<x<=N/72-e/8, quad gcd(q-8x,e)=1. $
The interval has length at least $D N$, where $D=1/72-(.0015/24+3 times .004)/8$. Each center $u=q-8x$ is in $(3N/2,2N]$. The number of choices is at least $2R D N-.13 sqrt(N)$. Indeed the factor 2 in $e$ is avoided automatically. Inclusion-exclusion for odd prime factors gives main density $2R$ and error at most $2^(omega(e))<=2 sqrt(e)<=.13 sqrt(N)$ as in § 10.

By § 3 at least one of $u,u-e,u+e$ is a speed. We use both moduli for this single requirement.
#table(columns:(1.2fr,2.9fr,1.15fr),
[Condition],[Counting argument],[Upper bound],
[$4x$ or $8x$ absent],[Use the preceding page at $x$ and $2x$.],[$14a$],
[Both present, $u in V$],[$4x in W_q$ by definition. The labels differ.],[$abs(W_q)$],
[$u-e$ or $u+e$ present],[For each sign count speeds $p-4z$ with $1<=z<=N/36$.],[$13a$],
)
Indeed $u plus.minus e$ is congruent to $p$ modulo four by the choice of $q$. The interval for $x$ guarantees that $z=(p-u minus.plus e)/4$ is in the stated range and the map is injective for each sign. By Lemma 1 and the $.91h R$ bound in § 7,
$ (2D-.91 times .004) R N<=27a+.13 sqrt(N). $
Multiply by $L/N$. Since $R L>2.1$ and $L exp(-L/2)$ decreases, this is impossible by
#key[$ (2D-.91 times .004) 2.1-27 times .0015-.13 times 24/(2.7)^12>.003. $]
This proves Theorem 3 without an assumption on the availability of any other absent prime.

#sec("APPENDIX A")[Two intervals beyond the 96-step test]

The next conclusions are separate from the height bounds. Under the failure assumption let $p=2N+c>U$ be odd with $0<c<=N/8$ and every prime factor above 200. Take $gcd(x,p)=1$, $c<=x$. Write $[i]$ for the least nonnegative residue of $i x$ modulo $p$, $b_j=min([j],[-j])$. If $p-8x in V$, one of the listed $j$ gives $b_j in W_p$.

#table(columns:(1fr,4.8fr),[$p/x$],[$j$],
[$[75,77]$],[$1,...,22,24,25,26,28,30,32,34,36,40,42,52,60,72$],
[$[91,93]$],[$1,...,30,32,33,34,35,36,38,40,42,45,52,70$])
Put $P=p/x$, $C=c/x$ so $P$ varies over a listed interval and $0<C<=1$. Choose $D=i x+b p>0$, $d=j x+f p$. When $gcd(D,d)=1$ take $a d equiv -1 space ("mod" D)$ and use $(a+s/N)/D$ for $s in {-1,0,1}$. A blocker requires integers $k,z$ with
$ v=k d+z D, quad 0<v<p, quad abs(s v-k N)<D. $
Indeed $k$ is congruent to $-a v$ modulo $D$. Bound the search using $abs(k)N<D+abs(s)p$ and $abs(z)D<p+abs(k d)$. After division by $x$ the extrema of the ratios of affine forms with positive denominator occur at corners of the closed rectangle. Use both signs for the absolute value. Retain a candidate if each of
$ v, quad p-v, quad 2D-2s v+2k N, quad 2D+2s v-2k N $
has a positive maximum after division by $x$, even at different corners. For $m=k j+z i=0$ a candidate would be a multiple of $p$. Otherwise use $v=[m]$.

If a prime divides both forms it divides $i f-j b!=0$ since $gcd(x,p)=1$. All its prime factors in the trace are at most 200. Thus $r=x/p$ modulo such a prime is defined. Include the alternatives $i r+b=j r+f=0$ in that field, with distinct residues mutually exclusive. For $0<abs(j)<=100$, $[j]$ is coprime to $p$. If $[j]<=(N-c)/2$ use $[j]$ or $2[j]$ by § 3. If $[j]<=N$ the time $1/[j]$ requires a positive multiple below $p$.

The two traces have 382 and 454 premises, with 281 and 222 deductions respectively. They use unit propagation as in § 5. A label now allows $j x equiv plus.minus b_j space ("mod" p)$. The weights for ordinary multiples do not account for all these possibilities.

#sec("APPENDIX B")[Two further local restrictions]

== Two candidates in place of three

Use the test of F. Peng (§ 5.2) @peng. Dumitru and Nacu (§ 8) @dn use the same modulus in a broader list of cases. Suppose a successful time does not exist. Let $e>=1$ be missing, $gcd(u,e)=1$ and
$ 2u>U, quad Q=2u+e<=3N. $
At $a/Q$ with $a u equiv 1 space ("mod" Q)$ only residues $0,plus.minus u,plus.minus 2u$ before multiplication by $a$ can block. Since $Q>2u>U$, the only possible speeds are $e,u,u+e$. Thus $u$ or $u+e$ is present.

Apply this to the counts in § 2. If $p,p+e$ are both free odd moduli, $u=p-2x$ satisfies these hypotheses, $1<=x<p/2$ and $x,2x$ are present, then
#key[$ x in W_p union W_(p+e). $]
Using this implication many times would require controlling the availability of pairs of moduli at the specified distance and the coprimality restriction.

== Six possible repetitions below twice the population

Let $1.99N<p<2N$ be a free prime, $U<=2.01N$ and $1<=x<=N/48$. If $p-8x in V$, then $H_(j x)>=2$ for at least one $j in {4,6,8,12,18,24}$. Here a repeated class suffices without any condition on its predecessor.

Suppose otherwise. Then $8x$ is absent so $4x$ is present by the low test and $p plus.minus 4x$ are absent. Apply the inverse test with $D=p-4x$, $d=8x$. This forces $p-12x$. Hence $12x$ is absent, $6x,24x$ present by the low test, and $p plus.minus 6x,p plus.minus 24x$ absent.

Next take $D=p-6x$ with $d=12x$ and then $18x$. The former forces $p-18x$ and the latter forces $18x$, since $p+12x$ is ruled out by $p-12x$. This is a repetition. In all three tests $gcd(D,d)=1$, $N<D<2N$ and $2D-d>U$, so only $D,d,D plus.minus d$ can block at $a/D$ for $a d equiv 1 space ("mod" D)$.

#sec("APPENDIX C")[An injective count of large speeds]
The following strengthening of the positive-offset estimate in § 13 is independent of the proofs of Theorems 1 to 3. Use the assumptions of Lemma 1 and let $D=max(U-p,0)$. Write $m$ for the number of speeds in $(2N,p)$ plus the number of odd speeds above $p$.
#key[$ 1+m+abs({b in W_p: 2b>=c, b>D}) <= abs(E_c)+(p+D)beta_p/2. $]
Omit the last term for a prime. Thus for a free prime there are at most $abs(E_c)-1$ odd speeds above $2N$. If $p>U$ this count includes all speeds above $2N$.

Restrict $X_i,Y_i$ to unit exceptions as in § 2. Record $L_i$ if neither occurs at an odd $i<c$, or if $i in E_c$ and $X_i$ fails. With $l$ such records, § 2 gives
$ 1+l+abs(W_p)+T_p<=abs(E_c)+p beta_p/2. $
In particular $i<c$, $H_i=0$ and $H_(2i)>=2$ allow $L_i$. If $i$ is even this uses § 3 to obtain $2i in V$.

For a speed $p-d>2N$ use $L_d$ if $d$ is odd or absent. Indeed $H_d>0$ rules out $X_d$. For odd $d$, $Y_d$ requires $d$ as the unique speed in its class, and for absent even $d$ the low test gives $2d$. Otherwise $d=2r$ is present. Here $H_d>=2$. Use $r in W_p$ if $H_r>0$ and $L_r$ otherwise. The two types of records $L$ are disjoint by the value of $H$. All labels used in $W_p$ satisfy $2r<c$.

Now take an odd speed $p+d$ with $d=2r<=D<=N/4$. Skip nonunits $d$, at most $D beta_p/2$ cases by counting multiples of prime divisors among the $r$. There is no loss for prime $p$.

#sec("APPENDIX C")[Possible collisions in the count]

In the following table $p+d$ is present and $gcd(d,p)=1$. A center test with missing step $s$ at $p-s$ is used only for $s=r,d$ with $s>=c$. Then $3N/2<p-s<=2N$ and $gcd(s,p-s)=1$.

#table(columns:(1fr,1fr,3.55fr),
[$d$],[$p-d$],[Record for $p+d$],
[Present],[Present],[Use one unit at $d$ in $T_p$ since $H_d>=3$.],
[Present],[Absent],[Use $r in W_p$ if $H_r>0$, otherwise $L_r$.],
[Absent],[Present],[Use $r in W_p$. The low test gives $r in V$.],
[Absent],[Absent],[Use $L_d$ if $d<c$, otherwise $d in W_p$.],
)

In row two, $H_r=0$ implies $r<c$. Otherwise the center $p-r$ with step $r$ would require one of $p-d,p-r,p$, all absent. In row three, if $d<c$ the earlier rule for $p-d$ used $L_d$, leaving $r$ available. In row four, the low test gives $2d in V$. When $d>=c$ the center $p-d$ forces $p-2d$, giving $d in W_p$.

No two records $L$ overlap. An $L_r$ in row two has $H_r=0$ and comes from $2r$ with $p-2r$ absent. The corresponding earlier rule required $p-2r$ present. An $L_d$ in row four has $H_d>0$ and $p-d$ absent.

For $W_p$ the remaining possible collision is between row four at $d$ and a charge from $2d$. But then $2d>=2c$ and both $2d,p-2d$ are present. An additional $p+2d$ therefore uses row one. This accounts for every collision. All labels in the table are at most $D$, which proves the stated inequality.

#sec("REFERENCES")[Verification and attribution]
== Reproduction
Run the four Python checks listed in the accompanying code guide. In the finite directory, build the C++17 executable and run the Python verifier with assertions enabled. A clean replay needs no external solver. The results depend on these computations. Finite checks cannot substitute for the reductions from the speed problem. In particular the product estimates and prime theorems are used mathematically.
== Research roles
HyeongJun Yeo set the goal and ran the AI. GPT-6.3 Astra (OpenAI), running in Codex, developed and checked the arguments and the calculation files. Yeo does not claim credit for finding the proofs. The external results, especially those of Ren, are essential to the stated dependencies. No human expert has yet reviewed these proofs. There is no Lean formalization of these results. The literature comparison does not establish priority.
== References
#block[
#set text(font: "Libertinus Serif", size:10pt, lang:"en")
#set par(leading:.52em,spacing:.6em)
#bibliography("references.bib",style:"ieee",title:none,full:true)
]


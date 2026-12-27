# Directed network decomposition with $k$ colours and the girth of digraphs

HyeongJun Yeo

College of Pharmacy, Yonsei University

@abstract Every digraph on $N$ vertices has a colouring with $k$ colours in which any two vertices of the same strongly connected component of a colour class are at distance at most $C_kN^{1/k}$ in the whole digraph. It follows that a digraph whose vertices cannot be coloured with $k$ colours without a one-coloured directed cycle has a directed cycle of length at most $C'_kN^{1/k}$. For every fixed $k\ge 2$ both bounds are sharp up to the constant. For $k=2$ the second statement is a conjecture of Mohar, reported by Keevash, Li, Mohar and Reed in 2013. The proof was found by an AI (Claude Opus 5.6) and is written in full in Lean 4. No human expert has read it.

## 1. Results

A digraph $D$ on $N$ vertices is given. Loops and pairs of opposite arcs are allowed. Write $d(u,v)$ for the length of a shortest directed walk from $u$ to $v$ in $D$. For a colouring of the vertices we look at the strongly connected components of each colour class, that is, of the subdigraph induced by one colour.

> **Theorem 1 (directed network decomposition).** For every $k\ge 2$ there is a constant $C_k$ such that, for every integer $g\ge C_k$ with $C_kN\le g^k$, every digraph on $N$ vertices has a colouring with $k$ colours in which any two vertices $u,v$ of the same strongly connected component of a colour class satisfy $d(u,v)\le g$. Distances are measured in the whole digraph.

So with $k$ colours, directed distance $O_k(N^{1/k})$ inside the components is always possible.

> **Theorem 2 (girth).** Call $D$ $k$-colourable if its vertices can be coloured with $k$ colours so that no directed cycle has only one colour. Let $G(k,N)$ be the largest girth (length of a shortest directed cycle) of a digraph on $N$ vertices that is not $k$-colourable. For every $k\ge 2$ there is a constant $C'_k$ with $G(k,N)\le C'_kN^{1/k}$ for all $N\ge 1$.

Keevash, Li, Mohar and Reed [1] proved, for $k\ge 2$ and $N\ge 3$,

$$ \lfloor N^{1/k}\rfloor\ \le\ G(k,N)\ \le\ (3\log N\,\log\log N)^{1-1/k}\,N^{1/k}, $$

with logarithms to base 2. The introduction of that paper says that one of its authors (Mohar) had conjectured $O(\sqrt N)$ for $k=2$. Theorem 2 gives $G(k,N)=\Theta_k(N^{1/k})$ for every fixed $k\ge 2$, and the case $k=2$ is this conjecture. We found no earlier proof, but our search was limited (Section 10). The constant from the proof is about 2 to the power $O(k^22^k)$, far too large for graphs of practical size.

**Theorem 1 gives Theorem 2.** Let $D$ have girth larger than $2g$ and take the colouring of Theorem 1. If a class contained a directed cycle, then a loop, or two vertices $u\ne v$ on the cycle, would give a closed walk of length at most $2g$, and it contains a cycle of length at most $2g$. So $D$ is $k$-colourable. Hence, if $D$ is not $k$-colourable, its girth is at most $2g$ for the least $g$ allowed in Theorem 1. This $g$ is at most $\max(C_k,(C_kN)^{1/k})+1$, which is at most a constant times $N^{1/k}$ because $N\ge 1$.

**Theorem 1 is best possible up to the constant.** The digraphs of Section 8 have $r^k$ vertices and girth $r$, and with $k$ colours some class contains a directed cycle. For an arc $u\to v$ on it, $d(v,u)\ge r-1$.

**The undirected case is easy and essentially known.** An undirected graph is the special case in which every arc has its reverse. Linial and Saks [2] have $k$ colours with diameter $2N^{1/k}\log N$. For fixed $k$ the logarithm can be removed by the method of minimal separating sets that Papasoglu used for the Uryson width [3] and for graphs of polynomial growth [4, Lemma 2.3]. In our setting it takes a few lines.

> **Claim.** Let $c_1=1$ and $c_k=2^{-k}c_{k-1}$, let $n$ be a multiple of $2^{k-1}$, let $G$ be an undirected graph and $S$ a set of vertices with $|S\cap B(v,n)|\le c_kn^k$ for every $v$. Then $S$ can be coloured with $k$ colours so that every component of a colour class has diameter at most $2n$ in $G$.

*Proof.* Let $k=1$. If a component of $G[S]$ has diameter larger than $2n$ and $v$ is in it, then it is not contained in $B(v,n)$, so it has a vertex at each distance $0,\dots,n$ from $v$. That is $n+1$ vertices of $S$ in $B(v,n)$, a contradiction. Let $k>1$. Let $Y\subseteq S$ be a smallest set such that all components of $S\setminus Y$ have diameter at most $2n$, and give $S\setminus Y$ the first colour. Take any $v$. One of the levels $L$ at distance $r\in(n/2,n]$ from $v$ has at most $c_kn^k/(n/2)$ vertices of $S$. Replace $Y$ by $(Y\setminus B(v,r))\cup(L\cap S)$. Every component of the rest lies in $B(v,r-1)$ or in a component of $S\setminus Y$, so this set is also allowed. As $Y$ is smallest, $|Y\cap B(v,n/2)|\le|L\cap S|\le 2c_kn^{k-1}=c_{k-1}(n/2)^{k-1}$. By induction $Y$ can be coloured with $k-1$ colours, with diameters at most $n$. ∎

In a digraph this exchange fails. The set of vertices reached from $v$ in $r$ steps can be cut off by one level, but its vertices need not reach each other, or $v$, by short walks. So the inside of the ball is not a finished piece. This text treats the directed case, with a different proof.

**What the machine has checked.** The project uses Lean 4.37.1 and Mathlib v4.37.1 and only the axioms propext, Classical.choice and Quot.sound.

| Statement | Lean name |
|---|---|
| Theorem 1 | `Decomp.netdecomp` |
| Theorem 1 is best possible ($N=r^k$) | `Decomp.netdecomp_sharp` |
| Theorem 2 | `Decomp.girth_upper` |
| Lower bound for the girth ($N=r^k$) | `Decomp.girth_lower` |

The kernel of Lean accepted all four. So did nanoda, a separate type checker, which checked an export of them again (19,814 declarations). All four are in one Lean project, DirectedDecomposition (15 modules, about 3,300 lines). The text below follows the formal proof, but the text itself is not machine-checked. Where they differ, the Lean files decide.

## 2. Idea

We build sets $F_1,\dots,F_k$ such that no vertex lies in all of them and, for every $c$, the strongly connected components of $V\setminus F_c$ are **tight**: any two vertices of a component are at distance at most $g$ in $D$, in both directions. Then we give $v$ a colour $c$ with $v\notin F_c$.

$F_c$ is made by cutting out levels of balls, as in region growing. The usual loss is logarithmic, because the number of times a vertex may be close to a cut depends on $N$. We avoid it by working in rounds $T=0,1,2,\dots$. In round $T$ all balls have radius about $g$, but the cuts use only windows of length about $g/2^T$, and the number of relevant vertices in a ball gets smaller by a factor exponential in $T$. The densities of cuts grow like $8^T$, while the share of the vertices that can still be hurt decreases like $2^{-3kT}$. The sum over the rounds converges, so no logarithm is left.

There are two difficulties. First, a cut for colour $c$ must avoid the vertices that already lie in all other $F_a$. Second, after the other colours have moved, an old ball of colour $c$ may contain too many of those vertices. The second is controlled by counting pairs $(z,y)$ with $y$ in the ball of $z$, and by one more cut that separates the vertices with crowded balls.

## 3. Notation

$V$ is the vertex set, $|V|=N$. For a direction $t\in\{\text{out},\text{in}\}$ and $R\subseteq V$, $\mathrm{ball}_t(R,x,r)$ is the set of vertices reached from $x$ inside $R$ in at most $r$ steps in direction $t$. For a set $B$ of colours, $F_B$ is the intersection of the $F_b$, $b\in B$, and $F_\emptyset=V$.

A **certificate** $(R,D)$ is defined recursively. Either $R$ is a leaf and $D=\emptyset$, or $R$ is a disjoint union $Q\cup L\cup R'$, no arc of direction $t$ goes from $Q$ to $R'$, both $(Q,D_1)$ and $(R',D_2)$ are certificates, and $D=L\cup D_1\cup D_2$. Every closed walk in $R\setminus D$ stays in one leaf, so every strongly connected component of $R\setminus D$ lies in one leaf.

Given sets $\beta(v)$ and a radius $b$, a set $S$ is a **leaf for $(\beta,b)$** if $S$ is tight, that is, $d(u,v)\le g$ for all $u,v\in S$, or if for one direction $t$ all $v\in S$ satisfy $\mathrm{ball}_t(S,v,b)\subseteq\beta(v)$. One direction serves for the whole leaf, and this matters in Section 6. If all $\beta(v)$ are empty, a leaf of the second kind is empty, because $v$ lies in its own ball. So then all leaves are tight.

For sets $X,Z$ of vertices put $S_a(X,Z)=\#\{(z,y): z\in X,\ y\in Z,\ y\in\beta_a(z)\}$.

## 4. One cut

> **Lemma 1 (growth).** Let $U_0\subseteq U_1\subseteq\dots\subseteq R$, let $w\ge 0$ be weights on $R$, $I$ a set of at least $n$ positive integers, and $1+\tau<\tau(1+\lambda)^n$. Then some $r\in I$ has $w(U_r\setminus U_{r-1})\le\lambda\,(w(U_{r-1})+\tau w(R))$.

Otherwise $w(U_r)+\tau w(R)$ grows by a factor larger than $1+\lambda$ at each $r\in I$, from at least $\tau w(R)$ to more than $(1+\tau)w(R)$.

**Cost.** Let $p(x,y)\ge 0$ and $\kappa(y)\ge 0$ be fixed. For $u\ge 0$ and a set $D$ put $\Phi_u(D)=\sum_{y\in D}u(y)+p(D,D)$. For a region $R$ put

$$ \Psi_{a,u}(R)=a\sum_{y\in R}(u(y)+\kappa(y))+2a^2p(R,R). $$

We say that $R$ is **solved at rate $a$** if for every $u$ there is a certificate $(R,D\cup E)$ with $\Phi_u(D)\le\Psi_{a,u}(R)$. Here $E$ is a small set of repairs, which is counted separately.

> **Lemma 2 (combination).** Let $L$ be cut from $R$, leaving $Q\subseteq B$ and $R'$, with $B,L,R'$ disjoint. Suppose that $p(L,L)\le\kappa(L)$, that $Q$ is solved at rate $a_1$ and $R'$ at rate $a_2$, that $a_1+\lambda+\lambda\tau\le A$ and $a_2+\lambda\tau\le A$, and that $L$ satisfies the bound of Lemma 1, with $B$ in the place of $U_{r-1}$, for the weight $w(y)=u(y)+\kappa(y)+A\,(p(R,y)+p(y,R))$. Then $R$ is solved at rate $A$.

*Proof.* First choose $D_1\subseteq Q$ for the linear cost $u$ + (cross terms with $L$) + $a_2\cdot$(cross terms with $R'$). Then choose $D_2\subseteq R'$ for the linear cost $u$ + (cross terms with $L$ and $D_1$). Adding the two bounds and the bound for $L$ gives the claim. ∎

This replaces a random choice of radii. The rates play the role of probabilities, and the choice is deterministic because every region is solved for all linear costs at once.

**Which levels may be cut.** Let $P$ be the protected set, which no cut may touch, and let $Y_i$ be finitely many sets in which we count. Fix numbers $J$, $\kappa_i=XM_i/n$ and $\kappa^s_i=XM^s_i/n$, where $X$ is larger than the number of sets. In a window of $4n$ levels of a ball with at most $M_i$ vertices in each $Y_i$ and at most $Jn$ in $P$ we drop

- the levels that meet $P\setminus A$, where $A$ is the set of repairable vertices (below). There are at most $n$ of them if $|P\setminus A|\le n$ in the region.
- the levels with more than $J$ vertices of $P$, at most $n$.
- the levels $L$ with $|L\cap Y_i|>\kappa_i$ for some $i$, at most $\sum_iM_i/\kappa_i\le n$.

At least $n$ levels stay, and Lemma 1 applies to them.

**Repairs.** The chosen level may contain up to $J$ vertices $z$ of $P\cap A$. For these we know a small ball: $|\mathrm{ball}(z,b_1)\cap Y_i|\le M^s_i$ for all $i$. So before cutting we take out, for each such $z$, a level at distance $r\le b_1$ of its small ball. This level misses $P$ and has at most $\kappa^s_i$ vertices in each $Y_i$. It exists if $|P\cap\mathrm{ball}|+\sum_iM^s_i/\kappa^s_i<b_1$. The ball inside becomes a leaf and the level goes into $E$. So one cut adds at most $J\kappa^s_i$ vertices of $Y_i$ to $E$. In Lemma 2 the sets $Q$ and $R'$ are what is left of $B$ and of the outside after the small balls and their levels have been taken out. This is why the lemma has $Q\subseteq B$, and why $B$, not $Q$, stands in the growth condition.

## 5. Solving a region inside a ball

Let $\nu(X)=\sum_i|X\cap Y_i|/M'_i+|X\cap P|/\theta'$, where $M'_i$ and $\theta'$ are the bounds that we want for the new balls in $Y_i$ and in $P$. If $\nu(X)\le 1$ we call $X$ **small**. We want leaves in which all balls of radius $b'$ in one direction are small. Let $r_s=\lfloor g/16\rfloor$.

> **Lemma 3.** Let $R$ be a region with $|R\cap Y_i|\le M_i$, $|R\cap P|\le Jn$ and $|R\cap(P\setminus A)|\le n$. Suppose that for one direction $t$ every $x\in R\cap A$ has a very small ball: $|\mathrm{ball}_t(R,x,b_1)\cap Y_i|\le M^s_i$ for all $i$, and at most $M^s_P$ vertices of $P$, with $b_1\ge b'+4n$. Let $\nu(R)\le 2^h$, $\tau2^h\le 1$, $4r_s+24n+1<g$ and $r_s\ge b'+4n$. Then $R$ is solved at rate $(8h+2)\lambda$ with at most $4h\,\nu(R)$ cuts. The lemma may be used with $A=\emptyset$. Then the condition on small balls is empty and no repairs occur.

*Proof.* Induction on $h$. For $h=0$ the region is a leaf. Call $x$ good if $x\in A$ or one of its two balls of radius $r_s$ is small.

- All vertices are good. One cut makes leaves of one direction. Use the increasing sets $U_m=\{v:\text{the out-ball of radius }b'+4n-m\text{ is small}\}$. On one side all out-balls of radius $b'$ are small, on the other side all in-balls.
- Some vertex is not good, but one of its two balls of radius $r_s+4n$ has $\nu\le 2^{h-1}$. Cut around it in this window. The inside is solved by induction. The outside has $\nu$ smaller by at least 1 and is treated by the same loop. The inside vertices are charged only once, since the rate $a_2$ of the outside grows only by $\lambda\tau$.
- Otherwise there is a vertex $x_0$ whose two balls both have $\nu>2^{h-1}$. Cut the out-ball of $x_0$. The outside has $\nu\le 2^{h-1}$ and is solved by induction. Go on inside. If there is again a vertex $x_1$ with two heavy balls, cut its in-ball. The part outside this in-ball has $\nu\le 2^{h-1}$ and is solved by induction. The part inside is tight: the out-ball of $x_1$ and the in-ball of $x_0$ both have more than half of $\nu$, so they have a common vertex $m$. For $u,v$ in this part there is a walk $u\to x_1\to m\to x_0\to v$ of length at most $4r_s+24n<g$. This is the only place where $g$ is used as a distance.

Each depth costs three more cuts, so the rate grows by a constant times $\lambda$ at each step of $h$, and not by a factor. ∎

## 6. One step for one colour

Fix $c$. Let $P$ be the intersection of the $F_a$, $a\ne c$. Adding a set disjoint from $P$ to $F_c$ keeps $F_1\cap\dots\cap F_k$ empty. Let $Y_B=F_B$ for $B\subsetneq[k]\setminus\{c\}$. We start with a certificate for $F_c$ with leaves for $(\beta_c,b)$ and want one with leaves for $(\beta'_c,b')$, where all $\beta'_c(v)$ are small. The radii are $b_1=b-8n$ and $b'=b-12n=b_1-4n$.

Let $M_B$ be the thresholds, and suppose $S_c(Y_B,Y_{B'})\le M_BM_{B'}/X$, also with $P$ in the place of $Y_B$, where $M_P\le n$. By Markov's inequality:

(a) at most $n$ vertices $z\in P$ have $|P\cap\beta_c(z)|>n$. Let $A$ be the set of all $v$ with $|P\cap\beta_c(v)|\le n$, so $|P\setminus A|\le n$.

(b) the set $Cr$ of vertices $v$ with $|Y_B\cap\beta_c(v)|>M_B$ for some $B$ has at most $M_{B'}$ vertices in $Y_{B'}$ and at most $n$ in $P$.

Take one old leaf $R$, with direction $t$.

1. **Layer cut.** Let $W_r$ be the set of $v\in R$ with $|Y_B\cap\mathrm{ball}_t(R,v,r)|>M_B$ for some $B$. If $v\in W_r$ and $u\to v$ is an arc of direction $t$, then $u\in W_{r+1}$. So the sets $W_r$ are increasing and are crossed one level at a time. This is where one direction for the whole leaf is needed. All $W_r$ with $r\le b$ lie in $Cr$, so they have few vertices in every $Y_{B'}$ and in $P$, and a window of $4n$ levels can be cut without touching $P$. On one side everything lies in $Cr$, on the other no ball is crowded. In both parts all balls have at most $M_B$ vertices in $Y_B$.
2. **Vertices of $A$.** As long as some $x\in A$ has a ball of radius $b_1$ that is not very small, cut around $x$ in the next $4n$ levels. The ball lies in $\beta_c(x)$, so it has at most $n$ vertices of $P$, and the cut can avoid $P$ completely, without repairs. The inside is solved by Lemma 3 with $A=\emptyset$. This is allowed because it contains at most $n$ vertices of $P$. After this, all $x\in A$ have very small balls, as the repairs need.
3. **The other vertices.** As long as some $x\notin A$ has a ball of radius $b'$ that is not small, cut around $x$ between $b'$ and $b_1$, now with repairs, and solve the inside by Lemma 3. In the end $R$ is a leaf with the direction $t$.

Each vertex is in one inside only, so the total rate is $a=(8h+10)\lambda$, where $2^h\ge\nu(V)$. There are at most $(4h+1)2^h$ cuts with repairs.

**What the cost controls.** The new $F_c$ is $F_c\cup D\cup E$. For another colour $a$ and $B_1,B_2$ not containing $a$, the new pairs in $S_a(F_{B_1},F_{B_2})$ have $z\in D$ (if $c\in B_1$), or $y\in D$ (if $c\in B_2$), or both. The first two are linear in $D$ and the third is quadratic. So one cost of the form $\Phi$, the sum of all these numbers and of $|D\cap Y_B|$, each divided by $X$ times its own budget, controls everything at once. With $a=O(h\lambda)$, the rates give

$$ |D\cap Y_B|\le Xa|Y_B|,\qquad \text{new pairs with } c \text{ in one of the sets}\le Xa\,S_a(\text{old sets}), $$

$$ \text{new pairs with } c \text{ in both sets}\le X\,\bigl(a\,\mathcal K+2a^2S_a(F_{B_1\setminus c},F_{B_2\setminus c})\bigr). $$

The term $\mathcal K$ comes from pairs inside one cut level $L$. If $c$ is in both sets, there are at most $\kappa_{B_2\setminus c}\cdot|L\cap F_{B_1\setminus c}|$ of them, or the same with the roles exchanged. We take the version in which the set that carries $\kappa$ has the smaller index. This is where "$j\le i$" in Section 7 comes from. The condition $p(L,L)\le\kappa(L)$ of Lemma 2 holds because $|L\cap Y_B|\le\kappa_B$ on a cut level. The repairs $E$ are few enough to be counted trivially, as all pairs with one end in $E$.

## 7. The rounds

Let $w_j=3k\cdot 2^{k-j}$, $w=w_0=3k2^k$, and let $X$ be a power of 2 with $X\ge 1+2^k+3k4^k$. In round $T$ put

$$ \Lambda=K8^T/g,\qquad n_j(T)=\Lambda^jN,\qquad m_j(T)=2X\,n_j(T)\,2^{-w_jT}, $$

$$ n=\lfloor g/(4096\cdot 2^T)\rfloor,\qquad b(T)=\lfloor g/16\rfloor-12\sum_{i<T}n(i),\qquad J=2n_{k-1}(T)/n. $$

In a round the colours are treated one after another. Let $A$ now be the set of treated colours. The level of colour $a$ is $T+1$ if $a\in A$, and $T$ if not. The state is

(i) $F_1\cap\dots\cap F_k=\emptyset$,

(ii) $|F_B|\le(1+|A|/k)\,n_{|B|}(T)$,

(iii) $F_a$ has a certificate with leaves for $(\beta_a,b(\text{level of }a))$,

(iv) $S_a(F_{B_1},F_{B_2})\le(y/X)\,m_{|B_1|}m_{|B_2|}$ at the level of $a$, for $a\notin B_1\cup B_2$, where $y=(1+|A|/k)/2$ for untreated and $(1+|A|/k)/4$ for treated colours,

(v) $|\beta_a(v)|\le N/2^{2wT'+1}$ if the level $T'$ of $a$ is at least 1.

Start with $T=0$, $F_c=\emptyset$, $\beta_c(v)=V$.

One step uses the bounds $M'_j=n_j2^{-2w(T+1)-1}$ for the new balls (this also gives $\theta'$, with $j=k-1$) and $n_j2^{-e}$ for the very small ones, with $e$ linear in $T$. Further, $h$ is linear in $T$, $\tau=2^{-O(k2^k(T+1))}$ and $\lambda=O(k2^k(T+1))/n=O(k2^k(T+1)2^T/g)$. So $a=O(h\lambda)=O(k^24^k4^T/g)$, and $a X\cdot 64k\le\Lambda$ for large $K$. We check the conditions.

- (ii): for $c\notin B$, the growth of $F_{B\cup\{c\}}$ is $|D\cap F_B|\le\Lambda n_{|B|}/(2k)=n_{|B|+1}/(2k)$, and $E$ is smaller. From $T$ to $T+1$, $n_j$ grows by $8^j\ge 2$, which gives back the factor 2 for $j\ge 1$. For $j=0$ nothing is needed, because $|F_\emptyset|=N$ always.
- $|P|\le 2n_{k-1}(T)\le 2K^{k-1}8^{T(k-1)}g/C$, because $CN\le g^k$. This is where the exponent $k$ enters. The thresholds need $m_{k-1}(T)\le n$: the factor $2^{-w_{k-1}T}=2^{-6kT}$ beats $8^{T(k-1)}2^T$.
- (iv), new pairs with $c$ in both sets: the main condition is $\Lambda^2n_im_j\le 2^w\,m_{i+1}m_{j+1}$ up to a constant, for $j\le i$, that is, $w_{i+1}(T+1)+w_{j+1}(T+1)\le w_jT+w$. It holds because $2w_{j+1}=w_j$. This is the reason for the weights $w_j$. The term $a^2S_a$ is of order $(\Lambda m_i)(\Lambda m_j)$.
- (iv) for the colour $c$ itself: $S_c\le|F_{B_1}|\cdot\max_v|F_{B_2}\cap\beta'_c(v)|\le 2n_i\cdot n_j2^{-2w(T+1)-1}$, which is below the bound at level $T+1$ since $w_i+w_j\le 2w$.
- After a full round the factor $y$ returns from $(1/4)\cdot 2$ to $1/2$.
- $2^{2wT}\le N$ as long as the procedure runs, and $N\le g^k$, so $4^T$ is small compared with $g$. Hence $n$ is large in every round, and $12\sum_in(i)\le g/128$, so $b(T)$ stays positive.

**End.** Take the first $T$ with $2^{2wT}>N$. By (v), all $\beta_a(v)$ have fewer than one element. So all leaves are tight, the components of $V\setminus F_a$ are tight for every $a$, and by (i) every vertex has a colour. This proves Theorem 1. ∎

## 8. Lower bound

It is due to Keevash, Li, Mohar and Reed [1]. Take $r$ copies of a digraph $H$ with girth at least $r$ that is not $k$-colourable, and add all arcs from copy $i$ to copy $i+1$ (mod $r$). The new digraph has girth $r$. In a colouring with $k+1$ colours without one-coloured cycles, every copy uses all $k+1$ colours, so each colour contains a cycle through all copies, a contradiction. Starting with one vertex and $k=0$ this gives $r^k$ vertices.

## 9. Related work

Keevash, Li, Mohar and Reed [1] posed the question and proved the lower bound and the upper bound with logarithms. Harutyunyan and Mohar [5] had a directed cycle of length $o(N)$ when two colours do not suffice.

Two earlier studies in the collection ai-found-math, found by GPT-6, prove $O(\sqrt{N\log\log N})$ for $k=2$ and do not reach $O(\sqrt N)$: [Sharp flow-cut gaps for skew multicut and directed linear cut](https://github.com/yeohj0710/ai-found-math/tree/main/studies/ordered-cuts) and [Directed girth when a minimum feedback vertex set contains a cycle](https://github.com/yeohj0710/ai-found-math/tree/main/studies/cyclic-feedback). Theorem 2 gives $O(\sqrt N)$. The second of them also shows that the factor $\log\log$ is needed under a different condition, a minimum feedback vertex set that contains a cycle. So that method alone cannot give Theorem 2.

The undirected case and the method of Section 1 are in Linial and Saks [2] and Papasoglu [3, 4]. Directed low-diameter decompositions, for example by Bringmann, Fischer, Haeupler and Latypov [6], cut a random set of arcs with loss $O(\log N\log\log N)$. Here we colour vertices instead, and the $k$ colours can repair each other's cuts. Premkrishna [7], by its own account made by AI systems and with a Lean proof, studies the largest acyclic sets for fixed girth. Its questions are different from ours.

## 10. What is not checked

- The text above is a guide to the Lean files. No human has compared the two.
- A second Claude session (same model) compared the four Lean statements with Theorems 1 and 2, read this text against the Lean files and searched the literature again. It found no wrong step and no earlier proof, and one missing hypothesis in Lemma 3, now added.
- "No earlier proof found" is not the same as new. Google Scholar, MathSciNet, paid papers and most theses were not searched. The short proof of the undirected claim in Section 1 is not in the Lean files.
- The dependence of $C_k$ on $k$ is not optimised. We do not know how it must grow.

## References

[1] P. Keevash, Z. Li, B. Mohar, B. Reed, Digraph girth via chromatic number, *SIAM J. Discrete Math.* 27 (2013), 693-696.

[2] N. Linial, M. Saks, Low diameter graph decompositions, *Combinatorica* 13 (1993), 441-454. Read through the account of M. Elkin and O. Neiman, [arXiv 1602.05437](https://arxiv.org/abs/1602.05437).

[3] P. Papasoglu, Uryson width and volume, [arXiv 1909.03738](https://arxiv.org/abs/1909.03738).

[4] P. Papasoglu, Polynomial growth and asymptotic dimension, [arXiv 2107.01972](https://arxiv.org/abs/2107.01972).

[5] A. Harutyunyan, B. Mohar, Two results on the digraph chromatic number, *Discrete Math.* 312 (2012).

[6] K. Bringmann, N. Fischer, B. Haeupler, R. Latypov, [arXiv 2502.05687](https://arxiv.org/abs/2502.05687).

[7] S. Premkrishna, Directed girth and acyclic sets, GitHub, 22 December 2026.

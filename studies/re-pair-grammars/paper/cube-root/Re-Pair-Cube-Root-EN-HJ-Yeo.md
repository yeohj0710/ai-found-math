# Re-Pair and the cube root of the length

HyeongJun Yeo

College of Pharmacy, Yonsei University. The proof was found and written by Claude Opus 5.6 (Anthropic). No human expert has checked it. 28 December 2026.

@abstract Re-Pair compresses a word by replacing a most frequent pair of neighbouring symbols by a fresh symbol, again and again. We show that for a word of length $n$ its grammar is at most $O(n^{1/3}\log^3 n)$ times as large as a smallest grammar. An earlier paper of this study gave $O(n^{2/5}\log^{4/5} n)$. For every fixed $k$ we also bound the size of the output by $n^{1/(k+1)}g^{k/2}$ up to logarithms, where $g$ is the size of a smallest grammar. For small $g$ this gives a bound $\exp(O(\sqrt{\log n\log g}))$. The earlier paper has a bound of this form. Here the constants are explicit and the proof is checked in Lean. The exponent 1/3 also holds when occurrences are counted with overlaps, and for the rule that replaces a most frequent substring. A bound of the same kind holds for byte-pair encoding on a list of words with counts. All these bounds are proved in Lean 4 with the depth of the grammar as a parameter. The step to logarithmic depth is a theorem of Ganardi, Jeż and Lohrey, which we cite. A weaker form with depth $O(\log^2 n)$ is proved in Lean too. So the bound $O(n^{1/3}\log^{11/3}n)$ needs no cited theorem.

## 1. Result

A straight-line grammar has one rule for each variable and no cycles, so it produces one word. Its size is the total length of its right-hand sides. Its depth is at most $h$ if every variable has a rank in $\{0,\dots,h-1\}$ and ranks fall strictly along the rules. One can take the height of a variable as its rank. References to variables with the empty word can be dropped, so we assume that there are none. Re-Pair counts disjoint occurrences, replaces them in one scan from the left, and stops when no pair has two disjoint occurrences. Ties are arbitrary. The output has two symbols for each new variable and the remaining word as start rule. We write $L=6+\lfloor\log_2 n\rfloor$.

> **Theorem 1.** Let $w$ be a nonempty word of length $n$ with a grammar of size $g$ and depth at most $h$. The output of Re-Pair on $w$ has size at most $416201\,g\,n^{1/3}L^{7/3}h^{2/3}$.

> **Theorem 2.** For every $k\ge 0$ there is a constant $C_k$ such that the size $S$ of the output satisfies $S^{k+1}\le C_k\,n\,g^{k(k+1)/2}L^{k(k+5)/2}h^k$.

> **Corollary.** For $n\ge2$ the output of Re-Pair is at most $O(n^{1/3}\log^3 n)$ times as large as a smallest grammar.

For the corollary, take a smallest grammar, of size $g$. By [1] the same word has a grammar of size $O(g)$ and depth $O(\log n)$. Apply Theorem 1 to it. For $k=2$ Theorem 2 is Theorem 1 with another constant. For $k=1$ it gives the ratio $\sqrt{n/g}$ up to logarithms, which is better when $g>n^{1/3}$. Large $k$ is better for small $g$.

Charikar et al. [3] proved the ratio $O((n/\log n)^{2/3})$ for Re-Pair, and paper [2] of this study $O(n^{2/5}\log^{4/5}n)$. We found no other bound below the exponent $2/3$. A search does not establish priority. For very small $g$ the bound $\exp(O(\sqrt{\ln(2n)\ln(2g)}))$ of [2] is better than Theorem 1. Section 11 proves a bound of this form with explicit constants. Theorems 1 and 2 are for the pair rule with disjoint counting. Section 7 treats counting with overlaps. Section 8 carries them over to the rule that replaces a most frequent substring, and Section 9 to lists of words. Section 10 proves a weaker form of the theorem of [1].

## 2. Cuts

Let $C_t$ be the set of cuts between the tokens of $w$ after $t$ steps, with both ends of $w$. So $C_0\supseteq C_1\supseteq\cdots$. Let $f_t=|C_t\setminus C_{t+1}|$ be the number of replacements in step $t$ and $E_t$ the number of inner cuts in $C_t$. Two facts from [2] are used throughout.

- **Replay.** If two factors of $w$ with the same word both begin and end at cuts of $C_t$, then they have the same inner cuts at every time $s\le t$.
- **Monotone counts.** $f_t$ never increases. If all sites in a set have the same pair of tokens at time $t$, the set has at most $2f_t$ elements.

A block between two cuts is *uniform* at time $s$ if all its tokens at that time have one word. An empty block is uniform. A step $t\ge s$ removes cuts that all have the same pair of tokens at time $s$. Let $M_{s,t}$ be the set of cuts in $C_{t+1}$ that have this pair too at time $s$ and are not next to a cut removed in step $t$ at time $s$. We say that step $t$ misses them. At least half of $M_{s,t}$ is pairwise not adjacent. Together with the removed cuts these are disjoint occurrences of one pair at time $s$, so

$$|M_{s,t}|\le 2(f_s-f_t).$$

> **Lemma 1.** Let two copies of a word agree at time $s$, with cuts at both ends $0$ and $l$. Let $0<y<l$ be a cut in both copies at time $s$, and suppose that after step $t_0\ge s$ it is a cut in exactly one of them. Then $[0,y]$ or $[y,l]$ is uniform at time $s$, or there are $t\in[s,t_0]$ and a cut $c$ with $0<c<l$ such that the block between $c$ and $y$ is uniform at time $s$ and one of the two copies of $c$ lies in $M_{s,t}$.

**Proof.** Call $c$ linked to $y$ if the block between them is uniform at time $s$. Take the first $t$ for which some linked inner $c$ has a different status in the two copies after step $t$, and then the leftmost such $c$. Before step $t$ all linked cuts agree. One copy of $c$ is removed in step $t$, the other stays. If the one that stays is in $M_{s,t}$ we are done. Otherwise it is next to a removed cut at time $s$. The removed cuts have one pair of tokens at time $s$, so both tokens at $c$ have the same word $X$, and $c-|X|$ and $c+|X|$ are linked to $y$ or are ends of the window. If one of them is an end, the block from there to $y$ is uniform. If not, the scan from the left shows that one of $c\pm|X|$ has a different status before step $t$, or $c-|X|$ has one after step $t$. Both contradict the choice of $t$ and $c$. ∎

## 3. Good offsets

Fix a time $j$. For a variable $v$ let $N_v$ be its number of copies in the derivation tree, and let $m_t(v,x)$ be the number of copies in which offset $x$ is not a cut at time $t$. Let $r(U)$ be the number of references to $U$ in the grammar and put

$$\lambda_U=\min(2f_j\,r(U),\,N_U).$$

An offset $x$ is *good* at $v$ if $8\,m_j(v,x)\le\lambda_v$. At the root $\lambda$ is zero, so this means that the offset is a cut. Up to seven good offsets are cuts in one common copy, and if there are three of them, in at least $5/8$ of all copies.

A window is a cut with its two neighbours in $C_j$. It is good at $v$ if it lies in a copy of $v$ and its three offsets are good. By replay a good window is determined by the offset of any one of its three cuts. So at most $\min(2f_j,N_v)$ inner cuts of $C_j$ are the middle of a good window at a given offset of $v$.

For each inner cut of $C_j$ go down from the root while the window lies in a child and is good there. This stops in one of these ways.

(a) The window contains a join of two symbols of the rule strictly inside. This happens for at most $2g\cdot 2f_j$ cuts.

(b) The window lies in the child $U$ of $v$, for a reference $\rho=(v,U)$, and one of its offsets is not good at $U$.

Among the cuts in (b) we put aside the *cube cuts*. These are cuts whose two tokens have one word $Q$ such that $QQQ$ occurs as three tokens in a row somewhere at time $j$. Every such cube crosses a join in some rule. For a fixed join and a fixed scale of $|Q|$ there are at most $16\cdot 48$ classes of cubes, and by periodicity all cubes of a class have the same $Q$. So there are at most $768\,gL$ words $Q$, and at most $768\,gL\cdot 2f_j$ cube cuts.

> **Lemma 2.** Let $s\le j$, and let $y_1\le y_2$ be good at $v$ and cuts at time $j$ in some copy of $v$ in which the block between them is uniform at time $s$. Then at most $L$ good windows of $v$, not of cube cuts, have one of their three cuts in $[y_1,y_2]$. This counts windows, not cuts.

**Proof.** If $y_1=y_2$, at most three windows contain this cut. Let $y_1<y_2$. Re-Pair acts on a uniform block from the left. At time $j$ the block is a row of tokens with one word $Q$, followed by at most $\log_2 n$ other tokens. In the row only the first and the last inner cut can fail to be cube cuts. At most four more windows have their middle at $y_1$ or $y_2$ or outside. ∎

## 4. One reference

Let $0\le u\le j$ and let $M\ge2$ be an integer. Each of the first $u$ steps is a phase of its own. The other steps before $j$ are divided into phases in which $f$ falls by a factor of at most $1+1/M$. There are $P\le u+2ML+2$ phases. Let $s(t)$ be the first step of the phase of $t$ and $M_t=M_{s(t),t}$. Since $M_t$ is empty for $t<u$ and $\sum_{t\ge u}f_t\le E_u$,

$$W:=\sum_{t<j}|M_t|\le \frac{2E_u}{M}.$$

Fix a reference $\rho=(v,U)$ and let $D$ be the set of middle offsets of the windows that stop there and are not cube cuts. For $d\in D$ choose a cut $x_d$ of the window that is good at $v$ but not at $U$. Let $T(d)<j$ be the last time with $8\,m_{T(d)}(U,x_d)\le\lambda_U$. So more than $\lambda_U/8$ copies of $U$ have lost $x_d$ after step $T(d)$.

For the first step $s$ of a phase let $D_s=\{d\in D:T(d)\ge s\}$, and let $p_s$ and $q_s$ be the least and the largest $x_d$ with $d\in D_s$. We divide $D$ into three parts.

**Part A.** All $d$ such that for some $s\le T(d)$ the block $[p_s,x_d]$ or $[x_d,q_s]$ is uniform at time $s$ in a copy of $v$ in which $p_s,x_d,q_s$ are cuts at time $j$. By Lemma 2 there are at most $2LP$ of them.

Now let $d\notin A$, and let $o'$ be a copy of $U$ that loses $x_d$ in some step $t_0\le T(d)$. Put $s=s(t_0)$. Among the $x_e$ with $e\in D_s$ that are cuts of $o'$ at time $s$, let $p'$ be the least and $q'$ the largest. Let $o$ be a copy of $v$ in which $p',x_d,q'$ are cuts at time $j$. If $p'=x_d$ or $x_d=q'$, we are in case (i). Otherwise Lemma 1 on $[p',q']$, for the child in $o$ and for $o'$, leaves three cases.

(i) $[p',x_d]$ or $[x_d,q']$ is uniform at time $s$. Then $p_s$ or $q_s$ is not a cut of $o'$ at time $s$. Otherwise $p'=p_s$, $q'=q_s$ and $d\in A$.

(ii) A cut of $o'$ that is linked to $x_d$ lies in $M_t$ for some step $t$ of the phase.

(iii) A cut of $o$ that is linked to $x_d$ lies in $M_t$ for some step $t$ of the phase.

In (i) and (ii) the uniform block is seen in $o'$. The $x_d$ in question are good at $v$. So some copy of $v$ has the two extreme ones as cuts at time $j$, and by replay the block is uniform there too. This is what Lemma 2 needs.

**Part B.** All $d\notin A$ for which some $o'$ has case (iii) with every copy $o$ of $v$ in which $p',x_d,q'$ are cuts at time $j$. These copies are at least half of the $N_v$ copies of $v$. By Lemma 2 a cut in a copy $o$ is linked to $x_d$ for at most $2L$ offsets $d$. Let $\mu_\rho$ be the number of triples of a copy of $v$, a step $t$ and a cut of $M_t$ strictly inside its child at $\rho$. Then $N_v|B|\le 4L\mu_\rho$.

**Part C.** All other $d$. Then every $o'$ that loses $x_d$ has case (i) or (ii) for some $o$. In a phase, the copies $o'$ with case (i) have lost $p_s$ or $q_s$. Since $T\ge s$ for both, there are at most $2\lambda_U/8$ of them, each for at most $2L$ offsets $d$. Let $\nu_U$ be the number of triples of a copy of $U$, a step $t$ and a cut of $M_t$ strictly inside it. Each triple serves at most $2L$ offsets. We count the pairs $(d,o')$ and get

$$\lambda_U|C|\le 4LP\lambda_U+16L\nu_U.$$

## 5. The main inequality

Let $c_\rho=\min(2f_j,N_v)$, the largest number of final cuts at one offset of $v$. Every copy of $U$ has one parent in the derivation tree. So $\sum N_v\le N_U$ over the references $\rho$ to $U$, and therefore $\sum c_\rho\le\lambda_U$. If $\lambda_U=0$, all these $c_\rho$ are zero and nothing is to be shown. With $c_\rho\le 2f_j$ for part A and for the first term of part C, and with $c_\rho\le N_v$ for part B, the sum over all references is

$$\sum_\rho c_\rho|D|\le 6gLP\cdot 2f_j+4L\sum_\rho\mu_\rho+16L\sum_U\nu_U.$$

A cut lies strictly inside at most $h$ nested copies of variables, so both sums are at most $hW$. We add the cuts of kind (a) and the cube cuts.

> **Proposition 3.** If step $j$ takes place, $u\le j$ and $M\ge2$, then the following holds.

$$E_j\le\bigl(2g+768gL+6gL(u+2ML+2)\bigr)\,2f_j+\frac{40\,L\,h}{M}\,E_u.$$

The corresponding inequality in [2] has a further term with $g^2$. It came from steps that act on pairs $XX$ inside runs. Each of them opened a phase for every reference. Here such steps need no care, because Lemma 1 holds for all steps and because cube cuts are paid once.

## 6. The bounds

Since $f$ never increases, $j f_j\le 2E_{\lfloor j/2\rfloor}$. With $L\ge6$ and $M\ge2$ Proposition 3 gives

$$jE_j\le gL(24u+312ML)\,E_{\lfloor j/2\rfloor}+\frac{40\,L\,h}{M}\,jE_u. \qquad (1)$$

> **Lemma 4.** If $j^kE_j\le X$ for all $j$, then $j^{k+1}E_j\le c_k\,g^{k+1}L^{k+3}h\,X$ for all $j$.

**Proof.** Let $Y$ be the right-hand side. If $j\le 7488\cdot3^k gL^2$ the claim follows from $j\cdot j^kE_j\le jX$. Otherwise let $M$ and $u$ be the whole parts of $j/(3744\cdot3^kgL^2)$ and $j/(288\cdot3^kgL)$. Both are at least two. Multiply (1) by $j^k$. The first term is at most $j^{k+1}E_{\lfloor j/2\rfloor}/(6\cdot3^k)$. By induction on $j$ and $j\le3\lfloor j/2\rfloor$ it is at most $Y/2$. In the second term use $u^kE_u\le X$. It is at most $Y/2$ if the constant $c_k$ is large enough. ∎

Start with $E_j\le n$ and apply Lemma 4 $k$ times. This gives

$$j^kE_j\le C\,n\,g^{k(k+1)/2}L^{k(k+5)/2}h^k.$$

Let the run go on after Re-Pair stops, now with single occurrences, until one token is left. Let $R$ be the total number of steps. If $R\le1$ the bounds are trivial, so let $R\ge2$. Each step after the stop removes one cut, so the output has at most $2R+1$ symbols. Each step removes at least one cut, so $R\le 2E_{\lfloor R/2\rfloor}$. With $j=\lfloor R/2\rfloor$ this gives Theorem 2. For $k=2$ the constants can be kept small enough for Theorem 1. ∎

## 7. Counting with overlaps

One can also count all occurrences of a pair, overlapping ones too, and still replace by one scan from the left. So $aaaa$ contains $aa$ three times. The run stops as before. A step may then make a single replacement, as for $aa$ in $aaa$. This does no harm, because the proof counts all steps.

> **Theorem 3.** With this count, for every $k\ge0$ there is a constant $C_k$ such that $S^{k+1}\le C_k\,n\,g^{k(k+1)/2}L^{k(k+3)}h^k$. For $n\ge2$ the output is at most $O(n^{1/3}\log^4 n)$ times as large as a smallest grammar.

Let $q_t$ be the largest count at time $t$. A scan removes at least half of the counted cuts, so $q_t\le2f_t$. The cuts with one pair at time $t+1$ have one pair at time $t$, so $q_t$ never increases. Replay, Lemma 2 and the bound on cube words use only the scan, so they stay true. In Section 3 write $q_j$ in place of $2f_j$. The phases are now defined by $q$. Let $s$ be the first step of the phase of $t$. The cuts with the pair of step $t$ all have one pair of tokens at time $s$. Now let $M_t$ be the set of the other cuts in $C_t$ with this pair at time $s$. Then $|M_t|\le q_s-q_t$. So again $M_t$ is empty for $t<u$ and $W\le2E_u/M$.

> **Lemma 5.** Let $o$ and $o'$ be two copies of a word that agree at time $s$, with cuts at both ends $0$ and $l$. Let $0<y<l$ be a cut of both at time $s$. Let $t$ be a step in the phase that begins at $s$. Suppose that step $t$ removes $y$ in $o'$, and that $0$ and $y$ are cuts of $o$ after step $t$. Then one of the following holds.

(i) Step $t$ replaces a pair $AA$, and the block $[0,y]$ of $o$ consists of an even number of tokens $A$ at time $t$.

(ii) There is a cut $0<c\le y$ with a copy in $M_t$, such that $[c,y]$ is uniform at time $t$ in both copies.

**Proof.** Both copies of $y$ have the same pair at time $s$. If the copy in $o$ does not have the pair of step $t$ at time $t$, it is in $M_t$. Otherwise that pair is $AA$, since the scan would remove $y$ in $o$ too. Go left from $y$ in steps of length $|A|$ while both copies have the pair $AA$. No token of $o$ contains $0$ strictly inside. So we reach $0$, or a cut $c>0$ that has the token $A$ on its right in both copies and on its left in at most one. If it is one, the other copy of $c$ is in $M_t$. If it is none, the runs of $A$ begin at $c$ in both copies, and the scan treats $y$ in the same way in both, a contradiction. If we reach $0$, then $0$ and $y$ are both kept in a run of $A$ of $o$. In a run the scan removes every second cut, so the number of tokens is even. ∎

In case (i) the token of $o$ at $0$ becomes $AA$ in step $t$, so its length doubles. Let $p$ be a good offset of $v$, and consider all $x_d$ such that $[p,x_d]$ is as in (i) for some step $t$. Three good offsets have a common copy, so any two of these $x_d$ are cuts together with $p$ in one copy of $v$. By replay the lengths double from each such step to the next. There are at most $\log_2n$ such steps. By Lemma 2 each serves at most $L$ of the $d$.

Now follow Section 4. Part $A$ consists of the $d$ for which, for some $s\le T(d)$, $x_d$ is $p_s$ or $q_s$, or $[p_s,x_d]$ is as in (i) for a step of the phase, in a copy of $v$ that keeps $p_s$ and $x_d$. So each phase gives at most $L\log_2n+6\le L^2$ of them, and $|A|\le PL^2$. Let $d\notin A$ and let $o'$ lose $x_d$ in a step of the phase of $s$. If $x_d$ is $p'$ or $q'$, or if (i) holds for $[p',x_d]$, then $o'$ has lost $p_s$ or $q_s$. There are at most $2\lambda_U/8$ such copies, each for at most $L^2$ of the $d$. Otherwise a cut in $M_t$ is linked to $x_d$ on its left, and each such cut serves at most $L$ of the $d$. This gives

$$N_v|B|\le2L\mu_\rho,\qquad \lambda_U|C|\le2PL^2\lambda_U+8L\nu_U,$$

$$E_j\le\bigl(2g+768gL+3gL^2(u+2ML+2)\bigr)\,q_j+\frac{20\,L\,h}{M}\,E_u.$$

Here $jq_j\le4E_{\lfloor j/2\rfloor}$. As in Lemma 4, with $u$ of order $j/(gL^2)$ and $M$ of order $j/(gL^3)$, the bound $j^kE_j\le X$ for all $j$ gives $j^{k+1}E_j\le c_k\,g^{k+1}L^{2k+4}hX$. The rest is as in Section 6. ∎

## 8. Replacing a most frequent substring

Charikar et al. [3] study a form of Re-Pair that replaces whole substrings. Take a word $P$ of at least two symbols with the largest number of disjoint occurrences among all such words. They take a longest such word; here any one may be taken. Replace it by a new symbol in one scan from the left, and record the rule for $P$. Stop when no such word has two disjoint occurrences. Pairs inside a finished rule have only one disjoint occurrence in the whole grammar [2], so it is enough to count in the word that is left. The size of the output is the total length of the rules and of the last word.

> **Theorem 4.** Theorems 1 and 2 and the corollary hold for this rule.

**Proof.** As in [2], Re-Pair can do the same in pair steps. Let the scan replace $f$ copies of $P$. A pair is also a word, so no pair has more than $f$ disjoint occurrences.

Suppose that $P$ contains two neighbours $u\ne v$. Occurrences of $uv$ never overlap, and every copy of $P$ has one at this place. So there are exactly $f$ of them, and $uv$ is a most frequent pair. Replace it by a new symbol $z$, which then occurs only in the copies. The pair of $z$ and a neighbour in $P$ has $f$ occurrences, one in each copy. By monotone counts it is again a most frequent pair. Go on until each copy is one symbol.

If all symbols of $P$ are equal to $a$, then $|P|\le3$, because $aaaa$ contains two disjoint pairs $aa$. For $|P|=2$ nothing is to be shown. For $P=aaa$ a run of $r$ letters $a$ contains $\lfloor r/3\rfloor$ copies and $\lfloor r/2\rfloor$ disjoint pairs. Both sums are $f$, so every run has one or three letters. Replace $aa$ by $z$ and then $za$ by one symbol.

Re-Pair uses $|P|-1$ steps where this rule records $|P|\le2(|P|-1)$ symbols. The last words agree up to names, and Re-Pair stops there too. So the output is not larger than that of a run of Re-Pair. ∎

## 9. Lists of words

Byte-pair encoding is used on a list of words with counts, for instance the words of a training text. Let $S_1,\dots,S_m$ be different nonempty words with positive whole numbers $a_i$. In each step every pair gets a score. This is the sum over $i$ of $a_i$ times the number of its disjoint occurrences in word $i$. A pair with the largest score is replaced by a new symbol in every word, in one scan from the left. No occurrence crosses the end of a word. Let $T_{j,i}$ be word $i$ after $j$ steps, and

$$E_j=\sum_i a_i(|T_{j,i}|-1).$$

Let $g$ be the size of one grammar that has a variable for each $S_i$. Its ranks are less than $h$. Let $N=\sum_i a_i|S_i|$ and $L=6+\lfloor\log_2N\rfloor$.

> **Theorem 5.** For every $k\ge0$ there is a constant $C_k$ such that for every step $j\ge1$ of the run
>
> $$E_j\le C_k\,E_0\,g^{k(k+1)/2}L^{k(k+5)/2}h^k\,j^{-k}.$$

Theorem 2 of [2] has $g^{5/2}j^{-3/2}$ up to logarithms. The case $k=2$ has $g^3j^{-2}$. This is smaller, up to logarithms, once $j>g$, and the bound of [2] says something only for $j>g^{5/3}$. A larger $k$ gives any fixed power of $j$. The logarithms are not the same. Here $N$ counts each word $a_i$ times, while the logarithm in [2] is that of the length of the different words. So the bound of [2] can be better when the counts are very large. For very small $g$ the second bound of [2], $E_j\le E_0\exp(-c\ln^2(j/(2g)^K)/\ln(2g))$ with constants $c$ and $K$, is still better too.

Section 10 removes the depth. For every grammar with a variable for each word, and with no cited theorem,

$$E_j\le C'_k\,E_0\,g^{k(k+1)/2}L^{k(k+9)/2}j^{-k}.$$

**Proof of Theorem 5.** Write $a_i$ copies of each $S_i$ in a row and put a separator after each copy. Each separator is a letter that occurs only once. A pair with a separator has count one, and the other counts are the scores. So the run on the list is a run of Re-Pair on this row $w$. The separators are never replaced, so the cuts next to them stay. Call them border cuts. The number of other inner cuts at time $j$ is $E_j$, and the row has length at most $2N$.

Take the grammar for the list, add a new variable for each word that refers to its old variable, and add a start rule that lists the copies and the separators. The rules without the start rule have total size at most $2g$, and the depth is at most $h+2$. The joins of the start rule are the border cuts.

Now go through Sections 2 to 6 with $2g$ for $g$ and with $E_j$ as above. They use the start rule at three places.

- **Drops.** Border cuts are never removed. So $E_s-E_t$ is still the sum of the drops, and $jf_j\le2E_{\lfloor j/2\rfloor}$.
- **Cubes.** Three equal neighbouring words $QQQ$ contain no separator. So they lie in one copy of a word, and the bound on cube words needs only joins of the other rules.
- **Descent.** In Section 3 one goes down from the start rule while the window is good. Here one can begin at the variable of a word. Its copies are the copies of this word. Their ends are cuts at all times. By replay a cut at one offset is present in all copies or in none. So all its cuts are good.

Hence a cut that is not a border cut is always charged to a rule other than the start rule. The recursion in $E$ then starts from $E_j\le E_0$ in place of $E_j\le n$, and the rest is as before. The recursion needs that step $j$ takes place. For the last $j$ of the run use $E_j\le E_{j-1}$. ∎

## 10. A smaller depth without a citation

The theorem of [1] is not in our Lean files. The following weaker form is.

> **Theorem 6.** Every grammar of size $m$ for a nonempty word of length $n$ has an equivalent grammar of size at most $12m$ and depth at most $(2\lfloor\log_2m\rfloor+6)(2\lfloor\log_2(n+1)\rfloor+1)$.

So the depth is $O(\log^2n)$ if $m\le n$. For $m>n$ take the grammar with a single rule. With Theorem 1 this gives a bound for every grammar of size $g$ for $w$.

> **Corollary.** The output of Re-Pair on $w$ has size at most $13\cdot10^6\,g\,n^{1/3}L^{11/3}$.

In the same way $h^k$ can be replaced by $L^{2k}$ in Theorems 2 to 5, with other constants and for any grammar. For lists of words, add a start rule that lists the variables of the words. The new grammar still has a variable for each of them. All these bounds are proved in Lean.

**Proof of Theorem 6.** The proof begins with the paths used in [1]. Leave out variables that are not used and variables with the empty word. Let $N_v$ be the number of copies of $v$. No word is empty and no variable contains itself, so two copies of one variable begin at different places and $N_v\le n+1$. Along a reference from $v$ to $u$ the length does not grow and the number of copies does not fall. Call the reference *flat* if $\lfloor\log_2|u|\rfloor=\lfloor\log_2|v|\rfloor$ and $\lfloor\log_2N_u\rfloor=\lfloor\log_2N_v\rfloor$. No rule has two flat references, since their lengths would add up to more than $|v|$. No variable $u$ gets flat references from two variables, since their copies would add up to more than $N_u$. So the flat references form disjoint paths.

Let $v_q\to\cdots\to v_1\to v_0$ be a maximal path. The rule of $v_i$ is $X_iv_{i-1}Y_i$. So $v_i$ produces $X_i\cdots X_1\,v_0\,Y_1\cdots Y_i$. Give each $X_i$ a variable. For $i=2^ab$ with $b$ odd, let $F_i$ stand for the block of the $2^a$ parts $X_i,X_{i-1},\dots$, and $P_i$ for $X_i\cdots X_1$. The empty $P_0$ is left out. The rules are

$$F_i\to X_i\,F_{i-1}F_{i-2}F_{i-4}\cdots F_{i-2^{a-1}},\qquad P_i\to F_i\,P_{i-2^a}.$$

The first rule lowers $a$. The second removes the last digit 1 of $i$ in binary. Do the same for the $Y_i$, with variables $Q_i$. The new rule of $v_i$ is $P_iv'_0Q_i$, where $v'_0$ has the old rule of $v_0$. All variables of a path fit into $2\lfloor\log_2m\rfloor+6$ ranks, because $q<m$. The references that are left are not flat. Each lowers $\lfloor\log_2|v|\rfloor-\lfloor\log_2N_v\rfloor$ by at least one. This number has at most $2\lfloor\log_2(n+1)\rfloor+1$ values. That gives the depth.

The rule of $F_i$ has $a+1$ symbols. The sum of the exponents $a$ over $1\le i\le q$ is less than $q$. The other new rules have at most three symbols each, and the parts of the old rules are used once. So the size is at most $12m$. ∎

## 11. Small grammars

For small $g$ a large $k$ is best in Theorem 2, so the constant $C_k$ matters. Let $A=599040$.

> **Theorem 7.** For every $k\ge0$ the size $S$ of the output satisfies $S^{k+1}\le 6n\,(A\,k\,g\,L)^{k(k+1)/2}\,(9L^2h)^k$. Hence $S\le 9L^2h\,\exp\sqrt{2\ln(6n)\,\ln(A\,g\,L^2)}$. For every grammar of size $g$, without a condition on its depth, $S\le 36L^4\exp\sqrt{2\ln(6n)\,\ln(12\,A\,g\,L^2)}$.

So $S=n^{o(1)}$ if $g=n^{o(1)}$. Paper [2] has $S\le\exp(O(\sqrt{\ln(2n)\ln(2g)}))$ without an explicit constant, also for the count with overlaps and for most frequent substrings. It uses the last steps in a similar way, but another inequality and no rounds over $k$. A grammar of size $g$ produces words of length at most $g2^g$ (see [2]), so $L=O(g)$ and the last bound has the same form. New here are only the constants and the Lean proof. The constants are large. For $g=\log_2n$ the last bound says more than $S\le n$ only from about $n=2^{150}$ on.

**Proof.** Let $K=k+1$. In the proof of Lemma 4 we used $jf_j\le2E_{\lfloor j/2\rfloor}$, which costs a factor $3^k$. Now use only the last $v=\lceil j/(4K)\rceil$ steps before step $j$. As $f$ never increases, $vf_j\le E_{j-v}$. Let $j\ge 9984\,K\,gL^2$. Then $v\le j/(2K)$, and Bernoulli's inequality gives $j^K\le2(j-v)^K$. Let $M$ and $u$ be the whole parts of $j/(4992\,K\,gL^2)$ and $j/(384\,K\,gL)$. The same induction as before gives Lemma 4 with $c_k=1040\,(576K)^K$. This is at most $(AK)^K$, so the product of $c_0,\dots,c_{k-1}$ is at most $(Ak)^{k(k+1)/2}$. The end of Section 6, with $S\le6E_{\lfloor R/2\rfloor}$ and $S\le9\lfloor R/2\rfloor$ for $R\ge2$, then gives the first bound.

For the second bound let $D=\ln(A\,g\,L^2)$ and $x=\sqrt{2\ln(6n)/D}$. As $D\ge2$ and $\ln(6n)\le L$, we have $x\le L$. Choose $k=\lceil x\rceil-1$. Then $k\le x\le k+1$ and $kL\le L^2$. Take logarithms in the first bound and divide by $k+1$. This gives

$$\ln S\le \frac{\ln(6n)}{k+1}+\frac{kD}{2}+\ln(9L^2h)\le \frac{\ln(6n)}{x}+\frac{xD}{2}+\ln(9L^2h).$$

The first two terms are equal, and their sum is $\sqrt{2\ln(6n)D}$. The third bound follows with Theorem 6 as in Section 10. ∎

## 12. What is checked and what is open

The Lean files prove Theorems 1 and 2 for the definitions in Section 1, the first bound of Theorem 3 for the count in Section 7, the bounds of Theorem 4, Theorems 5 to 7 and Section 10, with the axioms propext, Classical.choice and Quot.sound. They do not contain the theorem of [1], so the corollary in Section 1 (also for the rule of Section 8) and the ratio in Theorem 3 rest on that citation. Sections 2 to 6 were written after the Lean proof and follow it. Section 7 was written first and proved in Lean afterwards, with $2f_j$ in place of $q_j$ and other constants inside. Two programs, written by two sessions of the same AI model, tested Lemma 5 on 20,664 and 14,707 random words without a failure. The remark on finished rules in Section 8 is proved in [2] only. Sections 9 to 11 were written after their Lean proofs.

The bounds of Theorem 2 give nothing better than $n^{1/3}$ for $g$ between $n^{1/6}$ and $n^{1/3}$. The lower bound in this study is $2^{\Omega(\sqrt{\log n})}$, which is smaller than every power of $n$. Whether Re-Pair can lose a power of $n$ is open.

## References

[1] M. Ganardi, A. Jeż, M. Lohrey. Balancing straight-line programs. J. ACM 68(4), article 27, 2021.

[2] H. J. Yeo. Common cuts and the approximation ratio of Re-Pair. Paper 1 of this study, 2026.

[3] M. Charikar, E. Lehman, D. Liu, R. Panigrahy, M. Prabhakaran, A. Sahai, A. Shelat. The smallest grammar problem. IEEE Transactions on Information Theory 51(7), 2554–2576, 2005.

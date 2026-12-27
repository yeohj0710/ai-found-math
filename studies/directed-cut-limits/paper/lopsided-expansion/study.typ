#let study(ko) = {
  let t(en, kr) = if ko { kr } else { en }
  let title = t("Limits of lopsided expansion for directed low-diameter decomposition", "유향 그래프의 작은 지름 분해와 불균형 절단의 한계")
  let ink = rgb("#162a3e")
  let accent = rgb("#10685f")
  let muted = rgb("#4a6074")
  let roman = t(("Libertinus Serif", "New Computer Modern"), ("Pretendard", "Libertinus Serif"))
  let sans = t("DejaVu Sans", "Pretendard")
  let author = "HyeongJun Yeo"
  let institution = "College of Pharmacy, Yonsei University"
  set document(title: title, author: author, date: none)
  set page(paper: "a4", margin: (left: 25mm, right: 25mm, top: 24mm, bottom: 23mm),
    header-ascent: 45%, footer-descent: 40%,
    header: context if counter(page).get().first() > 1 {
      set text(font: sans, size: 8.2pt, fill: muted, weight: 500)
      [#t[Directed lopsided expanders][유향 그래프의 불균형 절단과 지름] #h(1fr) #author]
      v(5pt)
      line(length: 100%, stroke: .4pt + rgb("#bcc8d1"))
    },
    footer: context {
      set text(font: sans, size: 8.5pt, fill: muted)
      align(center, counter(page).display("1"))
    })
  set text(font: roman, lang: t("en", "ko"), size: t(12.05pt, 11.55pt), fill: rgb("#18222e"), hyphenate: not ko)
  set par(justify: true, leading: t(.75em,.91em), spacing: t(.94em,1.06em))
  show math.equation: set text(font: "New Computer Modern Math", size: t(11.9pt, 11.85pt))
  show math.equation.where(block: true): set block(above: .89em, below: .89em, breakable: false)
  show link: set text(fill: accent)
  show heading: set text(font: sans, fill: ink, weight: "bold")
  show heading.where(level: 1): it => block(above: 1.0em, below: .8em, sticky: true)[#text(size: t(15pt, 15.5pt), it.body)]
  show heading.where(level: 2): it => block(above: .95em, below: .52em, sticky: true)[#text(fill: accent, size: t(11.8pt,12.6pt), it.body)]
  let lead(en, kr) = text(weight: 700, fill: accent, t(en,kr)) + h(.25em)
  let sec(k,en,kr) = heading(level: 1)[#text(fill: accent, str(k))#h(.64em)#t(en,kr)]
  let sub(en,kr) = heading(level: 2)[#t(en,kr)]
  let thm(name,body) = block(inset:(left:10pt,top:3pt,bottom:3pt),above:.95em,below:.95em,stroke:(left:1.5pt+accent),breakable:false)[#text(weight:700,fill:accent,name) #body]
  let Ent = math.op("Ent")
  let Pois = math.op("Pois")
  let EE = $bb(E)$
  let PP = $bb(P)$
  let domain = $cal(X)$
  let Vol = math.op("vol")
  let one = $bold(1)$
  let dist = math.op("dist")
  let logtwo = $log_2$
  let ref = (dest,body) => link(dest,body)
  [
#block(above:0pt, below:12pt)[
  #set par(justify:false,leading:.51em)
  #set text(font:sans,fill:ink,weight:t(700,800),size:t(20pt,22pt))
  #if ko [유향 그래프의 작은 지름 분해와\ 불균형 절단의 한계] else [Limits of lopsided expansion for\ directed low-diameter decomposition]
]
#block(above:0pt,below:14pt)[
  #text(font:sans,weight:t(700,600),size:10.6pt,fill:ink,author)\
  #text(font:sans,weight:400,size:9.2pt,fill:muted,institution)
]
#t[
How far apart can two typical vertices be if every small set has a large outgoing cut? In a directed graph, the double logarithm in the diameter bound for lopsided expanders is necessary even for almost every ordered pair. We prove this for unit costs and bounded degrees. We then give examples on which two rules for finding low-diameter decompositions incur the full $log n log log n$ loss. The optimal loss for unrestricted directed decompositions remains open.
][
작은 정점 집합일수록 더 높은 비율로 간선이 밖으로 나간다면 두 정점은 보통 얼마나 가까울까? 유향 그래프에서는 지름 상한에 붙는 $log log n$ 인수가 거의 모든 순서쌍에 필요하다. 간선 비용이 모두 1이고 차수가 상수로 제한된 경우에도 그렇다. 이 조건으로 지름을 줄이는 두 규칙이 각각 $log n log log n$ 차수의 손실을 내는 예도 제시한다. 일반적인 유향 그래프 분해의 최적 손실은 여전히 열린 문제다.
]

#sec(1,[Distance from cut bounds],[절단 조건과 거리])
#t[
Let $G$ be a digraph on $n$ vertices. Each arc has unit length and positive cost $c_e$. Opposite arcs are allowed. Write $v(x)$ for the sum of the costs of arcs leaving vertex $x$, $V=sum_x v(x)$, $pi(x)=v(x)/V$ and $C(S)$ for the total cost of arcs from $S$ to its complement. Use natural logarithms unless indicated otherwise. For $0<=p<=1$ set
][
정점이 $n$개인 유향 그래프 $G$에서 각 간선의 길이는 1이고 비용 $c_e$는 양수다. 서로 반대 방향인 두 간선도 허용한다. 정점 $x$에서 출발하는 간선의 비용 합을 $v(x)$로 쓰고 $V=sum_x v(x)$, $pi(x)=v(x)/V$로 둔다. $C(S)$는 $S$에서 그 여집합으로 나가는 간선의 비용 합이다. 따로 표시하지 않으면 자연로그를 쓴다. $0<=p<=1$에 대해 다음 함수를 정의한다.
]
$ q=min(p,1-p), quad phi(p)=q log(1/q), quad H(p)=-p log p-(1-p)log(1-p), $
#t[
where $0 log 0=0$ and $phi(0)=phi(1)=0$. Bringmann, Fischer, Haeupler and Latypov #link(<bfhl>)[[1]] use the lopsided expansion condition $C(S) >= psi V phi(pi(S))$ for all $S$, up to a constant adjustment of $psi$. For instance, a side of mass $1/n$ contributes a factor $log n$ beyond its mass. For integral costs they bound the diameter by $O(psi^(-1) log log V + log V)$ (Lemma 2.6 in the arXiv version). We use the slightly stronger right side with $H$ in place of $phi$.
][
여기서 $0 log 0=0$, $phi(0)=phi(1)=0$으로 둔다. Bringmann, Fischer, Haeupler, Latypov #link(<bfhl>)[[1]]는 불균형 절단에 대한 확장 조건을 도입했다. $psi$를 상수배 조정해 모든 $S$에 대해 $C(S) >= psi V phi(pi(S))$로 쓴다. 작은 쪽의 부피 비율이 $1/n$이라면 그쪽 부피에 $psi log n$을 곱한 값 이상을 요구한다. 이들은 비용이 정수이면 지름이 $O(psi^(-1) log log V + log V)$임을 보였다(arXiv판 보조정리 2.6). 여기서는 $phi$ 대신 $H$를 넣은 조금 더 강한 조건을 쓴다.
]
#thm(t[Theorem 1.][정리 1.],t[
For every sufficiently large integer $k$, put $W=2^(2^(50k))$. There is a strongly connected simple digraph with $log log n=Theta(k)$, all costs one, outdegree 17 and indegree at most 34. For some absolute $a>0$ and independent uniform vertices $X,Y$,
][
충분히 큰 정수 $k$에 대해 $W=2^(2^(50k))$로 둔다. $log log n=Theta(k)$인 강연결 단순 유향 그래프 중 모든 간선 비용이 1이고 진출 차수가 17, 진입 차수가 34 이하인 그래프가 있다. 어떤 절대상수 $a>0$에 대해 이 그래프는 다음 두 조건을 만족한다. $X,Y$는 독립이고 균등하게 고른 정점이다.
] + [
$ C(S) >= a V/W H(pi(S)) quad (forall S), quad PP[d(X,Y)>=(k-1)W]=1-o(1). $
])
#t[
Here $d$ is directed distance. We have $V=17n$ and the construction gives $n=(1+o(1))W^3$, so $log V=o(W)$. Substituting $psi=a/W$ in the upper bound gives order $W log log n$, as does the lower bound. Even replacing diameter by a fixed positive quantile of the distance distribution cannot eliminate the double logarithm.
][
$d$는 방향을 따라 잰 거리다. 총비용은 $V=17n$이고 아래 구성에서 $n=(1+o(1))W^3$이므로 $log V=o(W)$이다. 위 상한에 $psi=a/W$를 넣으면 $W log log n$ 차수가 되어 하한과 일치한다. 지름 대신 고정된 양의 분위수에서 거리를 재도 이중로그 인수가 남는다.
]

#pagebreak()
#sec(2,[Two rules for decomposition],[지름을 줄이는 두 규칙])
#t[
A deletion set $F$ is valid at scale $D>0$ when each surviving strongly connected component has weak diameter at most $D$. Distances between its vertices are measured in the original graph, in both directions. The normalized cost of a deletion is
][
간선 집합 $F$를 지운 뒤 각 강연결요소의 약지름이 $D>0$ 이하이면 이 삭제를 허용한다. 약지름은 같은 요소의 정점 사이 거리를 원래 그래프에서 양방향으로 재서 얻은 최댓값이다. 삭제 비용을 다음과 같이 정규화한다.
]
$ L_c (F)=D c(F)/V. $
#t[
If a distribution on valid deletions cuts each arc with probability at most $L/D$, then $EE L_c (F)<=L$ for every cost vector. The known general bound is $O(log n log log n)$ #link(<bfhl>)[[1]], #link(<li>)[[2]], #link(<lmr>)[[3]]. Whether $O(log n)$ suffices is asked in #link(<filtser>)[[4, §8, problem 5]]. The two rules below recompute volumes from the arcs still internal to each component.
][
각 간선을 지울 확률이 $L/D$ 이하인 분해가 있으면 어떤 비용을 쓰더라도 $EE L_c (F)<=L$이다. 일반적으로 알려진 상한은 $O(log n log log n)$이다 #link(<bfhl>)[[1]], #link(<li>)[[2]], #link(<lmr>)[[3]]. Filtser는 $O(log n)$이면 충분한지를 공개 문제로 제시했다 #link(<filtser>)[[4, 8절 5번]]. 다음 두 규칙은 현재 강연결요소 안에 남은 간선만으로 부피를 다시 계산한다.
]
#sub([A uniform threshold],[공통 기준값])
#t[
A threshold function $psi(n,D)$ is sufficient if, for every integer $n>=2$ and $D>0$, every strongly connected graph on two to $n$ vertices with positive integer costs and $C(S)>=psi(n,D) V phi(pi(S))$ for all $S$ has diameter at most $D$. The first rule requires every output component to meet this cut condition, even if its diameter is already small. The input size $n$ stays fixed throughout. Singletons count as certified.
][
임의의 정수 $n>=2$와 $D>0$을 고정하고 정점이 2개 이상 $n$개 이하이며 비용이 양의 정수인 강연결 그래프를 생각하자. 모든 $S$에서 $C(S)>=psi(n,D) V phi(pi(S))$이면 지름이 $D$ 이하임을 보장하는 수를 $psi(n,D)$로 택한다. 첫 규칙은 지름이 이미 작아도 모든 결과 요소에 같은 절단 조건을 요구한다. 처음 정한 $n$은 바꾸지 않는다. 정점 하나인 요소는 조건을 만족한다고 본다.
]
#thm(t[Theorem 2.][정리 2.],t[
For any such threshold there are arbitrarily large graphs and scales $D$ such that the diameter is at most $D$ and every output meeting this requirement has $L_c (F)=Omega(log n log log n)$.
][
이 기준값을 어떻게 정해도 지름이 이미 $D$ 이하인데 조건을 만족하려면 $L_c (F)=Omega(log n log log n)$이 드는 예가 있다. 이런 예의 정점 수는 얼마든지 키울 수 있다.
])
#sub([Exact minimization with a diameter test],[지름 검사와 최솟값 선택])
#t[
The second rule stops as soon as the actual weak diameter meets the target. In every other component it chooses any nonempty proper $S$ minimizing $C(S) slash (V phi(pi(S)))$, deletes its outgoing arcs and recurses on the surviving components.
][
둘째 규칙은 실제 약지름이 목표에 도달하면 멈춘다. 나머지 요소에서는 공집합과 전체를 제외하고 $C(S) slash (V phi(pi(S)))$가 가장 작은 $S$를 고른다. $S$에서 밖으로 나가는 간선을 지우고 남은 요소마다 반복한다.
]
#thm(t[Theorem 3.][정리 3.],t[
There are instances on which every run incurs $L_c (F)=Omega(log n log log n)$, while a valid deletion has $L_c (F)=o(log n)$. This also holds with $H$ in place of $phi$.
][
어떻게 동률을 처리해도 $L_c (F)=Omega(log n log log n)$이 되는 입력이 있다. 같은 입력에서 $L_c (F)=o(log n)$인 삭제로도 목표를 달성할 수 있다. $phi$를 $H$로 바꿔도 성립한다.
])
#t[
Both examples are strongly connected, with polynomial total integer cost. Neither restriction is required of a general decomposition. Theorem 3 concerns exact greedy minimization. Other algorithms in #link(<bfhl>)[[1]] can choose their cuts differently.
][
두 예는 모두 강연결 그래프이고 정수 비용의 합은 정점 수의 다항식 이하다. 일반적인 분해 방법은 두 규칙을 따를 필요가 없다. 정리 3의 하한은 매번 최솟값을 고르는 규칙에 적용된다. #link(<bfhl>)[[1]]의 모든 알고리즘으로 확대할 수 없다.
]
#sub([Proof outline],[증명의 흐름])
#t[
A vertex will record sets of symbols at successive times. One type of step preserves a containment relation. A shift moves a constraint forward by one index. Independent records almost never share a symbol, so most pairs need many shifts. A change of probability measure gives the cut bound. We transfer it to bounded degrees and use two different cubes to prove Theorems 2 and 3.
][
정점마다 시간 순서대로 기호 집합을 기록한다. 한 종류의 이동은 포함 관계를 보존하고 다른 종류는 기록을 한 칸씩 미룬다. 독립인 두 기록은 기호가 거의 겹치지 않으므로 멀리 떨어져 있다. 확률분포를 바꾸어 절단 하한을 얻고 차수를 제한한다. 마지막에는 두 가지 초입방체를 써서 정리 2와 정리 3을 보인다.
]

#pagebreak()
#sec(3,[Rows and profiles],[행과 시간별 기록])
#t[
A row is a subset of $[M]={1,...,M}$. For two families of rows write $F prec.eq G$ if each row of $F$ contains some row of $G$. For example,
][
$[M]={1,...,M}$의 부분집합 하나를 행이라고 부른다. 행들의 모임 $F$에서 어떤 행을 골라도 그 안에 $G$의 행이 하나 이상 들어 있으면 $F prec.eq G$로 쓴다. 다음은 이 관계가 성립하는 예다.
]
$ {{1,2,3},{3,4}} prec.eq {{2},{4},{5}}. $
#t[
The relation is reflexive and transitive. The empty family is a least element. A family containing an empty row is a greatest element. In a profile $x$, each index $j=0,...,T$ carries a family $x(j)$. Write $x prec.eq y$ for comparison at all indices. Two profiles can dominate each other without being identical.
][
왼쪽의 첫 행은 $lr({2})$를, 둘째 행은 $lr({4})$를 포함한다. 이 관계는 반사성과 추이성을 갖는다. 빈 모임은 가장 작고 빈 행이 있는 모임은 가장 크다. 각 기록 $x$는 시점 $j=0,...,T$마다 행의 모임 $x(j)$를 담는다. 모든 시점에서 관계가 성립하면 $x prec.eq y$로 쓴다. 서로 다르더라도 양방향으로 이 관계를 만족할 수 있다.
]
#sub([The parameters],[매개변수])
#t[
Fix a sufficiently large integer $k$. We leave wide margins between scales to make all size estimates elementary.
][
충분히 큰 정수 $k$를 택한다. 크기를 계산하기 쉽도록 매개변수들의 크기를 서로 충분히 다르게 잡는다.
]
$ A=2^(6k), quad B=2^(2k), quad M=2^(30k), quad L=2^(9k), $
$ delta=2^(-60k), quad T=k/delta, quad W=2^(2^(50k)), quad R=delta W. $
#t[
The time step is $delta$, and $R$ is the number of unit arcs for one shift. In particular $T R=k W$ and $delta log W=o(1)$.
][
시점 사이의 간격은 $delta$이고 한 칸 미루는 데 길이 1인 간선 $R$개가 필요하다. 따라서 $T R=k W$이고 $delta log W=o(1)$이다.
]
#sub([A family of laws],[기록의 확률분포])
#t[
For $-delta log 2<=s<=0$ generate a profile of law $mu_s$ as follows.
][
$-delta log 2<=s<=0$에서 다음 방법으로 기록을 뽑고 그 분포를 $mu_s$로 쓴다.
]

#lead([Births.],[행의 생성.])#t[
Draw a Poisson process of intensity $e^s$ on $[0,A 2^k]$. Equivalently, draw a Poisson count of mean $e^s A 2^k$ and put its points independently and uniformly in the interval. Each point $u$ creates a row visible at every index $j$ with $u<= A 2^(j delta)$.
][
$[0,A 2^k]$에 세기 $e^s$인 푸아송 점과정을 둔다. 즉 평균이 $e^s A 2^k$인 푸아송분포에서 점의 수를 뽑고 각 점을 구간에 독립으로 균등하게 놓는다. 점 $u$가 만든 행은 $u<=A 2^(j delta)$인 모든 시점 $j$에 나타난다.
]

#lead([Symbols.],[기호의 수명.])#t[
Independently in each row take a Poisson number of copies of symbols, with mean $B e^(-s)$. Each copy has an independent uniform label in $[M]$ and an independent last index $J$ with $PP[J>=j]=2^(-j delta)$ for $0<=j<=T$. Keep at $j$ only labels with a surviving copy. Ignore repetitions. The survival clock starts at index zero even for a row born later.
][
행마다 평균이 $B e^(-s)$인 푸아송분포에서 기호 수를 독립으로 뽑는다. 기호마다 $[M]$에서 균등하게 번호를 고르고 마지막 시점 $J$를 정한다. $0<=j<=T$에서 $PP[J>=j]=2^(-j delta)$이고 모든 선택은 독립이다. 시점 $j$까지 살아 있는 기호의 번호만 중복 없이 남긴다. 늦게 나타난 행도 수명은 시점 0부터 센다.
]

#lead([Overflow.],[행 수의 제한.])#t[
At any index with more than $L$ cumulative births, use just the family $lr({emptyset})$ there and thereafter. Thus each profile is nondecreasing under $prec.eq$. The support $domain$ is finite and independent of $s$.
][
지금까지 생긴 행이 $L$개를 넘으면 그때부터 모든 시점에 빈 행 하나만 있는 모임 $lr({emptyset})$을 쓴다. 따라서 기록은 $prec.eq$에 대해 감소하지 않는다. 가능한 기록의 집합 $domain$은 유한하고 $s$에 무관하다.
]

#t[
Write $mu=mu_0$ and $nu=mu_(-delta log 2)$. A set $S subset.eq domain$ is closed if $x in S$ and $x prec.eq y$ imply $y in S$. Membership in a closed set is preserved on adding rows, moving births earlier without changing their symbols, or removing symbol copies.
][
$mu=mu_0$, $nu=mu_(-delta log 2)$로 쓴다. $x in S$와 $x prec.eq y$에서 항상 $y in S$가 따르면 $S subset.eq domain$을 닫힌 집합이라고 한다. 행을 더하거나, 기호를 그대로 두고 행이 나타나는 시점을 앞당기거나, 기호를 지워도 닫힌 집합에 속한 기록은 그 안에 남는다.
]

#pagebreak()
#sec(4,[One-sided entropy estimates],[지시함수의 엔트로피 추정])
#t[
For a bounded nonnegative function $f$ of random inputs put
][
확률변수들에 의존하는 유계 함수 $f>=0$에 대해 다음 양을 쓴다.
]
$ Ent(f) = EE[f log f] - (EE f) log(EE f). $
#t[
For a bit of mean $p$ this gives $p log(1/p)$, just one term of $H(p)$. We will bound the two terms separately. Conditioning on $Z$ gives the identity
][
평균이 $p$인 지시함수에서는 $H(p)$의 한 항인 $p log(1/p)$만 남는다. 두 항을 나눠서 추정할 것이다. $Z$에 대해 조건을 걸면 다음 등식이 성립한다.
]
$ Ent(f)=EE[Ent(f divides Z)]+Ent(EE[f divides Z]). $
#t[
The log-sum inequality gives convexity, and the functional is positively homogeneous. On independent inputs, entropy is therefore at most the sum of the expected entropies obtained by varying just one input at a time. To see this, condition on all but one input, apply induction to the conditional mean, and move the averaging outside each remaining entropy by convexity. For $0<=f<=1$ the same convexity gives
][
로그합 부등식으로 $Ent$가 볼록함을 알 수 있다. 양의 상수를 곱하면 값도 그만큼 커진다. 입력들이 독립이면 한 입력만 바꿔 얻은 엔트로피의 기댓값을 모두 더한 값이 전체 엔트로피의 상한이다. 한 입력을 제외하고 나머지를 고정한 뒤 위 등식을 적용한다. 조건부 평균에 귀납 가정을 쓰고 볼록성을 이용해 평균을 각 엔트로피 밖으로 옮기면 된다. $0<=f<=1$이면 같은 볼록성으로 다음 부등식을 얻는다.
]
$ Ent(f)<=integral_0^1 Ent(one_(f>t)) dif t. $
#t[These arguments apply to bounded functions by approximation with simple functions.][유계 함수는 단순함수로 근사해 같은 결론을 얻는다.]

#sub([Poisson counts],[푸아송분포의 두 꼬리])
#t[
Let $N$ have Poisson law with mean $lambda$. Differentiating the series for bounded $g$ gives
][
$N$은 평균이 $lambda$인 푸아송분포를 따른다. 유계 함수 $g$의 기댓값을 급수로 써서 미분하면 다음 등식이 성립한다.
]
$ lambda dif/(dif lambda) EE[g(N)]=lambda EE[g(N+1)-g(N)]. quad (1) $
#t[
A nonincreasing indicator satisfies
][
$g$가 증가하지 않는 지시함수라면 다음과 같이 추정할 수 있다.
]
$ Ent(g(N))<=lambda EE[g(N)-g(N+1)]. quad (2) $
#t[
Approximate $N$ by the sum of $m$ independent Bernoulli variables of parameter $lambda/m$. When changing one trial can change the indicator, its one-input entropy is $-(1-lambda/m)log(1-lambda/m)<=lambda/m$. Sum over trials and pass to the Poisson limit in the other $m-1$ trials.
][
성공 확률이 $lambda/m$인 독립 베르누이 시행 $m$개의 합으로 $N$을 근사한다. 한 시행을 바꿔 지시함수가 달라지는 경우 그 시행의 엔트로피는 $-(1-lambda/m)log(1-lambda/m)<=lambda/m$이다. 모든 시행에 대해 더한 뒤 나머지 $m-1$개 시행의 합에 푸아송 극한을 취한다.
]

#t[
For nondecreasing $g$ in $[0,1]$ and sufficiently large $lambda$, there are absolute constants $C,c>0$ such that
][
$g$가 $[0,1]$에 값을 갖고 감소하지 않는다고 하자. $lambda$가 충분히 크면 어떤 절대상수 $C,c>0$에 대해 다음이 성립한다.
]
$ Ent(g(N))<=C lambda EE[g(N+1)-g(N)]+C e^(-c lambda) EE[1-g(N)]. quad (3) $
#t[
It suffices to check $g=one_(N>=r)$, $r>=1$, and integrate thresholds. Set $p=PP[N>=r]$. The main term without $C$ is $lambda PP[N=r-1]=EE[(N-lambda)one_(N>=r)]$. If $r<=lambda$, the masses through $r-1$ are nondecreasing and $p log(1/p)<=1-p<=r PP[N=r-1]$. For $lambda<r<=lambda+sqrt(lambda)+1$, Stirling's bounds give $PP[N=r-1]>=c/sqrt(lambda)$. For $lambda+sqrt(lambda)+1<r<=2lambda$ they give
][
$g=one_(N>=r)$, $r>=1$만 확인하고 문턱값에 대해 적분하면 충분하다. $p=PP[N>=r]$로 두자. 첫 항에서 $C$를 뺀 값은 $lambda PP[N=r-1]=EE[(N-lambda)one_(N>=r)]$이다. $r<=lambda$이면 $r-1$까지 확률질량이 증가하므로 $p log(1/p)<=1-p<=r PP[N=r-1]$이다. $lambda<r<=lambda+sqrt(lambda)+1$이면 스털링 부등식에서 $PP[N=r-1]>=c/sqrt(lambda)$를 얻는다. $lambda+sqrt(lambda)+1<r<=2lambda$이면 같은 부등식을 다시 쓴다.
]
$ log(1/p) <= log(1/(PP[N=r])) <= r log(r/lambda)-r+lambda+O(log lambda) <= C(r-lambda). $
#t[
Use $EE[(N-lambda)one_(N>=r)]>=(r-lambda)p$. Finally, for $r>2lambda$, $EE[2^N]=e^lambda$ gives $p<=(e/4)^lambda$, so the error term suffices. Absolute constants may change below.
][
여기에 $EE[(N-lambda)one_(N>=r)]>=(r-lambda)p$를 적용한다. 끝으로 $r>2lambda$에서는 $EE[2^N]=e^lambda$이므로 $p<=(e/4)^lambda$이다. 이때는 오차항만으로 충분하다. 이후에도 절대상수는 식마다 달라질 수 있다.
]

#pagebreak()
#sec(5,[Change of measure on closed sets],[분포에 따른 닫힌 집합의 확률])
#thm(t[Lemma 4.][보조정리 4.],t[
For any closed set $S$, put $p(s)=mu_s (S)$. Uniformly for $-delta log 2<=s<=0$,
][
닫힌 집합 $S$에 대해 $p(s)=mu_s (S)$로 두자. $-delta log 2<=s<=0$에서 다음 부등식이 같은 절대상수 $c>0$에 대해 성립한다.
] + [
$ p'(s)>= c H(p(s)), quad mu(S)-nu(S)>=c delta H(mu(S)). quad (4) $
])
#t[
Assume $S$ is nonempty and proper. A row born by index zero with no symbol copies gives a greatest profile, hence forces membership. Poisson thinning gives
][
$S$가 공집합도 전체도 아니라고 하자. 시점 0까지 생긴 행 중 처음부터 기호가 하나도 없는 행이 있으면 그 기록은 가장 큰 원소이므로 $S$에 속한다. 독립적으로 푸아송 점을 골라내면 충분히 큰 $k$에서 다음을 얻는다.
]
$ p(s)>=1-exp(-A e^s exp(-B e^(-s))) >= exp(-2B) quad (5) $
#t[
for large $k$. We use throughout that assigning each of a Poisson number of objects independently to one of finitely many categories gives independent Poisson counts. This follows by factoring the joint generating function.
][
여기서는 푸아송분포의 다음 성질을 썼다. 물체 수가 푸아송분포를 따를 때 각 물체를 유한 개 범주에 독립으로 배정하면 범주별 개수가 서로 독립인 푸아송분포를 따른다. 결합생성함수를 곱으로 분해하면 확인할 수 있다.
]
#sub([The two contributions],[미분값을 이루는 두 항])
#t[
Write $f=one_S$, $p=p(s)$ and $p'=D_1+D_2$. The first term comes from increasing log birth intensity while fixing the mark law. The second comes from decreasing the log mean of symbol counts while fixing the birth law. Both are nonnegative. Here a mark records a row's entire sequence of symbol sets. Formula (1) applies after conditioning. Indeed the total absolute derivative bound for the marks is at most the number of births times $B e^(-s)$, with locally bounded mean. The Poisson series and their differentiated series converge locally uniformly.
][
$f=one_S$, $p=p(s)$로 놓고 $p'=D_1+D_2$로 쓴다. 행마다 기호 집합이 변하는 과정을 그 행의 표지라고 하자. 표지의 분포를 고정하고 행 생성 세기의 로그를 높이는 효과가 $D_1$이다. 행 생성 과정을 고정하고 기호 수 평균의 로그를 낮추는 효과가 $D_2$다. 둘 다 음이 아니다. 조건을 고정한 뒤 식 (1)을 적용할 수 있다. 표지에 따른 미분항의 절댓값 합은 생성된 행 수에 $B e^(-s)$를 곱한 값 이하이고 그 기댓값은 국소적으로 유계다. 푸아송 급수와 미분한 급수는 국소적으로 균등수렴한다.
]

#t[
Classify births by their first index and their mark. The bit $1-f$ is nonincreasing in each of the resulting independent Poisson counts. Summing (2) and using (1) yields
][
행이 처음 나타난 시점과 표지에 따라 범주를 나눈다. 각 범주의 독립인 푸아송 개수가 늘어날 때 $1-f$는 증가하지 않는다. 식 (2)를 더하고 식 (1)을 쓰면 다음이 성립한다.
]
$ (1-p) log(1/(1-p)) <= D_1. quad (6) $
#t[
Conversely, given the unmarked point process $cal(P)$, the bit $f$ is nonincreasing in the independent counts of symbol copies of each label and last index in each row. The same argument now gives
][
반대로 표지를 제외한 점과정 $cal(P)$를 고정하자. 각 행에서 기호의 번호와 마지막 시점별로 개수를 세면 서로 독립이다. 이 수가 늘어날 때 $f$는 증가하지 않는다. 같은 논리를 적용한다.
]
$ EE[Ent(f divides cal(P))] <= D_2. quad (7) $
#t[
The only entropy left to estimate is that of $g(cal(P))=EE[f divides cal(P)]$. Adding a new point with its mark averaged out has mean effect
][
이제 $g(cal(P))=EE[f divides cal(P)]$의 엔트로피만 추정하면 된다. 새 점의 표지에 대해 평균을 취한 뒤 점을 하나 추가한 효과를 $I(u)$로 쓴다.
]
$ I(u)=EE[g(cal(P) union.plus {u})-g(cal(P))], quad D_1=e^s integral_0^(A 2^k) I(u) dif u. quad (8) $
#t[
The second identity follows from (1), conditioning on the number of points. The function $I$ is nonnegative and nonincreasing in $u$ because an earlier birth can only help the event. This monotonicity will pay for the uncertainty in birth positions.
][
둘째 등식은 점의 수에 조건을 걸고 식 (1)을 쓴 결과다. 행이 일찍 생길수록 닫힌 집합에 들어가기 쉬워지므로 $I$는 음이 아니고 $u$에 대해 증가하지 않는다. 이 성질로 점의 위치에서 생기는 엔트로피를 제어한다.
]

#pagebreak()
#sub([The number of points in each interval],[구간별 점의 수])
#t[
Partition the birth interval into $J_0=[0,A]$ and $J_i=(A 2^(i-1),A 2^i]$ for $1<=i<=k$. Record the counts in a vector $Z$. They are independent Poisson variables with means $lambda_i=e^s |J_i|>=A/2$. The function $EE[g divides Z]$ is nondecreasing in each count. An extra point in $J_i$ is uniform there, so summing the main terms of (3) gives $C D_1$ by (8). Hence
][
행이 생기는 구간을 $J_0=[0,A]$와 $J_i=(A 2^(i-1),A 2^i]$ ($1<=i<=k$)로 나눈다. 구간별 점의 수를 벡터 $Z$에 기록한다. 각 성분은 서로 독립이고 평균이 $lambda_i=e^s |J_i|>=A/2$인 푸아송분포를 따른다. 각 성분이 늘어날 때 $EE[g divides Z]$는 감소하지 않는다. $J_i$에 점을 하나 더 넣으면 그 위치는 구간 안에서 균등하다. 식 (8)에 의해 식 (3)의 주항을 합하면 $C D_1$이다. 나머지 항까지 합한 상한은 다음과 같다.
]
$ Ent(EE[g divides Z])<=C D_1 + C(k+1)e^(-(c A)/2)(1-p). quad (9) $
#sub([Locations within an interval],[구간 안에서 점의 위치])
#t[
Given $Z$, the positions are independent and uniform within their intervals. In $J_0$ their exact locations have no effect. Fix all positions $cal(P)'$ other than one point in $J_i=(l,r]$, $i>0$, of length $b$. Write $h(u)=g(cal(P)' union.plus {u})$. This function is nonincreasing and bounded below by $g(cal(P)')$. For $U$ uniform in this interval,
][
$Z$가 주어지면 각 점의 위치는 해당 구간 안에서 독립이고 균등하다. $J_0$ 안에서는 위치가 결과에 영향을 주지 않는다. 길이가 $b$인 $J_i=(l,r]$ ($i>0$)에서 점 하나를 빼고 나머지 점 $cal(P)'$를 모두 고정하자. $h(u)=g(cal(P)' union.plus {u})$는 증가하지 않고 $g(cal(P)')$ 이상이다. 이 구간에서 $U$를 균등하게 뽑으면 다음 부등식이 성립한다.
]
$ Ent(h(U))<= 1/b integral_l^r log((e b)/(u-l)) [ h(u)-g(cal(P)') ] dif u. $
#t[
Indeed each nonconstant threshold is one on an initial segment of length $a$. Its entropy $(a/b)log(b/a)$ is bounded by the integral of the displayed weight over that segment divided by $b$. Thresholds below $g(cal(P)')$ are constant. Integrate over thresholds.
][
상수가 아닌 문턱값 지시함수는 왼쪽 끝에서 길이 $a$인 구간에서만 1이다. 엔트로피 $(a/b)log(b/a)$는 이 구간에서 위 식의 로그를 적분해 $b$로 나눈 값 이하다. 문턱값이 $g(cal(P)')$보다 작으면 지시함수는 상수다. 문턱값에 대해 적분하면 된다.
]

#t[
Sum over positions conditionally and then average over counts. The identity $m PP[Z_i=m]=lambda_i PP[Z_i=m-1]$ restores the unconditioned law of the other points. The entire contribution from this interval is at most
][
위치를 하나씩 바꾸어 얻은 상한을 더한 뒤 점의 수에 대해 평균을 취한다. $m PP[Z_i=m]=lambda_i PP[Z_i=m-1]$이므로 나머지 점들은 조건을 걸기 전의 분포를 따른다. 이 구간에서 나오는 항의 합은 다음 값 이하다.
]
$ e^s integral_l^r log((e b)/(u-l)) I(u) dif u <= 4e^s integral_(J_(i-1)) I(u) dif u. $
#t[
The weight integrates to $2b$. The preceding interval has length at least $b/2$, and $I$ is nonincreasing. Thus $EE[Ent(g divides Z)]<=4D_1$.
][
로그를 구간 전체에서 적분하면 $2b$다. 바로 앞 구간의 길이는 $b/2$ 이상이고 $I$는 증가하지 않는다. 따라서 $EE[Ent(g divides Z)]<=4D_1$이다.
]
#sub([Completion of Lemma 4],[보조정리 4의 결론])
#t[
Decompose entropy twice. By (7), (9) and the last bound,
][
엔트로피를 두 번 나누고 식 (7), (9)와 방금 얻은 상한을 적용한다.
]
$ p log(1/p)<= D_2 + C D_1+C(k+1)e^(-(c A)/2)(1-p). $
#t[
Since $p log(1/p)>=p(1-p)$ and $p>=e^(-2B)$ by (5), the error is at most half the left side for large $k$. Combining with (6) proves the derivative bound. If $nu(S)>=mu(S)/2$, concavity gives $H(p(s))>=H(mu(S))/2$ throughout the interval, so integrate. Otherwise $mu(S)-nu(S)>mu(S)/2$ suffices since $H(p)<=p log(e/p)$ and $delta(1+2B)=o(1)$. The two constant events give equality.
][
$p log(1/p)>=p(1-p)$이고 식 (5)에 의해 $p>=e^(-2B)$이다. 따라서 $k$가 크면 오차항은 좌변의 절반 이하다. 식 (6)과 합하면 미분 부등식이 성립한다. $nu(S)>=mu(S)/2$이면 오목성에 의해 구간 전체에서 $H(p(s))>=H(mu(S))/2$이므로 적분하면 된다. 그 밖의 경우에는 $H(p)<=p log(e/p)$이고 $delta(1+2B)=o(1)$이므로 $mu(S)-nu(S)>mu(S)/2$로 충분하다. 공집합과 전체에서는 등호가 성립한다.
]

#pagebreak()
#sec(6,[A joint distribution and a graph],[결합분포와 그래프])
#t[
We couple $x tilde mu$ and $y tilde nu$ by using two overlapping windows on a common sequence. Start at index zero of $y$ and continue to index $T$ of $x$. Use independent Poisson increments for births so that the cumulative means are
][
한 과정에서 서로 겹치는 두 구간을 읽어 $x tilde mu$와 $y tilde nu$를 함께 뽑는다. $y$의 시점 0부터 $x$의 시점 $T$까지 진행한다. 행이 생기는 수는 시점마다 독립인 푸아송분포를 따른다. 누적 평균은 차례로 다음과 같다.
]
$ A 2^(-delta), quad A, quad A 2^delta, quad dots.h, quad A 2^k. $
#t[
In each row start with a Poisson count of mean $B 2^delta$, use independent uniform labels and retain each copy independently at each step with probability $2^(-delta)$. Use the common starting time even for later births. At the second index the mean is $B$. Restrict to the last $T+1$ indices for $x$ and the first $T+1$ for $y$, with the same overflow rule. The resulting joint law $P$ has the required marginals and satisfies $y(j+1)=x(j)$ for $0<=j<T$.
][
행마다 평균이 $B 2^delta$인 푸아송분포에서 기호 수를 뽑고 번호를 독립으로 균등하게 고른다. 매 단계에서 각 기호가 독립으로 살아남을 확률은 $2^(-delta)$이다. 나중에 생기는 행도 같은 시계로 수명을 센다. 두 번째 시점의 기호 수 평균은 $B$다. 마지막 $T+1$개 시점에서 $x$를, 처음 $T+1$개 시점에서 $y$를 읽고 행 수의 제한을 똑같이 적용한다. 이 결합분포 $P$는 원하는 주변분포를 가지며 $0<=j<T$에서 $y(j+1)=x(j)$이다.
]
#block(above: .85em, below: .75em)[
  #import "diagram.typ": shift-diagram
  #shift-diagram()
]
#t[
Each shared column displays identical families. The path below them realizes a single shift in $R$ steps.
][
같은 열의 두 칸에는 같은 행의 모임이 들어 있다. 아래 경로에서는 간선 $R$개를 따라가면 기록이 한 칸 밀린다.
]
#sub([Size and probability of individual outcomes],[기록의 수와 각 결과의 확률])
$ |domain|<=W^(1/10), quad min_(P(x,y)>0) P(x,y)>=W^(-1/10). quad (10) $
#t[
To see this, distribute a Poisson number of births of mean $A 2^k$ among the extended indices. Each category probability is at least $2^(-C k)$ since $1-2^(-delta)>=c delta$. The same bound holds for every possible pair of label and last index for one copy. For any feasible outcome prescribe the first $L+1$ births, or all births if fewer, in order of appearance. Later births cannot change either window after overflow. For each label in a row keep just a copy with latest last index. Prescribe exactly the resulting numbers and categories in one specified order. By $log(m!)<=m log(m+1)$, the negative log probability of these Poisson counts and independent choices is at most
][
평균 $A 2^k$인 푸아송분포에서 행의 수를 뽑아 위 시점들에 배분하자. $1-2^(-delta)>=c delta$이므로 각 시점에 배정될 확률은 $2^(-C k)$ 이상이다. 기호 하나의 번호와 마지막 시점의 가능한 각 조합도 마찬가지다. 가능한 결과 하나를 정하고 처음 생긴 행을 $L+1$개까지 순서대로 지정한다. 행 수가 상한을 넘은 뒤에는 나중에 생긴 행이 어느 기록에도 영향을 주지 않는다. 각 행에서 같은 번호의 기호는 가장 오래 살아남은 것 하나만 남긴다. 이렇게 정한 개수와 순서대로 뽑힐 확률에 음의 로그를 취한다. $log(m!)<=m log(m+1)$을 쓰면 다음 상한을 얻는다.
]
$ C(A 2^k + (L+1)(B 2^delta + (M+1) k)) < (log W)/10. $
#t[This proves the probability bound, which implies the support bound.][따라서 각 결과의 확률 하한이 성립하고 가능한 기록의 수도 제한된다.]
#sub([Unit-length arcs with provisional costs],[길이가 1인 간선과 임시 비용])
#t[
Make vertices $(x,i)$ for $x in domain$, $0<=i<R$. Call $(x,0)$ an original. Use exactly the arcs in the following table. Call the last two types shift arcs. Their total cost is $W=R/delta$. The first type has total cost $m<=|domain|^2$.
][
$x in domain$, $0<=i<R$마다 정점 $(x,i)$를 만들고 $(x,0)$을 기준 정점이라 부른다. 표에 있는 간선만 쓴다. 아래 두 종류를 이동 간선이라 부른다. 두 종류의 비용 합은 $W=R/delta$이고 첫째 종류의 비용 합은 $m<=|domain|^2$이다.
]
#align(center,table(
  columns:(auto,auto,auto),stroke:none,inset:(x:11pt,y:3.3pt),align:(left,left,right),
  fill:(x,y)=> if y==0 {rgb("#e3f1ef")} else if y==2 {rgb("#f2f5f8")},
  table.header(t[Arc][간선],t[Condition][조건],t[Cost][비용]),
  $(x,0) arrow.r (y,0)$,$x!=y, x prec.eq y$,$1$,
  $(x,i) arrow.r (x,i+1)$,$0<=i<R-1$,$mu(x)/delta$,
  $(x,R-1) arrow.r (y,0)$,$P(x,y)>0$,$P(x,y)/delta$,
))

#pagebreak()
#sec(7,[Expansion and long distances],[확장률과 정점 사이의 거리])
#t[
Let $pi_*$ denote normalized outgoing volume before rounding. For a vertex set $U$ write $C_U$ for its outgoing cost and put
][
비용을 정수로 바꾸기 전 진출 부피를 전체 부피로 나눈 분포를 $pi_*$로 쓴다. 정점 집합 $U$에서 나가는 비용을 $C_U$로 쓰고 다음과 같이 놓자.
]
$ S={x : (x,0) in U}, quad p=mu(S), quad s=pi_* (U), quad q=min(p,1-p), quad r=min(s,1-s). $
#t[
We need $C_U>=c H(s)$. If $S$ is not closed, $C_U>=1$ suffices. Otherwise draw $(x,y)$ from $P$ and follow the $R$ arcs of a shift. The expected number of exits from $U$ is at most $delta C_U$, and at least the expected drop in membership. By (4),
][
목표는 $C_U>=c H(s)$이다. $S$가 닫혀 있지 않으면 $C_U>=1$이므로 충분하다. 닫혀 있으면 $P$에서 $(x,y)$를 뽑고 한 칸 미루는 경로의 간선 $R$개를 따라가자. $U$를 나가는 횟수의 기댓값은 $delta C_U$ 이하이고, 출발점과 도착점이 $U$에 속할 확률의 차 이상이다. 식 (4)를 적용한다.
]
$ delta C_U >= p - nu(S) >= c delta H(p). $
#t[
Choose a uniform one of the first $R$ vertices along the path. This samples the outgoing volume of the shift arcs. Its probability of lying in $U$ is at most $nu(S)+delta C_U<=p+delta C_U$, since going from inside to an endpoint outside requires an exit. Its probability of lying outside is at most $1-p+delta C_U$, by looking from the start.
][
경로에서 도착점을 제외한 $R$개 정점 중 하나를 균등하게 고르면 이동 경로의 진출 부피에 비례해 뽑는 셈이다. 그 정점이 안에 있고 도착점이 밖에 있으면 반드시 한 번은 나간다. 따라서 정점이 $U$에 속할 확률은 $nu(S)+delta C_U<=p+delta C_U$ 이하다. 출발점부터 같은 논리를 쓰면 밖에 있을 확률은 $1-p+delta C_U$ 이하다.
]

#t[
The other arcs add at most $m/W$ to either fraction. For nontrivial $S$, this is at most $q$ by (10). For empty or full $S$ the corresponding smaller side of originals gets none of this cost. Thus $r<=2q+delta C_U$. If $r<=4q$, concavity and monotonicity up to $1/2$ give $H(s)<=4 H(p)$. Otherwise $0<r<2delta C_U$. Each vertex has $pi_*$-mass at least $W^(-2)$ by (10), so
][
나머지 간선이 두 비율에 더하는 양은 각각 $m/W$ 이하다. $S$가 공집합이나 전체가 아니면 식 (10)에 의해 $m/W<=q$다. 공집합이나 전체라면 기준 정점이 없는 쪽에는 비용이 더해지지 않는다. 따라서 $r<=2q+delta C_U$이다. $r<=4q$이면 오목성과 $1/2$까지의 단조성으로 $H(s)<=4 H(p)$를 얻는다. 아니면 $0<r<2delta C_U$이다. 식 (10)에 의해 각 정점의 $pi_*$ 확률이 $W^(-2)$ 이상이므로 다음과 같이 추정한다.
]
$ H(s)<=r log(e/r)<=2delta C_U (1+2log W)<=C C_U. $
#t[This proves expansion and strong connectivity.][이로써 절단 하한과 강연결성을 얻는다.]
#sub([Tracking a row along a walk],[경로를 따라 행을 추적하는 방법])
#t[
Sample two independent vertices by outgoing shift cost. Their labels $x,z$ are independent with law $mu$ and path positions are uniform. Per label the probability of overflow, no birth by index zero, or any empty row at the last index is at most
][
이동 경로의 진출 비용에 비례해 정점 두 개를 독립으로 뽑자. 두 기록 $x,z$는 분포가 $mu$이고 서로 독립이다. 경로 안의 위치는 균등하다. 기록 하나에서 행 수가 상한을 넘거나, 시점 0에 행이 없거나, 마지막에 빈 행이 있을 확률은 다음 값 이하다.
]
$ (A 2^k)/L+exp(-A)+A 2^k exp(-B 2^(-k))=o(1). $
#t[
Across both records the expected number of pairs of copies with the same label is $((A 2^k B)^2)/M=o(1)$. Thus with probability $1-o(1)$ the rows are nonempty and use disjoint labels across records, $x!=z$, and the start is internal to its shift path.
][
두 기록에서 같은 기호가 짝을 이루는 횟수의 기댓값은 $((A 2^k B)^2)/M=o(1)$이다. 따라서 확률 $1-o(1)$로 모든 행은 비어 있지 않고 두 기록 사이에 공통 기호가 없다. 이때 $x!=z$이고 출발점도 확률 $1-1/R$로 경로 내부에 있다.
]

#t[
The first original reached has label $y$ with $y(1)=x(0)$. A later shift advances the tracked index by one. Direct arcs preserve $prec.eq$ at that index. Hence upon reaching the necessary original $(z,0)$ after $h<T$ shifts including the first partial one, $x(0) prec.eq z(h)$ by transitivity. This contradicts disjointness. A walk of length less than $(k-1)W$ would have $h<=1+(k-1)W/R<T$. The other arcs have total cost $o(W)$, so the distance bound holds for $pi_*$ as well.
][
처음 도달하는 기준 정점의 기록 $y$는 $y(1)=x(0)$을 만족한다. 이후 기록을 미룰 때마다 추적하는 시점이 1씩 늘고 기준 정점 사이의 직행 간선은 해당 시점에서 $prec.eq$를 보존한다. 반드시 거치는 $(z,0)$까지 첫 부분 이동도 포함해 $h<T$번 미뤘다면 추이성으로 $x(0) prec.eq z(h)$이다. 이는 공통 기호가 없다는 사실과 모순이다. 길이가 $(k-1)W$ 미만이면 $h<=1+(k-1)W/R<T$이다. 직행 간선의 총비용은 $o(W)$이므로 $pi_*$에서도 같은 거리 하한이 성립한다.
]

#pagebreak()
#sec(8,[Integral costs and bounded degrees],[정수 비용과 차수 제한])
#sub([The graph with integer costs],[비용이 정수인 그래프])
#t[
Replace each provisional cost $c$ by $ceil(W^2 c)$. By (10) the multiplicative factor is uniformly $W^2(1+o(1))$. Hence $V=(1+o(1))W^3$. Each normalized side volume changes by a factor $1+o(1)$, so concavity of $H$ preserves expansion up to constants. The new distribution $pi$ differs from $pi_*$ in total variation by $o(1)$. Call this graph $G$ and its order $n_0$. It has no loops or repeated arcs. For independent samples of law $pi$ we have proved
][
각 임시 비용 $c$를 $ceil(W^2 c)$로 바꾼다. 식 (10)에 의해 모든 비용이 $W^2(1+o(1))$배가 된다. 따라서 $V=(1+o(1))W^3$이다. 각 쪽의 정규화한 부피는 $1+o(1)$배가 되므로 $H$의 오목성에 의해 절단 하한은 상수배 범위에서 유지된다. 새 분포 $pi$와 $pi_*$의 전변동거리는 $o(1)$이다. 이 그래프를 $G$로, 정점 수를 $n_0$으로 쓴다. 고리와 중복 간선은 없다. 분포 $pi$에서 두 정점을 독립으로 뽑을 때 지금까지 보인 결과는 다음과 같다.
]
$ delta W<= n_0=R |domain|<=W^(11/10), quad C(S)>=a V/W H(pi(S)), $
$ PP[d_G (X,Y)>=(k-1)W]=1-o(1). quad (11) $
#t[
Let $u_x,v_x$ be the incoming and outgoing costs at each vertex $x$ of $G$. Write $E=sum_x max(0,u_x-v_x)$. Every arc costs at least $W^(19/10)$. At each internal vertex the outgoing total is at least the incoming total, even at the last one because rounding up separately can only increase the sum. So $E$ is at most the incoming cost at all originals,
][
$G$의 각 정점 $x$에 들어오고 나가는 비용을 각각 $u_x,v_x$로 쓰고 $E=sum_x max(0,u_x-v_x)$로 둔다. 각 간선의 비용은 $W^(19/10)$ 이상이다. 경로 내부 정점에서 나가는 비용은 들어오는 비용 이상이다. 마지막 내부 정점에서도 항마다 올림하면 합이 줄지 않기 때문이다. 따라서 $E$는 기준 정점에 들어오는 비용의 합 이하다.
]
$ E<=|domain|^2 W^2+ W^2/delta+|domain|^2<=W^(23/10). $
#t[
Set $h_x=max(u_x,v_x)$, $N=sum_x h_x=V+E$ and $rho(x)=h_x/N$. The total variation distance from $pi$ to $rho$ is at most $E/N$. We claim
][
$h_x=max(u_x,v_x)$, $N=sum_x h_x=V+E$, $rho(x)=h_x/N$으로 둔다. $pi$와 $rho$의 전변동거리는 $E/N$ 이하다. 다음 부등식을 보이자.
]
$ C(S)>=c N/W H(rho(S)). quad (12) $
#t[
Let $p,q$ be the smaller side masses under $pi,rho$, respectively. When $q<=2p$, $H(q)<=2H(p)$ suffices. Otherwise $1/N<=q<(2E)/N$, so $(N/W)H(q)<=((2E)/W)log(e N)=o(W^(19/10))$. Any nontrivial cut has at least one exit, proving (12).
][
$pi,rho$에서 작은 쪽의 질량을 각각 $p,q$로 두자. $q<=2p$이면 $H(q)<=2H(p)$로 충분하다. 아니면 $1/N<=q<(2E)/N$이므로 $(N/W)H(q)<=((2E)/W)log(e N)=o(W^(19/10))$이다. 두 쪽 모두 정점이 있으면 나가는 간선이 적어도 하나 있으므로 식 (12)가 성립한다.
]
#sub([An internal graph on any $h>=18$ vertices],[정점이 $h>=18$개인 내부 그래프])
#t[
Take the arcs of 16 independent uniform permutations, discarding loops and repetitions. For a fixed set of size $1<=s<=h/2$, fewer than $s/16$ exits in a permutation require at least $ceil((15s)/16)$ members to map inside. Choosing such members and sampling without replacement bounds the probability by $exp(s H(1/16))(s/h)^((15s)/16)$. The probability that any such set fails in all 16 permutations is bounded by
][
독립인 균등 무작위 순열 16개가 만드는 간선에서 고리와 중복을 없앤다. 크기가 $1<=s<=h/2$인 집합을 고정한다. 한 순열에서 밖으로 나가는 수가 $s/16$ 미만이면 적어도 $ceil((15s)/16)$개가 집합 안으로 간다. 이 원소들을 고르고 비복원추출 확률을 쓰면 확률 상한은 $exp(s H(1/16))(s/h)^((15s)/16)$이다. 16개 순열이 모두 실패하는 집합이 존재할 확률은 다음 값 이하다.
]
$ sum_(s=1)^floor(h/2) [ e^(1+16H(1/16)) (s/h)^14 ]^s <1. $
#t[
The bracket is less than $1/10$. Here we used $binom(h,s)<=(e h/s)^s$. Each permutation has equally many exits and entrances, so the successful one for the smaller side gives at least $min(s,h-s)/16$ exits from either side even after deduplication. Both degrees are at most 16.
][
$binom(h,s)<=(e h/s)^s$를 썼고 대괄호 안은 $1/10$ 미만이다. 각 순열에서 들어오고 나가는 수가 같으므로 작은 쪽에서 성공한 순열 하나가 양쪽에서 나가는 간선을 각각 $min(s,h-s)/16$개 이상 보장한다. 중복을 없애도 이 간선들은 남는다. 진입 차수와 진출 차수는 모두 16 이하다.
]

#pagebreak()
#sub([Proof of Theorem 1],[정리 1의 증명])
#t[
Replace each $x$ by a block of $h_x$ vertices with the internal graph just constructed. For each unit of cost on $x y$, add one arc from the block of $x$ to that of $y$. Choose distinct tails for all outgoing units of each block, and distinct heads for all its incoming units. This is possible by the definition of $h_x$. Fill each outdegree to 17 using missing arcs to the next 17 cyclic successors within the block. Each vertex receives at most 17 extra arcs, giving indegree at most $16+1+17=34$. We have a simple digraph with all costs one.
][
각 $x$를 정점 $h_x$개로 이뤄진 묶음으로 바꾸고 방금 만든 그래프를 안에 둔다. 간선 $x y$의 비용만큼 $x$의 묶음에서 $y$의 묶음으로 가는 간선을 만든다. 한 묶음에서 나가는 간선마다 출발점을 다르게 고르고 들어오는 간선마다 도착점을 다르게 고른다. $h_x$의 정의로 가능하다. 각 묶음을 원형으로 배열하고 다음 17개 정점으로 가는 간선 중 없는 것을 더해 진출 차수를 17로 맞춘다. 한 정점에 추가로 들어오는 간선이 17개 이하이므로 진입 차수는 $16+1+17=34$ 이하다. 이렇게 얻은 단순 유향 그래프의 모든 간선 비용은 1이다.
]

#t[
For a cut $U$, let $S$ contain those $x$ with at least half the block in $U$. Let $b$ be the number of vertices where membership differs from this block majority. There are at least $b/16$ internal exits and $C(S)-b$ external exits. Indeed, a lost projected exit needs a minority tail inside a selected block or a minority head outside, each used at most once.
][
집합 $U$가 각 묶음의 절반 이상을 포함하면 해당 $x$를 $S$에 넣는다. 이 판정과 실제 소속이 다른 정점 수를 $b$로 두자. $U$에서 나가는 간선 중 묶음 내부 간선은 $b/16$개 이상이고 묶음 사이 간선은 $C(S)-b$개 이상이다. $S$의 절단에서 세었던 간선이 빠지려면 잘못 분류한 출발점이나 도착점이 필요하다. 각 정점은 이런 손실을 한 번만 일으킬 수 있다.
]

#t[
Thus the exit count controls both $b$ and $C(S)$ up to constants. Put $r=min(abs(U)/N,1-abs(U)/N)$ and $q=min(rho(S),1-rho(S))$. We have $r<=q+b/N$. If $r<=2q$, apply (12). Otherwise $(N/W) H(r)<=((2b)/W) log(e N)=O(b)$. This proves the desired cut inequality since total cost is $17N$. It also gives strong connectivity. Every walk projects to a walk of no greater length. Independent uniform vertices project to independent samples of law $rho$, so (11) and total variation give the distance claim. Finally $N=(1+o(1))W^3$.
][
따라서 나가는 간선 수는 $b$와 $C(S)$에 각각 절대상수를 곱한 값 이상이다. $r=min(abs(U)/N,1-abs(U)/N)$, $q=min(rho(S),1-rho(S))$로 두면 $r<=q+b/N$이다. $r<=2q$이면 식 (12)를 적용한다. 아니면 $(N/W)H(r)<=((2b)/W) log(e N)=O(b)$이다. 총비용이 $17N$이므로 절단 하한을 얻고 강연결성도 따른다. 묶음을 정점으로 되돌리면 경로 길이가 늘지 않는다. 균등하게 독립으로 뽑은 두 정점은 분포 $rho$의 독립 표본으로 돌아간다. 식 (11)과 전변동거리로 거리 하한을 얻는다. 끝으로 $N=(1+o(1))W^3$이다.
]

#sec(9,[Cost of a common threshold],[공통 기준값에 따른 삭제 비용])
#t[
For Theorem 2 take $D=(k W)/2$, $m=ceil(4 log_2 W)$ and $n=2^(m+1)$. Theorem 1 forces $psi(n,D)>a/W$, since its graph has at most $n$ vertices and diameter greater than $D$. Use a bidirected cube on $m+1$ bits. Each arc costs 1 in the last coordinate and $epsilon=1/(J W)$ elsewhere, for a fixed integer $J$ with $1/(J a log 2)<1/16$. Suppress the common factor $J W$ making costs integral. The diameter is $m+1<=D$ and $V=n(1+m epsilon)$.
][
정리 2에서 $D=(k W)/2$, $m=ceil(4 log_2 W)$, $n=2^(m+1)$로 둔다. 정리 1의 그래프는 정점이 $n$개 이하이고 지름이 $D$보다 크므로 $psi(n,D)>a/W$여야 한다. 비트 $m+1$개로 양방향 초입방체를 만든다. 마지막 좌표의 간선 비용은 1이고 나머지는 $epsilon=1/(J W)$이다. 정수 $J$는 $1/(J a log 2)<1/16$이 되도록 고정한다. 정수 비용을 만드는 공통 배수 $J W$는 생략한다. 지름은 $m+1<=D$이고 $V=n(1+m epsilon)$이다.
]

#t[
Let $L$ count all original cost absent from surviving internal arcs. By symmetry $L<=2c(F)$, since across components at least one direction is deleted. If $L>=n/16$ we are done. Otherwise, for each light coordinate choose in each component the side of smaller surviving internal volume. Their volumes sum to at most
][
삭제 후 남은 강연결요소의 내부 간선에서 빠진 원래 비용의 합을 $L$로 두자. 서로 다른 요소 사이에서는 적어도 한 방향이 사라지므로 대칭성에 의해 $L<=2c(F)$이다. $L>=n/16$이면 결론이 따른다. 아니면 비용이 낮은 좌표 하나를 고정하고 각 요소를 그 좌표로 나눴을 때 남은 내부 부피가 작은 쪽을 고른다. 각 요소에서 고른 쪽의 부피를 더하면 다음 상한을 얻는다.
]
$ (n epsilon)/(psi(n,D) log 2)<n/16 $
#t[
by the cut condition, since only arcs of this coordinate cross. Fewer than $n/16+ n/16=n/8$ vertices are selected, as each originally had volume at least one. The coordinate edges form a matching, and each within a component has a selected endpoint. At least $(3n)/8$ go between components. Summing gives $c(F)>=(3m n epsilon)/8$ and hence $D c(F)/V=Omega(k m)$, as claimed.
][
두 쪽을 잇는 간선은 이 좌표의 간선뿐이므로 해당 절단에 기준값을 적용했다. 원래 정점당 부피가 1 이상이어서 선택된 정점은 $n/16+n/16=n/8$개 미만이다. 이 좌표로 짝지은 정점쌍 중 한 요소 안에 있는 쌍은 한쪽 끝이 선택됐다. 따라서 $(3n)/8$쌍 이상이 서로 다른 요소에 걸친다. 좌표마다 더하면 $c(F)>=(3m n epsilon)/8$이고 $D c(F)/V=Omega(k m)$이다.
]

#pagebreak()
#sec(10,[Five tests suffice on the graph $G$],[기록 다섯 곳을 비교하는 분해])
#t[
Return to the graph $G$ with integer costs in (11), before the bounded-degree construction. We will use the following fact in the proof of Theorem 3.
][
차수를 제한하기 전 식 (11)의 정수 비용 그래프 $G$로 돌아가자. 정리 3을 증명할 때 다음 사실을 쓴다.
]
#thm(t[Lemma 5.][보조정리 5.],t[
There is a deletion in $G$ of cost $o((V log W)/(k W))$ leaving all strongly connected components of weak diameter at most $(k W)/3$.
][
$G$에서 비용 $o((V log W)/(k W))$만큼 간선을 지워 모든 강연결요소의 약지름을 $(k W)/3$ 이하로 만들 수 있다.
])
#sub([Which arcs to delete],[삭제할 간선])
#t[
Test the five indices $0,T/4,T/2,(3T)/4,T$. On the last step of a shift from $x$ to $y$, delete the arc $(x,R-1) arrow.r (y,0)$ if $x(j)!=y(j)$ at any test index $j$. For $j>0$, a difference requires a birth or a symbol expiry from index $j-1$ to index $j$ of $x$, since $y(j)=x(j-1)$. For $j=0$ this is true on the first step of the extended process in Section 6.
][
시점 $0,T/4,T/2,(3T)/4,T$를 검사한다. $x$에서 $y$로 한 칸 미룰 때 이 중 한 시점 $j$에서라도 $x(j)!=y(j)$이면 마지막 간선 $(x,R-1) arrow.r (y,0)$을 지운다. $j>0$일 때 $y(j)=x(j-1)$이므로 차이가 생기려면 $x$의 시점 $j-1$과 $j$ 사이에 행이 새로 생기거나 기호가 사라져야 한다. $j=0$이면 6절에서 연장한 과정의 첫 단계에서 같은 일이 생겨야 한다.
]

#t[
In a single step, the expected number of births is at most $C A 2^k delta$. The expected number of expiries, even over all rows, is at most $C A 2^k B delta$, since each copy expires with conditional probability $1-2^(-delta)$ if still alive. Overflow only begins with a birth. Summing the five bounds gives a probability under $P$ of at most $C A 2^k B delta$ of deleting the last arc. Its cost was proportional to $P(x,y)/delta$ before rounding. Hence the deletion costs at most
][
한 단계에서 생기는 행 수의 기댓값은 $C A 2^k delta$ 이하다. 살아 있는 기호가 다음 단계에서 사라질 확률은 $1-2^(-delta)$이므로 모든 행에서 사라지는 기호 수의 기댓값은 $C A 2^k B delta$ 이하다. 행 수가 상한을 넘는 일도 새 행이 생겨야 일어난다. 다섯 시점의 상한을 더하면 $P$에서 마지막 간선을 지울 확률은 $C A 2^k B delta$ 이하다. 정수로 바꾸기 전 비용은 $P(x,y)/delta$였다. 따라서 삭제 비용은 다음 값 이하다.
]
$ C W^2 A 2^k B+|domain|^2 = o((V log W)/(k W)). quad (13) $
#sub([Why the remaining components have small weak diameter],[남은 요소의 약지름])
#t[
On every remaining walk between originals, the first profile precedes the last at every test index. This holds for each direct arc and each complete shift, hence by transitivity. For originals with profiles $x,y$ in the same component put $d_0=T/4$. Whenever $0<=i<=T-d_0$, choose a test index $j in [i,i+d_0]$. By monotonicity in time,
][
남은 간선을 따라 한 기준 정점에서 다른 기준 정점으로 가면 모든 검사 시점에서 처음 기록과 마지막 기록이 $prec.eq$를 만족한다. 직행 간선과 한 칸 이동마다 성립하므로 추이성을 쓰면 된다. 같은 요소에 속한 두 기준 정점의 기록을 $x,y$라 하고 $d_0=T/4$로 두자. $0<=i<=T-d_0$일 때 $[i,i+d_0]$ 안에 검사 시점 $j$가 있다. 시간에 대한 단조성으로 다음 관계가 성립한다.
]
$ x(i) prec.eq x(j) prec.eq y(j) prec.eq y(i+d_0). $
#t[
In the original graph one can shift from any $x$ to a profile $z$ with $z(0)$ the empty family and $z(j+1)=x(j)$ for $j<T$. Indeed the extended process has positive probability of no births at its first index and any specified feasible subsequent data for $x$. Place the entire first batch of $x$ at the second index and let the prescribed copies survive the first step.
][
원래 그래프에서는 어떤 $x$에서든 한 칸 미뤄 $z(0)$이 빈 모임이고 $j<T$에서 $z(j+1)=x(j)$인 기록 $z$로 갈 수 있다. 연장한 과정의 첫 시점에 행이 생기지 않고 이후 $x$의 가능한 데이터가 그대로 나올 확률이 양수이기 때문이다. $x$의 첫 행들을 모두 두 번째 시점에 놓고 지정한 기호들이 첫 단계에 살아남게 하면 된다.
]

#t[
Repeat this $d_0$ times. The empty family is least, so the resulting profile precedes $y$ at every index. At most one direct arc now suffices. The distance between the two originals is at most $d_0 R+1$. Every nonsingleton surviving component contains an original because no cycle uses only internal vertices. From an internal starting vertex one can reach an original within $R$ arcs in the component. Likewise an internal target is reachable from an original within $R$ arcs. Thus weak diameter is at most $d_0 R+1+2R<=(k W)/3$ for large $k$.
][
이를 $d_0$번 반복한다. 빈 모임이 가장 작으므로 얻은 기록은 모든 시점에서 $y$와 $prec.eq$를 만족한다. 이제 직행 간선을 많아야 하나 쓰면 된다. 따라서 두 기준 정점의 거리는 $d_0 R+1$ 이하다. 내부 정점만으로는 순환이 없으므로 정점이 둘 이상인 강연결요소에는 기준 정점이 있다. 출발점이 내부 정점이면 같은 요소의 기준 정점까지 $R$걸음 안에 갈 수 있다. 도착점이 내부 정점일 때도 어떤 기준 정점에서 $R$걸음 안에 갈 수 있다. 따라서 $k$가 크면 약지름은 $d_0 R+1+2R<=(k W)/3$이다.
]

#pagebreak()
#sec(11,[Why every minimizer splits the cube],[비용 비율이 최소인 절단의 형태])
#t[
For Theorem 3 take the Cartesian product of $G$ with the cube on $m=floor(log_2 W)$ bits and put $D=(k W)/2$. Retain the arc costs in each copy of $G$. At each vertex $x$ of $G$ use both directions of every cube edge with cost $epsilon v(x)$ per direction. Put $epsilon=1/(J W)$ for a fixed integer $J$ with $3/(J log 2)<a$, where $a$ is from (11). Suppress the factor $J W$ used to make costs integral. We have $n=n_0 2^m$, so $log n=Theta(log W)$, $log log n=Theta(k)$ and total cost is polynomial in $n$.
][
정리 3에서는 $G$와 $m=floor(log_2 W)$비트 초입방체의 데카르트 곱을 쓰고 $D=(k W)/2$로 둔다. $G$의 각 복사본 안에서는 기존 간선 비용을 유지한다. $G$의 각 정점 $x$에서 초입방체 간선을 양방향으로 두고 방향마다 비용을 $epsilon v(x)$로 정한다. $epsilon=1/(J W)$이며 정수 $J$는 식 (11)의 $a$에 대해 $3/(J log 2)<a$가 되도록 고정한다. 정수 비용을 만드는 공통 배수 $J W$는 생략한다. $n=n_0 2^m$이므로 $log n=Theta(log W)$, $log log n=Theta(k)$이고 총비용은 $n$의 다항식 이하다.
]
#sub([A candidate attaining the cube minimum],[초입방체에서 고른 후보])
#t[
Consider any component $G times B$ with $B$ a connected induced subgraph of the cube on at least two vertices. Projecting a walk to $G$ never increases its length, so this component fails the weak diameter test by (11). Its internal volume is $V Z$ and its normalized volume law is the product of $pi$ and $sigma$, where
][
초입방체의 연결 유도 부분그래프 $B$에 정점이 둘 이상 있다고 하고 강연결요소 $G times B$를 생각하자. 경로를 $G$에 사영하면 길이가 늘지 않으므로 식 (11)에 의해 이 요소의 약지름은 $D$보다 크다. 내부 부피는 $V Z$이고 정규화한 부피의 분포는 $pi$와 $sigma$의 곱이다. 각 항은 다음과 같다.
]
$ w_b=1+epsilon deg_B (b), quad Z=sum_(b in B)w_b, quad sigma(b)=w_b/Z. $
#t[
For nonempty proper $Q subset B$ let $partial_B Q$ denote its undirected edge boundary. Set
][
공집합도 전체도 아닌 $Q subset B$에 대해 $partial_B Q$를 $Q$와 나머지 정점 사이의 무방향 간선 집합으로 쓰자. 다음과 같이 $lambda$를 정한다.
]
$ lambda=min_Q (epsilon |partial_B Q|)/(Z phi(sigma(Q))) <= epsilon/(log 2). $
#t[
Indeed, splitting along a varying coordinate has boundary size at most the cardinality of either side and $w_b>=1$. A minimizing $Q$ gives exactly this ratio on $G times B$ by taking all vertices over $Q$.
][
값이 달라지는 좌표로 나누면 경계 간선 수가 어느 쪽 정점 수보다도 크지 않고 $w_b>=1$이므로 우변을 얻는다. 최솟값을 주는 $Q$에 대응하는 정점을 전부 고르면 $G times B$에서도 같은 비율을 얻는다.
]
#sub([A bound for any competing cut],[다른 절단의 비용 하한])
#t[
Write $f(x,b)$ for the indicator of the proposed set, $p_x=EE_sigma f(x,b)$, $r_b=EE_pi f(x,b)$ and $p=EE_(pi times sigma) f$. We have
][
후보 집합의 지시함수를 $f(x,b)$로 두고 $p_x=EE_sigma f(x,b)$, $r_b=EE_pi f(x,b)$, $p=EE_(pi times sigma) f$로 놓자. 다음이 성립한다.
]
$ phi(p)<= EE_pi phi(p_x)+3 EE_sigma H(r_b). quad (14) $
#t[
Applying the independent-input entropy bound to $f$ and $1-f$ gives $H(p)<=EE_pi H(p_x)+EE_sigma H(r_b)$. Moreover $H(t)-phi(t)=-u log u$ for $u=max(t,1-t)$ is 1-Lipschitz. Thus (14) follows from
][
$f$와 $1-f$에 독립 입력의 엔트로피 상한을 적용하면 $H(p)<=EE_pi H(p_x)+EE_sigma H(r_b)$이다. 또한 $u=max(t,1-t)$이면 $H(t)-phi(t)=-u log u$이고 이 차의 립시츠 상수는 1 이하다. 따라서 다음 식으로 (14)를 얻는다.
]
$ EE_pi |p_x-p|<= EE_(pi times sigma) |f-r_b|= EE_sigma 2r_b (1-r_b)<=2EE_sigma H(r_b). $
#t[
Divide the outgoing cost by $V Z$. By the cube minimum and (11) the result is at least
][
나가는 비용을 $V Z$로 나누자. 초입방체의 최솟값과 식 (11)로 다음 하한을 얻는다.
]
$ lambda EE_pi phi(p_x)+a/(W Z) sum_(b in B) H(r_b)
  >= lambda EE_pi phi(p_x)+a/(W (1+m epsilon)) EE_sigma H(r_b). $
#t[
The final coefficient exceeds $3lambda$ for large $k$. By (14) every minimizer has each $r_b$ equal to zero or one, so only the cube is split. With $H$ in place of $phi$ the same proof works without the Lipschitz estimate.
][
$k$가 크면 마지막 계수는 $3lambda$보다 크다. 식 (14)에 의해 최솟값을 주는 모든 집합에서 각 $r_b$는 0이나 1이다. 따라서 초입방체만 갈라진다. $phi$를 $H$로 바꾸면 립시츠 추정을 생략하고 같은 결론을 얻는다.
]

#pagebreak()
#sub([Total cost and a comparison],[총비용과 비교])
#t[
After each split the new components are products with the connected induced components on the two sides in $B$. Indeed, one direction across the split remains, but these arcs can never be internal again. On each branch all cube vertices are therefore separated before any restriction of the $G$ coordinate. At least one direction of every cube edge over every $x$ has then been deleted. This alone costs $epsilon V m 2^(m-1)$. With $V_"prod"=V 2^m (1+m epsilon)$ denoting initial volume, every run satisfies
][
한 번 나누고 나면 $B$의 양쪽에서 각각 연결요소를 구하고 $G$와 곱한 것이 새 강연결요소다. 두 쪽 사이에 한 방향의 간선은 남지만 이후 같은 요소 안에 들어갈 수 없다. 따라서 재귀 과정의 각 가지에서 $G$ 좌표를 나누기 전에 해당 가지의 초입방체 좌표는 하나로 좁혀진다. 각 $x$에 놓인 초입방체 간선마다 적어도 한 방향이 지워진다. 이 비용만 $epsilon V m 2^(m-1)$이다. 원래 부피를 $V_"prod"=V 2^m (1+m epsilon)$으로 쓰면 어떤 선택을 해도 다음 하한이 성립한다.
]
$ (D c(F))/V_"prod" >= (D epsilon m)/(2(1+m epsilon)) = Omega(log n log log n). $
#t[
Instead apply Lemma 5 in each copy of $G$, with the same deletion set in every copy. Each surviving component projects inside a surviving component of $G$. In the original product the distance between any two of its vertices is at most $(k W)/3+m<=D$. By (13) the normalized deletion cost is $o(log W)=o(log n)$. This proves Theorem 3.
][
이번에는 $G$의 모든 복사본에 보조정리 5의 삭제를 똑같이 적용하자. 각 강연결요소를 $G$에 사영하면 삭제 후 남은 한 강연결요소 안에 들어간다. 원래 곱 그래프에서 이 요소의 두 정점 사이 거리는 $(k W)/3+m<=D$ 이하다. 식 (13)에 의해 정규화한 삭제 비용은 $o(log W)=o(log n)$이다. 정리 3의 증명을 마친다.
]
#sec(12,[Scope of the bounds],[하한의 적용 범위])
#t[
Theorem 1 answers the diameter question for the cut condition in #link(<bfhl>)[[1]]. Even when one discards any fixed fraction less than one of the ordered pairs, the remaining distances can still require a double logarithm in the bound. Theorem 2 concerns a certificate required on every output component. Theorem 3 permits a diameter test, but fixes the objective optimized at each cut.
][
정리 1은 #link(<bfhl>)[[1]]의 절단 조건만으로 지름을 어디까지 제한할 수 있는지 보여 준다. 순서쌍 중 1보다 작은 고정 비율만큼을 버려도 남은 거리의 상한에 이중로그가 필요할 수 있다. 정리 2는 결과로 나온 모든 강연결요소에 같은 증명 조건을 요구할 때 성립한다. 정리 3은 지름 검사를 허용하며 절단마다 최소화할 함수를 지정한다.
]

#t[
For a lower bound against all distributions one would need a different argument. In particular, the costs used in Theorem 3 admit a cheap valid deletion. It remains open whether general directed graphs always admit loss $O(log n)$ for weak diameter, or even $o(log n log log n)$.
][
모든 분해 분포에 적용되는 하한을 얻으려면 다른 논증이 필요하다. 특히 정리 3에서 정한 비용으로는 적은 비용으로 지름을 줄일 수 있다. 모든 유향 그래프에서 약지름을 지키면서 손실을 $O(log n)$으로 줄일 수 있는지, 또는 그보다 약한 목표인 $o(log n log log n)$을 달성할 수 있는지는 여전히 열린 문제다.
]
#heading(level: 1)[#t[References][참고 문헌]]
#block[
  #set par(justify:false,leading:.66em,spacing:.9em,hanging-indent:1.65em)
  #set text(font:("Libertinus Serif","New Computer Modern"),size:11.65pt,lang:"en")
  \[1\] #h(.28em) Karl Bringmann, Nick Fischer, Bernhard Haeupler and Rustam Latypov.
  _Near-Optimal Directed Low-Diameter Decompositions._ ICALP 2025, Article 35.
  #link("https://doi.org/10.4230/LIPIcs.ICALP.2025.35")[DOI 10.4230/LIPIcs.ICALP.2025.35].
  #link("https://arxiv.org/abs/2502.05687v1")[arXiv 2502.05687v1], Theorem 2.1 and Lemmas 2.5 and 2.6. <bfhl>

  \[2\] #h(.28em) Jason Li.
  _Simpler and Faster Directed Low-Diameter Decompositions._
  #link("https://arxiv.org/abs/2505.10244v3")[arXiv 2505.10244v3] (2025), Theorem 1. <li>

  \[3\] #h(.28em) Jason Li, Connor Mowry and Satish Rao.
  _Faster Negative-Weight Shortest Paths and Directed Low-Diameter Decompositions._
  #link("https://arxiv.org/abs/2510.22721v1")[arXiv 2510.22721v1] (2025), Theorem 2.1. <lmr>

  \[4\] #h(.28em) Arnold Filtser.
  _Stochastic Embedding of Digraphs into DAGs._
  #link("https://arxiv.org/abs/2509.23458v1")[arXiv 2509.23458v1] (2025), Section 8, problem 5. <filtser>
]
  ]
}

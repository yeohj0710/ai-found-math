#let study(ko) = {
  let t(en, kr) = if ko { kr } else { en }
  let title = t("Sharp flow-cut gaps for skew multicut and directed linear cut", "단말 순서로 정한 분리 문제에서 최대 흐름과 최소 절단의 격차")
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
      [#t[Flow-cut gaps for ordered demands][순서가 있는 단말쌍의 흐름과 절단] #h(1fr) #author]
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
  let EE = $bb(E)$
  let PP = $bb(P)$
  let LP = math.op("LP")
  let OPT = math.op("OPT")
  let clip = math.op("clip")
  let one = $bold(1)$
  let dist = math.op("dist")
  [
#block(above:0pt, below:12pt)[
  #set par(justify:false,leading:.51em)
  #set text(font:sans,fill:ink,weight:t(700,800),size:t(20pt,22pt))
  #if ko [단말 순서로 정한 분리 문제에서\ 최대 흐름과 최소 절단의 격차] else [Sharp flow-cut gaps for skew multicut\ and directed linear cut]
]
#block(above:0pt,below:14pt)[
  #text(font:sans,weight:t(700,600),size:10.6pt,fill:ink,author)\
  #text(font:sans,weight:400,size:9.2pt,fill:muted,institution)
]
#t[
For three ordered demand patterns we determine, up to constant factors, the asymptotic worst-case ratio of minimum cut cost to maximum total flow. Even with the same terminal pairs, direction matters. We also bound the coding gain in delay-limited unicast and the girth of digraphs requiring more than two acyclic color classes. Section 12 illustrates the size of the constants.
][
단말 순서로 분리할 쌍을 정하는 세 문제에서 최소 절단 비용과 최대 흐름의 비율이 최악의 경우 어떻게 커지는지 상수배 범위에서 구한다. 이 점근적 결과는 같은 단말쌍에도 간선 방향에 따라 달라진다. 지연 시간에 제한이 있는 통신망의 부호화 이득과 두 색으로 비순환 색칠을 할 수 없는 유향 그래프의 최단 순환 길이에 상한을 준다. 12절에서 상수의 크기를 예로 든다.
]
#sec(1,[Three flow-cut gaps],[세 절단 문제의 최악 격차])
#t[
In a finite graph with nonnegative costs $c_e$, a cut deletes edges to disconnect all demanded pairs. In a digraph we use directed paths from source to target. Let $OPT$ be the minimum deletion cost. For the set $cal(P)$ of all paths joining demanded pairs, the distance linear program has value
][
각 간선의 비용이 $c_e >= 0$인 유한 그래프에서 지정한 모든 단말쌍 사이의 경로를 끊는다. 유향 그래프에서는 지정한 방향의 경로만 끊는다. 간선을 삭제하는 데 드는 최소 비용을 $OPT$라 하고 끊어야 할 경로 전체를 $cal(P)$라 하자. 거리 선형계획의 최적값은 다음과 같다.
]
$ LP = min_(ell >= 0) sum_e c_e ell_e quad "s.t." quad sum_(e in P) ell_e >= 1 quad (P in cal(P)). $
#t[
By duality this is the maximum total path flow with capacities $c_e$ and freely chosen amounts per pair. The gap is the supremum of $OPT / LP$ over instances with $LP>0$. Use distinct terminals throughout, $k$ for linear cut and $2k$ for skew multicut. Let $log_2^ast k$ count the base-two logarithms needed to reach a value at most one, starting from $k$.
][
쌍대성에 따라 이 값은 용량이 $c_e$일 때 지정한 쌍들에 보낼 수 있는 흐름의 최대 합이다. 각 쌍에 보낼 양은 자유롭게 정한다. $LP>0$인 예에서 $OPT / LP$의 상한값을 격차라 부른다. 단말은 모두 다르다. 선형 절단에는 $k$개, 스큐 다중 절단에는 $2k$개가 있다. $log_2^ast k$는 $k$에 밑이 2인 로그를 취해 1 이하가 될 때까지 필요한 최소 횟수다.
]

#lead([Theorem 1],[정리 1])
#t[The orders below hold even with unit costs.][모든 간선 비용이 1이어도 다음 차수를 얻는다.]
#block(above: .8em,below:.8em)[
#set text(size:t(11.1pt,11pt))
#align(center,table(
  columns: (1fr,auto,auto),inset: (x:7pt,y:5.4pt),
  align: (left+horizon,center+horizon,center+horizon), stroke: none,
  fill: (_,y)=>if y==0 {rgb("#d9eeea")} else if calc.odd(y) {rgb("#f0f5f7")},
  table.header(t[Problem][문제],t[Demands][분리할 쌍],t[Gap][격차]),
  t[Directed linear cut][유향 선형 절단],[$u_i arrow.r u_j, i>j$],[$Theta(log log k)$],
  t[Directed skew multicut][유향 스큐 다중 절단],[$s_i arrow.r t_j, i>=j$],[$Theta(log log k)$],
  t[Undirected skew multicut][무향 스큐 다중 절단],[$\{s_i,t_j\}, i>=j$],[$Theta(2^(log_2^ast k))$],
))]
#t[
Both directed lower bounds hold on acyclic graphs with arcs only between consecutive layers, going forward. The directed upper bounds give deterministic polynomial-time approximations for rational costs. In the undirected case the gap measures the limitations of this particular linear program.
][
두 유향 문제의 하한은 모든 간선이 바로 다음 층으로 가는 비순환 그래프에서도 성립한다. 비용이 유리수이면 유향 문제의 상한을 결정론적 다항 시간 근사 알고리즘으로 달성한다. 무향 문제에서 이 격차는 거리 선형계획 자체의 한계를 나타낸다.
]

#sub([Two applications],[두 가지 응용])
#t[
A message sent at time $i$ must arrive by $i+D$. The best upper bound on coding from the time-expanded cuts of Chekuri et al. #link(<ckkv>)[[1]] is within $O(log log (D+3))$ of routing. This order for cuts holds even on simple acyclic networks of unit capacity. Whether coding itself realizes this growth remains open here.
][
시각 $i$에 보낸 메시지를 $i+D$까지 전달해야 한다고 하자. Chekuri 등 #link(<ckkv>)[[1]]이 시간별로 그래프를 펼쳐 얻은 부호화 전송률의 상한 가운데 가장 작은 값은 단순 경로 전송률의 $O(log log (D+3))$배 이하다. 모든 용량이 1인 단순 비순환 그래프에서도 이 비율의 차수는 같다. 부호화로 실제 그만큼 전송률을 높일 수 있는지는 여기서 풀지 못했다.
]

#t[
If the vertices of a digraph cannot be partitioned into two acyclic sets, some directed cycle has length $O(sqrt(n log log (n+2)))$, where $n$ counts vertices. The proof exchanges a path for a skew multicut.
][
정점 $n$개인 유향 그래프를 두 비순환 정점 집합으로 나눌 수 없다면 길이가 $O(sqrt(n log log (n+2)))$인 유향 순환이 있다. 경로 위 정점들을 스큐 다중 절단으로 구한 정점들과 맞바꿔 증명한다.
]
#pagebreak()
#sec(2,[Where direction enters],[방향에 따라 격차가 달라지는 이유])
#t[
Chekuri, Kamath, Kannan and Viswanath #link(<ckkv>)[[1, Theorem 4]] proved an $O(log k)$ bound for directed skew multicut under the name triangle-cast. Chekuri and Madan #link(<cm>)[[2, Question 1]] considered both directions of the question, including undirected graphs. Their 2-approximation in the undirected case uses a different relaxation. Bérczi, Chandrasekaran, Király and Madan #link(<bckm>)[[3, pp. 414-415]] give the reductions between the directed problems and discuss the logarithmic upper bound for linear cut.
][
Chekuri, Kamath, Kannan, Viswanath #link(<ckkv>)[[1, 정리 4]]는 유향 스큐 다중 절단을 삼각형 전송 문제(triangle-cast)로 다뤄 $O(log k)$ 상한을 얻었다. Chekuri와 Madan #link(<cm>)[[2, 질문 1]]은 무향 그래프와 유향 그래프에서 이 격차를 물었다. 이들이 무향 문제에서 근사비 2를 얻는 데 쓴 완화는 거리 선형계획과 다르다. Bérczi, Chandrasekaran, Király, Madan #link(<bckm>)[[3, 414-415쪽]]은 유향 문제 사이의 환원과 선형 절단의 로그 상한을 설명했다.
]

#t[
Lupini #link(<lupini>)[[4, Theorem 1.1]] showed that all three gaps are $Omega(log_2^ast k)$. His proof uses interlacing tuples, Ramsey theory and the encoding of disjoint intervals by skew demands. We use his viewpoint of choosing a point in each interval, and his endpoint construction in the undirected lower bound. The sharp orders come from different pairs of rounding and obstruction arguments.
][
Lupini #link(<lupini>)[[4, 정리 1.1]]는 세 격차가 모두 $Omega(log_2^ast k)$임을 보였다. 항들이 번갈아 나타나는 두 수열, 램지 이론, 겹치지 않는 두 구간을 스큐 분리 조건으로 표현하는 방법을 썼다. 여기서도 각 구간에서 점 하나를 고르는 관점을 쓴다. 무향 하한에서는 구간의 양 끝점을 단말과 연결하는 구성도 가져온다. 유향 문제와 무향 문제에서 상한과 하한이 각각 맞아떨어지는 이유는 서로 다르다.
]
#sub([Cumulative profiles],[누적분포])
#t[
On $[m]=\{1,dots,m\}$ use a cumulative profile $x$, namely
][
$[m]=\{1,dots,m\}$ 위의 확률분포를 다음 누적분포 $x$로 나타낸다.
]
$ 0=x_0 <= x_1 <= dots <= x_m=1. $
#t[
Write $[l_x,r_x]$ for the interval from the first to the last positive increment. A step at $i$ has $x_j=one_(j>=i)$. All rounding maps below use shared randomness across profiles. In a directed graph the two profiles $x,y$ along an arc of length $epsilon$ obey only $y_j <= x_j+epsilon$. When $epsilon=0$ we must never reverse the labels. A binary search that can stop near a pivot limits the charge for a reversal. In the lower bound, zero-length arcs force every cheap cut to give monotone labels. Random nested intervals then force many changes of label.
][
증가량이 양수인 첫 위치부터 마지막 위치까지의 구간을 $[l_x,r_x]$라 하자. $i$에 질량이 모이면 $x_j=one_(j>=i)$이다. 아래의 반올림 함수는 모든 입력에서 같은 난수를 쓴다. 길이 $epsilon$인 유향 간선 양 끝의 누적분포 $x,y$에는 $y_j <= x_j+epsilon$이라는 한쪽 방향의 제약만 있다. $epsilon=0$이면 번호가 낮아지는 일이 없어야 한다. 분기점 근처에서 멈출 수 있는 이진 탐색으로 역전 비용을 제한한다. 하한에서는 길이 0인 간선으로 값싼 절단에서 번호의 단조성을 강제한다. 그다음 안으로 좁혀 가는 무작위 구간에서 번호가 자주 바뀜을 보인다.
]

#t[
Undirected edges give the stronger condition $norm(x-y)_infinity <= epsilon$. We can drop monotonicity and require only an output in $[l_x,r_x]$. The search for the median now gives a new distribution on the possible depths. This is related to the recursive domain reduction in work on private interior points #link(<clnss>)[[5, §4]]. For the lower bound we adapt its prefix encoding to produce a random pair on which any such choice is unstable.
][
무향 간선에서는 $norm(x-y)_infinity <= epsilon$이다. 단조성은 요구하지 않고 $[l_x,r_x]$ 안에서 값을 고른다. 중앙값을 찾는 탐색 과정에서 탐색 깊이에 대한 새 분포를 얻는다. 차등 개인정보 보호를 만족하면서 구간 안의 점을 찾는 연구에서도 정의역을 재귀적으로 줄인다 #link(<clnss>)[[5, 4절]]. 하한에서는 그 연구의 접두사 부호화를 응용해 어떤 선택 함수도 값을 자주 달리하는 입력 쌍을 만든다.
]

#t[
All unmarked logs are natural. A missing path has infinite distance. Zero-length walks are allowed in reachability.
][
밑을 밝히지 않은 로그는 자연로그다. 경로가 없으면 거리는 무한대다. 도달 여부를 따질 때는 간선을 한 번도 지나지 않아도 된다.
]

#block(above:.84em,below:.6em)[
  #import "diagram.typ": windows
  #windows()
]
#t[
For $d=4$ the five windows $X_z$ move along a nondecreasing list. In Section 5 the LP pays only $1/d$ for a step to the previous window. Every strict rise in $F$ forces a cut in that reverse direction.
][
$d=4$이면 길이 4인 구간 $X_z$가 정렬한 수열 위에서 다섯 위치를 지난다. 5절에서 이전 구간으로 되돌아가는 간선의 길이는 $1/d$이다. $F$가 엄격히 증가할 때마다 그 반대 방향의 간선을 잘라야 한다.
]

#pagebreak()
#sec(3,[One-sided rounding by binary search],[이진 탐색을 이용한 단방향 반올림])
#thm(t[Lemma 2][보조정리 2],t[
For $m>=2$ put $d=1+floor(log_2 m)$ and $lambda=8 ln(d+1)$. There is a random map $R$ from profiles to $[m]$ that returns $i$ on a step at $i$. For $epsilon>=0$ it satisfies
][
$m>=2$에 대해 $d=1+floor(log_2 m)$, $lambda=8 ln(d+1)$로 놓자. 누적분포에서 $[m]$으로 가는 무작위 함수 $R$이 있다. $i$에 질량이 모인 입력은 $i$로 보내고 $epsilon>=0$일 때 다음 조건을 만족한다.
] + [
$ (forall j, y_j <= x_j+epsilon) quad ==> quad PP[R(x)>R(y)] <= 4 lambda epsilon. quad (1) $
])
#t[
Build a binary search tree on $[m]$. Take the lower median of each consecutive interval as pivot and recurse on the labels strictly to either side. A search visits at most $d$ nodes. At each pivot $i$ independently draw two independent offsets $a_i,b_i$ from the density
][
$[m]$ 위에 이진 탐색 트리를 만든다. 각 구간의 중앙값을 분기점으로 삼되 가운데 두 수가 있으면 작은 쪽을 쓴다. 분기점을 뺀 양쪽 구간에서 이 과정을 반복한다. 한 번의 탐색은 노드를 최대 $d$개 방문한다. 각 분기점 $i$에서 두 수 $a_i,b_i$를 다음 밀도로 뽑는다. 모든 추출은 서로 독립이다.
]
$ f(t) = (lambda exp(-lambda (t-1/8))) / (1-exp(-lambda/8)), quad 1/8 <= t <= 1/4. $
#t[
Go left if $x_(i-1)>1/2+a_i$, right if $x_i<1/2-b_i$. Otherwise stop at $i$. These tests are disjoint. Until stopping, the search interval retains the least $j$ with $x_j>=1/2$, so an empty child is never used. On a step profile the search stops exactly at the step.
][
$x_(i-1)>1/2+a_i$이면 왼쪽으로, $x_i<1/2-b_i$이면 오른쪽으로 간다. 둘 다 아니면 $i$에서 멈춘다. 두 조건은 동시에 성립할 수 없다. 멈출 때까지 $x_j>=1/2$인 최소 $j$가 탐색 구간에 남으므로 빈 자식으로 갈 일은 없다. 한 점에 질량이 모이면 그 점에서만 멈춘다.
]

#t[
Write $Q(t)=PP[a_i>=t]$. Extending $f$ by zero off its support and using $exp(-lambda/8)=1/(d+1)$ gives $f(t)<=lambda(Q(t)+1/d)$. Since $Q$ is nonincreasing,
][
$Q(t)=PP[a_i>=t]$라 하자. 밀도 구간 밖에서 $f=0$으로 놓는다. $exp(-lambda/8)=1/(d+1)$이므로 $f(t)<=lambda(Q(t)+1/d)$이다. $Q$가 증가하지 않으므로
]
$ PP[t<=a_i<t+epsilon] <= lambda epsilon (Q(t)+1/d). quad (2) $
#t[
Assume $epsilon<1/8$, as (1) is trivial otherwise. Let $p_i (x)$ be the probability that $x$ would stop if started at $i$. Conditional on both searches reaching $i$, the offsets there retain their laws. A reversal needs a first different decision with $x$ later than $y$ in the order left, stop, right. Two events cover it.
][
$epsilon>=1/8$이면 (1)은 자명하다. $epsilon<1/8$로 놓고 $i$에서 시작할 때 $x$가 거기서 멈출 확률을 $p_i (x)$라 하자. 두 탐색이 모두 $i$에 도달했다는 조건 아래서도 이 노드의 난수 분포는 그대로다. 결과가 역전되려면 결정이 처음 달라질 때 왼쪽, 정지, 오른쪽 순으로 $x$가 $y$보다 뒤에 있어야 한다. 다음 두 사건이 이 경우를 모두 포함한다.
]

#t[
If $y$ alone goes left, $a_i in [t,t+epsilon)$ with $t=x_(i-1)-1/2$. For positive probability we need $x_(i-1)>1/2+1/8-epsilon>1/2$. Thus $x$ cannot go right and $Q(t)=p_i (x)$. By (2) this event costs at most $lambda epsilon(p_i (x)+1/d)$ in probability.
][
$y$만 왼쪽으로 가면 $t=x_(i-1)-1/2$에 대해 $a_i in [t,t+epsilon)$이다. 양의 확률로 일어나려면 $x_(i-1)>1/2+1/8-epsilon>1/2$이다. 이때 $x$는 오른쪽으로 갈 수 없어 $Q(t)=p_i (x)$이다. (2)에 따라 이 사건의 확률은 $lambda epsilon(p_i (x)+1/d)$ 이하다.
]

#t[
If $x$ alone goes right, $b_i in [t,t+epsilon)$ with $t=1/2-y_i$. For positive probability $y_i<1/2-1/8+epsilon<1/2$, so $y$ cannot go left and $Q(t)=p_i (y)$. This gives the bound $lambda epsilon(p_i (y)+1/d)$.
][
$x$만 오른쪽으로 가면 $t=1/2-y_i$에 대해 $b_i in [t,t+epsilon)$이다. 양의 확률로 일어나려면 $y_i<1/2-1/8+epsilon<1/2$라서 $y$는 왼쪽으로 갈 수 없다. $Q(t)=p_i (y)$이므로 이 사건의 확률은 $lambda epsilon(p_i (y)+1/d)$ 이하다.
]

#t[
The sum of $p_i (x)$ over nodes visited by $x$ has expectation one, since the search stops exactly once. The same holds for $y$. Summing the two bounds over common visits gives at most $lambda epsilon (1+1+2)$, proving (1).
][
$x$의 탐색은 한 번만 멈추므로 방문한 노드에 대해 $p_i (x)$를 더한 값의 기댓값은 1이다. $y$도 마찬가지다. 두 탐색이 함께 방문한 노드에서 두 상한을 합치면 $lambda epsilon (1+1+2)$ 이하이므로 (1)을 얻는다.
]

#sub([The linear cut],[선형 절단])
#t[
Given feasible lengths and ordered terminals $u_1,dots,u_m$, put $x_0 (v)=0$, $x_m (v)=1$ and
][
가능한 길이 배정과 순서가 있는 단말 $u_1,dots,u_m$이 주어지면 $x_0 (v)=0$, $x_m (v)=1$로 두고 나머지 값을 다음과 같이 정한다.
]
$ x_j (v)=min(1, dist(\{u_(j+1),dots,u_m\},v)) quad (1<=j<m). $
#t[
These profiles have a step at $i$ for $u_i$. On arc $v w$ the triangle inequality gives $x_j (w)<=x_j (v)+ell_(v w)$. Delete arcs with decreasing labels. This cuts all demanded paths, and (1) bounds each deletion probability by $32 ln(d+1)ell_(v w)$. In particular a zero-length arc is preserved.
][
$u_i$에서는 $i$에 질량이 모인다. 간선 $v w$에서는 삼각부등식으로 $x_j (w)<=x_j (v)+ell_(v w)$를 얻는다. 번호가 낮아지는 간선을 지우면 지정한 경로가 모두 끊긴다. (1)에 따라 각 간선을 지울 확률은 $32 ln(d+1)ell_(v w)$ 이하다. 특히 길이가 0인 간선은 남는다.
]
#pagebreak()
#sec(4,[Skew demands and a deterministic algorithm],[스큐 분리 조건과 결정론적 알고리즘])
#t[
For directed skew multicut add $m=k+1$ new ordered terminals $u_i$ and the following undeletable arcs of length zero for $1<=i<=k$, as in #link(<bckm>)[[3, p. 414]].
][
유향 스큐 다중 절단에는 #link(<bckm>)[[3, 414쪽]]의 환원을 쓴다. 단말 $u_i$를 순서대로 $m=k+1$개 더한다. $1<=i<=k$에 대해 지울 수 없는 다음 간선을 길이 0으로 추가한다.
]
$ u_(i+1) arrow.r s_i, quad t_i arrow.r u_i. $
#t[
A path descending in terminal index contains a segment between consecutive terminal visits with decreasing indices. Its interior connects $s_i$ to $t_j$ for $i>=j$. Conversely every such connection extends to a descending path. Thus the length and cut requirements agree, and Section 3 applies to the enlarged list. This proves the directed upper bounds of Theorem 1.
][
큰 번호의 단말에서 작은 번호의 단말로 가는 경로에서 연달아 방문한 두 단말의 번호가 낮아지는 구간이 있다. 그 안에서 $i>=j$인 $s_i$와 $t_j$가 이어진다. 역으로 그런 경로는 양 끝에 간선을 하나씩 붙여 번호가 낮아지는 단말 사이의 경로로 만들 수 있다. 길이 조건과 절단 조건이 각각 일치하므로 3절을 적용하면 정리 1의 유향 상한을 얻는다.
]
#sub([A local score],[각 노드에서 계산할 점수])
#t[
Use the same tree with $m=k$ for linear cut. For $k=1$ in linear cut delete nothing. With rational costs find rational optimal lengths by a polynomial-size linear program. Cap lengths at one. For each terminal used as a start require a potential in $[0,1]$ on vertices, zero at that start and one at every forbidden target, increasing by at most $ell_e$ on each arc $e$. Summing along a path gives necessity of unit distance, and truncated distances from the start give the converse.
][
선형 절단은 $m=k$로 두고 같은 트리를 쓴다. 단말이 하나면 아무것도 지우지 않는다. 비용이 유리수이면 다항 크기 선형계획으로 최적 길이를 유리수로 얻는다. 길이는 1 이하로 제한해도 된다. 출발 단말마다 각 정점에 $[0,1]$의 값을 준다. 출발점에서는 0, 분리할 도착점에서는 1로 고정하고 간선 $e$를 따라 최대 $ell_e$만큼 증가하게 한다. 이 부등식을 경로 위에서 더하면 길이가 1 이상이다. 역으로 출발점에서 잰 거리를 1에서 자르면 이 조건을 만족한다.
]

#t[
Keep the profiles fixed. First delete original arcs of length at least $1/8$, paying at most eight times their LP contribution. At a node $i$ let $E'$ contain the remaining original arcs with both endpoints there. An offset pair partitions the vertices into left, stop, right. Let $Z$ be the cost in $E'$ directed from a later group to an earlier one, and $S(v)$ the indicator of stopping. With $Lambda=8 ceil(log_2 (d+1))>=lambda$, use the score
][
누적분포는 고정한다. 길이가 $1/8$ 이상인 원래 간선들을 먼저 지운다. 비용은 이 간선들이 선형계획에 기여한 값의 8배 이하다. 노드 $i$에 양 끝점이 모두 온 나머지 원래 간선들의 집합을 $E'$라 하자. 난수 두 개가 정점을 왼쪽, 정지, 오른쪽 세 집단으로 나눈다. $E'$에서 뒤 집단에서 앞 집단으로 가는 비용의 합을 $Z$, 정지 여부를 $S(v)$라 한다. $Lambda=8 ceil(log_2 (d+1))>=lambda$로 놓고 다음 점수를 쓴다.
]
$ Z - Lambda sum_(v w in E') c_(v w) ell_(v w) (S(v)+S(w)+2/d). quad (3) $
#t[
The two local probability estimates in Section 3 show that (3) has nonpositive expectation. For each offset, split its range at all comparison thresholds of the vertices present. Apart from endpoints of probability zero the score is constant on every resulting open rectangle. Test all pairs of interval midpoints, at most $O((abs(V)+1)^2)$ for the augmented graph. Choose one with nonpositive score and continue. There are at most $m$ nodes and all rational operations use polynomial bit length. No probabilities need to be evaluated.
][
3절의 두 확률 상한에 따라 (3)의 기댓값은 0 이하다. 각 난수의 범위를 현재 정점의 비교 기준에 따라 나눈다. 확률이 0인 경계를 빼면 이렇게 나눈 각 직사각형 안에서 점수가 일정하다. 두 구간의 중점 쌍을 모두 조사한다. 추가한 정점을 포함해 최대 $O((abs(V)+1)^2)$쌍이다. 점수가 0 이하인 쌍 하나를 골라 진행한다. 노드는 최대 $m$개이고 유리수 연산에 필요한 비트 수도 다항식 이하다. 확률값은 계산하지 않는다.
]

#t[
Zero-length arcs cannot go backward between groups, by the tests. Each short arc cut by the final labels contributes to $Z$ exactly once. Each arc enters (3) at most $d$ times, with at most two stop indicators in total. Summing gives a cost bound of $4 Lambda LP$, including the long arcs.
][
비교 조건상 길이 0인 간선은 앞 집단으로 거슬러 갈 수 없다. 최종 번호에 따라 잘린 짧은 간선은 $Z$에 한 번만 들어간다. 각 간선은 (3)에 최대 $d$번 등장하고 양 끝의 정지 지표 합은 총 2 이하다. 모두 더하면 긴 간선까지 포함한 비용은 $4 Lambda LP$ 이하다.
]

#sub([Unit costs in the lower bounds],[하한을 유지하는 단위 비용 변환])
#t[
For any of the three problems, scale positive rational costs to integers. Replace an edge of cost $q$ by $q$ two-edge paths with private interiors, respecting directions. The simple unit-cost graph preserves both optima after scaling. An old edge is lost only if every replacement path is cut, and this costs exactly $q$ at minimum. Copy its LP length onto the first edge of each path. In reverse, use the minimum two-edge length, feasible by concatenation and no more expensive in total. This use of the bundle construction #link(<lupini>)[[4]] is for existence. Its size need not be polynomial in the cost bit length.
][
세 문제 모두 양의 유리수 비용을 한꺼번에 정수로 확대한다. 비용 $q$인 간선을 길이 두 칸인 경로 $q$개로 바꾼다. 내부 정점은 서로 다르고 방향은 유지한다. 이 단순 그래프에서 비용을 모두 1로 두면 확대 후 두 최적값이 유지된다. 원래 간선을 없애려면 새 경로를 모두 끊어야 하고 최소 비용은 $q$다. 원래 길이를 각 경로의 첫 간선에 복사한다. 반대로는 두 간선의 길이 합 중 최솟값을 쓴다. 경로를 이으면 길이 조건을 만족하고 총비용도 늘지 않는다. #link(<lupini>)[[4]]의 이 구성은 존재 증명에 쓴다. 그래프 크기는 비용의 비트 수에 대해 다항식을 넘을 수 있다.
]

#pagebreak()
#sec(5,[Many changes in overlapping windows],[서로 겹치는 구간에서 선택값의 변화])
#t[
Restart with an integer $d>=2$, now the width of a window. Use the parameters
][
이제 정수 $d>=2$를 구간 안에 들어가는 항의 개수로 새로 정한다. 다음 값을 쓴다.
]
$ b=16, quad L=b^(2d), quad B=L^4, quad D_j=B^(L+1-j) thin (1<=j<=L+1), quad k=2D_1. $
#t[
On the nondecreasing $d$-tuples in $[k]$, repetitions allowed, let $F$ take values in $[k]$, be nondecreasing in coordinatewise order and satisfy $F(a,dots,a)=a$. The output is between the extreme entries. We construct one distribution of window lists that works against every such $F$.
][
$[k]$의 원소 $d$개를 중복을 허용해 작은 순서로 나열한다. 함수 $F$는 이 수열을 $[k]$로 보내며 좌표별 순서를 보존하고 $F(a,dots,a)=a$를 만족한다. 따라서 출력은 양 끝값 사이다. 이런 모든 $F$에 동시에 통하는 구간 목록의 분포 하나를 만든다.
]

#t[
Draw $m$ uniformly among the integers $D_1+1,dots,2D_1$. Independently, starting with $I_0=[1,L]$, partition the current integer interval into $b$ consecutive equal parts and choose a part uniformly to become the next interval. Take $2d$ steps with fresh choices. Set
][
정수 $D_1+1,dots,2D_1$ 중 $m$을 균등하게 뽑는다. 이와 독립적으로 정수 구간 $I_0=[1,L]$에서 시작해 현재 구간을 연속한 $b$개 구간으로 등분한다. 매번 한 구간을 균등하게 뽑아 다음 구간으로 삼는다. 이를 $2d$번 반복해 다음 수열을 만든다.
]
$ s_i=min I_i, quad a_i=m-D_(s_i) quad (1<=i<=2d), $
$ X_z=(a_(z+1),dots,a_(z+d)) quad (0<=z<=d). $
#t[
The indices $s_i$ are nondecreasing and may tie. The marks $a_i$ are nondecreasing too. The figure in Section 2 shows how their windows overlap.
][
$s_i$는 감소하지 않으며 같은 값이 나올 수 있다. 따라서 $a_i$도 감소하지 않는다. 각 구간이 어떻게 겹치는지는 2절 그림에 보였다.
]
#thm(t[Lemma 3][보조정리 3],t[For every integer $d>=2$, every such $F$ satisfies][정수 $d>=2$와 위의 모든 $F$에 대해 다음 부등식이 성립한다.] + [
$ EE sum_(z=1)^d one_(\{F(X_z)>F(X_(z-1))\}) >= d/2. quad (4) $
])
#sub([Inserting one mark at a time],[한 항씩 넣을 때의 변화])
#t[
At stage $i$ keep only the first $i$ marks, replacing all later ones by $m$. Write $X_z^i$ for the resulting window and $Y_z^i=F(X_z^i)$. The outputs are nondecreasing in $z$. Inserting a mark before the trailing copies of $m$ yields by coordinatewise comparison
][
단계 $i$에서는 처음 $i$개 항만 두고 그 뒤를 모두 $m$으로 채운다. 이때 구간을 $X_z^i$, 출력을 $Y_z^i=F(X_z^i)$라 하자. 출력은 $z$가 커질 때 감소하지 않는다. 끝의 $m$들 앞에 한 항을 넣으면 좌표별 비교로 다음을 얻는다.
]
$ Y_z^i<=Y_z^(i-1), quad Y_z^i>=Y_(z-1)^(i-1) thin (z>=1), quad 1<=i<=2d. $
#t[
Take independent auxiliary thresholds $T_j$ uniform on the real intervals $[D_j/2,D_j]$, $1<=j<=L$, independent also of the list. Set
][
$1<=j<=L$에 대해 실수 구간 $[D_j/2,D_j]$에서 보조 기준값 $T_j$를 균등하게 뽑는다. 기준값들은 서로 독립이고 수열과도 독립이다. 다음과 같이 센다.
]
$ W_0^i=0, quad W_j^i=abs(\{0<=z<=d:Y_z^i<=m-T_j\}). $
#t[
Each $W^i$ is nondecreasing in $j$ as the thresholds decrease. We have $W^0=0$ and $W_L^(2d)=d+1$, since the last mark is at most $m-D_L$. Each counted $z>=1$ at stage $i$ gives a counted $z-1$ at stage $i-1$. Thus
][
기준값이 작아지므로 $W^i$는 $j$가 커질 때 감소하지 않는다. 마지막 항이 $m-D_L$ 이하이므로 $W^0=0$, $W_L^(2d)=d+1$이다. 단계 $i$에서 센 $z>=1$마다 이전 단계에서 $z-1$을 셌다. 따라서
]
$ 0<=W_j^i-W_j^(i-1)<=1. quad (5) $

#t[
For $I=[l,r]$ let $V(W,I)=W_r-W_(l-1)$ and write $V_i=V(W^(i-1),I_i)$. We have $V_1=0$. Fix $m$, all thresholds and choices through $I_(i-1)$. The $b$ possible variations of $W^(i-1)$ on the children sum to its variation on the parent, at most $V_(i-1)+1$ by (5). Consequently
][
$I=[l,r]$에 대해 $V(W,I)=W_r-W_(l-1)$, $V_i=V(W^(i-1),I_i)$라 쓰자. $V_1=0$이다. $m$과 모든 기준값, $I_(i-1)$까지의 선택을 고정한다. 자식 구간 $b$개에서 $W^(i-1)$의 증가량을 더하면 부모 구간의 증가량과 같다. (5)에 따라 이 값은 $V_(i-1)+1$ 이하다. 따라서
]
$ EE V_i <= (EE V_(i-1)+1)/b <= 1/(b-1) quad (2<=i<=2d). quad (6) $
#pagebreak()
#sub([The small effect of later marks],[뒤에 넣은 항이 미치는 영향])
#t[
For each $1<=j<=L$ put $i(j)=abs(\{i:s_i<=j\})$. Let $cal(A)$ be the event that the following equalities hold simultaneously. Its probability is at least $1-4(d+1)L/B$.
][
$1<=j<=L$에 대해 $i(j)=abs(\{i:s_i<=j\})$로 두자. 다음 등식이 모든 $j$에서 동시에 성립하는 사건 $cal(A)$의 확률은 $1-4(d+1)L/B$ 이상이다.
]
$ W_j^(2d) = W_j^(i(j)) quad (1<= j<=L). quad (7) $
#t[
Fix the chain of intervals. For fixed $z,j$ compare $f(m)=Y_z^(2d)$ and $g(m)=Y_z^(i(j))$. The marks omitted at stage $i(j)$ are within $D_(j+1)$ of $m$. Translating the entire final list by $D_(j+1)$ therefore raises it coordinatewise at least as far as replacing the omitted marks by $m$. With $f$ extended to the right of $2D_1$ by $k$, we have
][
구간들을 고정한다. 주어진 $z,j$에서 $f(m)=Y_z^(2d)$와 $g(m)=Y_z^(i(j))$를 비교한다. 단계 $i(j)$에서 아직 넣지 않은 항은 $m$과의 차이가 $D_(j+1)$ 이하다. 최종 수열의 모든 항에 $D_(j+1)$을 더하면 이 항들만 $m$으로 바꾼 수열보다 각 좌표가 크거나 같다. $2D_1$보다 큰 입력에서 $f$를 $k$로 연장하면
]
$ f(m)<=g(m)<=f(m+D_(j+1)). $
#t[
The sum of the outer differences over $m$ cancels except for the end terms. Since $1<=f<=2D_1$ and there are $D_1$ translates,
][
양 끝의 차이를 $m$에 대해 더하면 양 끝부분의 항만 남는다. $1<=f<=2D_1$이고 $m$의 선택지는 $D_1$개이므로
]
$ EE_m [g(m)-f(m)] <= 2D_(j+1). $
#t[
Conditional on $m$, the chance that $m-T_j$ separates these two values is at most $2(g(m)-f(m)) / D_j$. After averaging it is at most $4/B$. A union bound over the $(d+1)L$ choices proves (7) with the stated probability.
][
$m$을 고정하면 $m-T_j$가 두 값을 달리 분류할 확률은 $2(g(m)-f(m)) / D_j$ 이하다. 평균을 내면 $4/B$ 이하다. $(d+1)L$개 경우에 합집합 상한을 적용하면 (7)에 대해 주장한 확률을 얻는다.
]
#sub([Counting increases],[증가 횟수])
#t[
Write $W=W^(2d)$. Every final output is at most $a_(2d)=m-D_(s_(2d))<=m-T_(s_(2d))$. Thus $W$ reaches $d+1$ by $s_(2d)$ and stays there. Set $s_(2d+1)=s_(2d)+1$. On $cal(A)$ the count below $s_1$ is zero. Each nonempty $[s_i,s_(i+1)-1]$ lies in $I_i$ by nesting, with last interval $I_(2d)=\{s_(2d)\}$. By (7) we have $W=W^i$ on each such interval. By (5), $W_(s_i-1)>=W_(s_i-1)^(i-1)$ even for ties. Using (5) at the right endpoint gives
][
$W=W^(2d)$로 놓자. 모든 최종 출력은 $a_(2d)=m-D_(s_(2d))<=m-T_(s_(2d))$ 이하다. 따라서 $W$는 $s_(2d)$에서 이미 $d+1$이고 이후에도 같다. $s_(2d+1)=s_(2d)+1$로 둔다. $cal(A)$에서는 $s_1$ 전까지 값이 0이다. 비어 있지 않은 각 $[s_i,s_(i+1)-1]$은 구간의 포함 관계에 따라 $I_i$ 안에 있다. 마지막 구간은 $I_(2d)=\{s_(2d)\}$이다. 각 구간에서 (7)에 따라 $W=W^i$이다. $s_i$에 중복이 있어도 (5)에 따라 $W_(s_i-1)>=W_(s_i-1)^(i-1)$이다. 오른쪽 끝에서 다시 (5)를 쓰면
]
$ W_(s_(i+1)-1)-W_(s_i-1) <= 1+V_i. $
#t[
Let $J$ count indices where $W$ increases. Summing only over intervals with a positive increment gives $d+1<=J+sum_i V_i$. Each jump admits at least one output value never counted before. Equal outputs cross the threshold together. Hence at least $J$ distinct outputs occur. Being nondecreasing, they change at least $J-1$ times.
][
$W$가 증가한 위치 수를 $J$라 하자. 증가량이 양수인 구간에 대해서만 더하면 $d+1<=J+sum_i V_i$이다. 증가할 때마다 아직 세지 않은 출력값이 하나 이상 들어온다. 같은 출력값은 모두 동시에 들어오므로 서로 다른 값이 $J$개 이상이다. 출력이 감소하지 않으므로 적어도 $J-1$번 바뀐다.
]

#t[
The count of changes is nonnegative even off $cal(A)$. By (6) its expectation is at least
][
$cal(A)$ 밖에서도 변화 횟수는 음수가 아니다. (6)에 따라 기댓값의 하한은 다음과 같다.
]
$ d PP[cal(A)]-sum_i EE V_i >= d (1-4(d+1)L/B) - (2d)/(b-1) >= d/2. $
#t[
Indeed $4(d+1)L/B=4(d+1)2^(-24d)<=12 times 2^(-48)$ for $d>=2$. This proves Lemma 3.
][
$d>=2$일 때 $4(d+1)L/B=4(d+1)2^(-24d)<=12 times 2^(-48)$을 썼다. 보조정리 3이 성립한다.
]

#sub([Why the intervals are nested],[구간을 차례로 좁히는 이유])
#t[
A large jump at one threshold could conceal many windows with a common output. Inequality (5) alone does not rule this out, since all insertions could add to the same jump. The random choice of a child keeps the expected old variation there small by (6). Translation lets us use this estimate for the final list, even though that list depends on every child choice. We used monotonicity both to interlace successive lists in (5) and to sandwich the future outputs in the proof of (7).
][
한 기준값에서 증가량이 크면 여러 구간의 출력이 같을 수 있다. 새 항을 넣을 때마다 같은 위치에서 값이 늘어날 수 있으므로 (5)만으로는 이를 막지 못한다. 자식 구간을 무작위로 고르면 (6)에 따라 그 안에서 기존 증가량의 기댓값이 작다. 최종 수열은 자식 구간을 고른 결과에 따라 달라진다. 수열 전체를 평행이동하면 그래도 이 기댓값을 쓸 수 있다. (5)에서 연속한 두 단계의 출력을 비교할 때와 (7)에서 이후 출력을 양쪽에서 제한할 때 모두 단조성을 썼다.
]
#pagebreak()
#sec(6,[A directed graph from the window test],[구간 비교로 만드는 유향 그래프])
#t[
Use the $k,d$ of Section 5. The vertices are all nondecreasing $d$-tuples in $[k]$, with ordered terminals $u_i=(i,dots,i)$. Add a forward arc $x arrow.r y$ for each distinct pair with $x<=y$ coordinatewise. It has cost one and length zero.
][
5절의 $k,d$를 쓴다. $[k]$의 원소 $d$개를 중복을 허용해 작은 순서로 나열한 모든 수열을 정점으로 둔다. 단말은 $u_i=(i,dots,i)$이다. 서로 다른 두 정점의 좌표별 순서가 $x<=y$이면 순방향 간선 $x arrow.r y$를 넣는다. 비용은 1, 길이는 0이다.
]

#t[
Sample the marks and an independent uniform $z in [d]$. Assign the probability of $X_z arrow.r X_(z-1)$ as cost to that reverse arc, combining identical arcs and dropping loops. These arcs go opposite to coordinatewise order. Their costs are positive rationals summing to at most one, since the chain and translation are finite uniform choices. Give each reverse arc length $1/d$.
][
5절의 수열을 뽑고 독립적으로 $[d]$에서 $z$를 균등하게 뽑는다. 역방향 간선 $X_z arrow.r X_(z-1)$이 나올 확률을 그 비용으로 정한다. 같은 간선은 합치고 자기 고리는 뺀다. 역방향 간선은 좌표별 순서를 거스른다. 구간과 평행이동을 유한한 선택지에서 균등하게 뽑으므로 각 비용은 양의 유리수이고 합은 1 이하다. 역방향 간선에는 길이 $1/d$를 준다.
]
#sub([A cheap length assignment],[길이 배정의 비용 상한])
#t[
For any threshold $a$ count tuple entries at most $a$. This count cannot increase on a forward arc. It increases by at most one on a reverse arc, since the windows overlap in $d-1$ entries. Taking $a=i$ shows that a path from $u_j$ to $u_i$ with $j>i$ must raise the count from zero to $d$. The lengths are feasible and $LP<=1/d$.
][
임의의 $a$에 대해 수열에서 $a$ 이하인 항의 수를 센다. 순방향 간선에서는 이 수가 늘 수 없다. 역방향 간선에서는 구간 사이에 $d-1$개 항이 겹쳐 최대 1만큼 늘어난다. $a=i$로 놓으면 $j>i$일 때 $u_j$에서 $u_i$로 가는 경로에서 이 수가 0에서 $d$까지 늘어야 한다. 따라서 길이 조건이 성립하고 $LP<=1/d$이다.
]
#sub([The cost of every cut],[절단 비용의 하한])
#t[
If a cut deletes a forward arc it costs at least one. Otherwise label each vertex by the largest index of a terminal reaching it in the remaining graph. Terminal 1 reaches all vertices. Each terminal has its own index by validity. The labels are nondecreasing on surviving arcs, in particular on all forward arcs. They give exactly a function $F$ of the type in Lemma 3.
][
순방향 간선을 하나라도 자르면 비용이 1 이상이다. 그렇지 않으면 남은 그래프에서 각 정점에 도달할 수 있는 단말 중 가장 큰 번호를 그 정점에 준다. 단말 1은 어디에나 도달한다. 절단 조건에 따라 각 단말은 자기 번호를 받는다. 남은 간선에서 번호는 낮아지지 않는다. 특히 순방향 간선 전체에서 그러므로 이 번호 함수 $F$는 보조정리 3의 가정을 만족한다.
]

#t[
A reverse arc with a strict decrease must be cut. Its total contribution over such arcs is at least $1/2$ by (4) divided by $d$. Thus $OPT>=1/2$. In particular some demanded path exists, and its least edge cost is a positive lower bound on $LP$. The ratio is at least $d/2$.
][
번호가 낮아지는 역방향 간선은 반드시 잘린다. (4)를 $d$로 나누면 이런 간선의 총비용은 $1/2$ 이상이다. 따라서 $OPT>=1/2$이다. 끊어야 할 경로가 하나 이상 있고 그 경로에서 가장 작은 간선 비용이 $LP$의 양의 하한이다. 격차는 $d/2$ 이상이다.
]
#sub([Skew demands and all large sizes],[스큐 분리 조건과 단말 수])
#t[
Add fresh $s_i,t_i$ with cost-one, length-zero arcs $s_i arrow.r u_(i+1)$ and $u_i arrow.r t_i$ for $1<=i<k$. Leave $s_k,t_k$ isolated. Now $i>=j$ is exactly $i+1>j$, so the same bounds hold. For $k_d=2B^L$ we have $log log k_d=Theta(d)$. For $k_d<=k'<k_(d+1)$ pad with isolated terminals or pairs. Then $log log k'<=log log k_(d+1)=O(d)$. In both problems the number of vertices is at most $(k')^d+2k'$. This proves the directed lower bounds before the restriction to layers.
][
새 단말 $s_i,t_i$를 두고 $1<=i<k$에서 비용 1, 길이 0인 간선 $s_i arrow.r u_(i+1)$와 $u_i arrow.r t_i$를 넣는다. $s_k,t_k$는 고립시킨다. $i>=j$와 $i+1>j$가 동치이므로 같은 상한과 하한이 성립한다. $k_d=2B^L$이면 $log log k_d=Theta(d)$이다. $k_d<=k'<k_(d+1)$이면 고립 단말이나 단말쌍을 더한다. $log log k'<=log log k_(d+1)=O(d)$이고 두 문제 모두 정점 수는 $(k')^d+2k'$ 이하다. 층을 제한하기 전의 유향 하한을 얻었다.
]

#sub([Sharpness for the map itself],[반올림 함수에 필요한 상수])
#t[
The same calculation shows directly why (1) needs the double logarithm. Take empirical cumulative profiles, the counts at thresholds divided by $d$. On a forward arc the head profile is no larger than the tail profile. Consider a map that returns $i$ almost surely on each step at $i$ and satisfies (1) with a finite coefficient. Taking $epsilon=0$ forces it to respect every forward arc almost surely. These finitely many requirements hold simultaneously. Since constant tuples correspond to steps, each realization outside a null set gives a selector as in Lemma 3.
][
(1)에서 이중로그가 필요한 이유를 같은 계산으로 직접 확인할 수 있다. 각 기준값 이하인 항의 수를 $d$로 나눠 경험 누적분포를 만든다. 순방향 간선에서는 끝점의 누적분포가 시작점의 누적분포보다 크지 않다. $i$에 질량이 모이면 확률 1로 $i$를 반환하고 유한한 계수로 (1)을 만족하는 함수를 보자. $epsilon=0$일 때 확률 1로 각 순방향 간선의 순서를 보존한다. 유한개의 조건이므로 동시에 성립한다. 모든 항이 같은 수열은 그 값을 받으므로 확률 0인 경우를 빼면 보조정리 3의 선택 함수가 된다.
]

#t[
On a random reverse step the inversion probability averaged over both sources of randomness is at least $1/2$, while $epsilon=1/d$ suffices. Thus some pair requires a coefficient at least $d/2$. For $k_d<=m<k_(d+1)$ append ones to the profiles to reach $m$ labels. Steps at the extremes still bound each output almost surely by (1).
][
무작위 역방향 이동에서 두 종류의 무작위 선택을 함께 평균하면 역전 확률은 $1/2$ 이상이다. 그런데 $epsilon=1/d$면 충분하므로 어떤 입력 쌍에서는 계수가 $d/2$ 이상이어야 한다. $k_d<=m<k_(d+1)$이면 누적분포 뒤에 1을 더 붙여 $m$개로 늘린다. 양 끝에 각각 질량을 모은 분포와 비교하면 (1)에 따라 출력은 확률 1로 여전히 양 끝값 사이다.
]
#pagebreak()
#sec(7,[Rounding in an undirected graph],[무향 그래프에서의 반올림])
#thm(t[Lemma 4][보조정리 4],t[
On profiles over $[m]$ there is a random map $R$ always taking $x$ to $[l_x,r_x]$ and satisfying, for an absolute $C$,
][
$[m]$ 위의 누적분포 $x$를 항상 $[l_x,r_x]$ 안으로 보내는 무작위 함수 $R$이 있다. 절대상수 $C$에 대해 다음을 만족한다.
] + [
$ PP[R(x)!=R(y)] <= C 2^(log_2^ast m) norm(x-y)_infinity. quad (8) $
])
#t[
For $m<=2$ take the least index with $x_i>=U$, using one uniform $U in (0,1)$ for all profiles. This gives coefficient one. For $m>=3$ put
][
$m<=2$이면 모든 입력에 같은 균등 난수 $U in (0,1)$를 써서 $x_i>=U$인 최소 번호를 고른다. 이때 계수 1이면 된다. $m>=3$이면 다음 값을 쓴다.
]
$ h=log_2^ast m, quad a=1/(16h^2), quad D=ceil(log_2 m). $
#t[
Then $log_2^ast D=h-1$ because the thresholds $T_0=1$, $T_(q+1)=2^(T_q)$ are integers and $log_2^ast m$ is the least $q$ with $m<=T_q$. The reduction to $D$ labels uses the larger of the two tails discarded by a median search.
][
$T_0=1$, $T_(q+1)=2^(T_q)$는 정수이고 $log_2^ast m$은 $m<=T_q$인 최소 $q$다. 따라서 $log_2^ast D=h-1$이다. 중앙값을 찾다가 버린 양쪽 꼬리의 질량 중 큰 쪽을 써서 번호의 개수를 $D$로 줄인다.
]
#sub([A distribution on depths],[탐색 깊이의 분포])
#t[
Start at $I_0=[1,m]$. At each step bisect the current $[l,r]$ after $p=floor((l+r)/2)$, keeping the part containing the least $i$ with $x_i>=1/2$. Thus $x_p>=1/2$ takes us left, and otherwise right. Keep singletons unchanged. Write $I_j=[l_j,r_j]$ for the interval after $j$ steps and put
][
$I_0=[1,m]$에서 시작한다. 각 구간 $[l,r]$을 $p=floor((l+r)/2)$ 바로 뒤에서 나눈다. $x_i>=1/2$인 최소 $i$가 들어 있는 쪽을 택한다. 즉 $x_p>=1/2$이면 왼쪽, 아니면 오른쪽이다. 한 점만 남으면 그대로 둔다. $j$번 진행한 구간을 $I_j=[l_j,r_j]$라 하고 다음 값을 정한다.
]
$ L_j=x_(l_j-1), quad U_j=1-x_(r_j), quad t_j=max(L_j,U_j). $
#t[
All three are nondecreasing in $j$. Use $z_D (x)=1$ and the cumulative values
][
세 값 모두 $j$가 커질 때 감소하지 않는다. $z_D (x)=1$로 두고 나머지 누적값을 다음처럼 정한다.
]
$ z_j (x)=clip((t_j-a)/(1/2-2a)) quad (0<=j<D), quad clip(s)=min(1,max(0,s)). $
#t[
In particular $z_0 (x)=0$. If $epsilon=norm(x-y)_infinity$, then
][
특히 $z_0 (x)=0$이다. $epsilon=norm(x-y)_infinity$로 놓으면
]
$ norm(z(x)-z(y))_infinity <= epsilon/(1/2-2a). quad (9) $
#t[
While the intervals agree, their endpoints give the estimate. Suppose they differ for the first time at step $i$. The two cumulative values at that split straddle $1/2$ with discrepancy at most $epsilon$. For the left choice the discarded mass to the right is at least $1/2-epsilon$, and the same holds for the left mass of the right choice.
][
구간이 일치하는 동안에는 양 끝점이 같으므로 성립한다. 단계 $i$에서 처음 구간이 달라진다고 하자. 분기점의 두 누적값은 $1/2$를 사이에 두고 차이가 $epsilon$ 이하다. 왼쪽을 고른 쪽은 오른쪽에 버린 질량이 $1/2-epsilon$ 이상이다. 오른쪽을 고른 쪽은 왼쪽에 버린 질량이 그만큼 크다.
]

#t[
Hence both values of $t_i$ are at least $1/2-epsilon$. At every subsequent depth both clipped profiles stay between $1-epsilon/(1/2-2a)$ and one. This proves (9), including after the searches separate.
][
따라서 두 입력에서 모두 $t_i>=1/2-epsilon$이다. 이 단계부터 두 누적값은 $1-epsilon/(1/2-2a)$와 1 사이에 남는다. 탐색이 갈라진 뒤에도 (9)가 성립한다.
]

#sub([Returning from the recursion],[원래 구간으로 복귀])
#t[
Apply the map recursively to $z(x)$, obtaining $j in [D]$. A label in the interval between its first and last positive increments satisfies $z_(j-1) (x)<1$ and $z_j (x)>0$, even if that label itself has zero mass. Thus
][
$z(x)$에 함수를 재귀적으로 적용해 $j in [D]$를 얻는다. 처음과 마지막 양의 증가량 사이에 있는 번호는 그 자체의 질량이 0이어도 $z_(j-1) (x)<1$이고 $z_j (x)>0$이다. 따라서
]
$ t_(j-1)<1/2-a, quad j<D ==> t_j>a. quad (10) $
#t[
Take $[l,r]=I_(j-1)$. If $l=r$ return $l$. Otherwise use the split $p=floor((l+r)/2)$ with the following rule. Use fresh random variables shared across inputs and independent of the recursion.
][
$[l,r]=I_(j-1)$로 두고 $l=r$이면 $l$을 반환한다. 그렇지 않으면 분기점 $p=floor((l+r)/2)$에서 다음 규칙을 쓴다. 모든 입력에서 같은 새 난수를 쓰며 재귀 단계와는 독립이다.
]
#pagebreak()
#sub([Choosing a label in the original interval],[원래 구간의 번호 선택])
#t[
If $j=D$, only two labels remain after excluding the singleton case. With a shared uniform number in $(0,1)$ return $p$ with probability $x_p$ and $p+1$ otherwise. The interval contains the median. A positive left probability certifies support at or before $p$, and a positive right probability certifies support after $p$. Thus either possible answer lies in $[l_x,r_x]$.
][
$j=D$이고 한 점만 남은 경우를 제외하면 번호가 두 개 남는다. 공통 균등 난수를 $(0,1)$에서 뽑아 확률 $x_p$로 $p$를, 나머지 경우에는 $p+1$을 택한다. 이 구간은 중앙값을 포함한다. 왼쪽을 고를 확률이 양수이면 $p$ 이하에 질량이 있다. 오른쪽을 고를 확률이 양수이면 $p$보다 큰 곳에 질량이 있다. 두 경우 모두 출력이 $[l_x,r_x]$에 속한다.
]

#t[
If $j<D$, draw $theta$ uniformly in $(0,a)$. Return $l$ if $L_(j-1)>=theta$, otherwise $r$ if $U_(j-1)>=theta$, and otherwise $p$. An endpoint choice has support beyond that endpoint on its side, as well as a median in the interval. In the last case both previous tails are smaller than $a$, but the new maximum exceeds $a$ by (10). For a move right this gives $a<x_p<1/2$. For a move left we have $x_p>=1/2$ and $1-x_p>a$. In both cases there is support on both sides of the split.
][
$j<D$이면 $(0,a)$에서 $theta$를 균등하게 뽑는다. $L_(j-1)>=theta$이면 $l$을, 이 조건은 안 맞고 $U_(j-1)>=theta$이면 $r$을 택한다. 둘 다 아니면 $p$를 택한다. 끝점을 택하면 그 끝점 너머에 질량이 있고 구간 안에 중앙값이 있다. 마지막 경우에는 기존 양쪽 꼬리가 모두 $a$보다 작지만 (10)에 따라 새 최댓값은 $a$를 넘는다. 오른쪽으로 가면 $a<x_p<1/2$이고 왼쪽으로 가면 $x_p>=1/2$, $1-x_p>a$이다. 두 경우 모두 분기점 양쪽에 질량이 있다.
]
#sub([The leading factor two],[매 단계에서 곱하는 계수])
#t[
If $epsilon<a$ and both recursive calls return $j$, the intervals at depth $j-1$ must agree. Earlier divergence would force $t_(j-1)>=1/2-epsilon$, contradicting (10). Conditional on this common choice the probability of disagreement is at most $2epsilon/a$ by the two comparisons with $theta$ or the single uniform test. For $epsilon>=a$ the bound is automatic.
][
$epsilon<a$이고 두 재귀 호출이 같은 $j$를 주면 깊이 $j-1$의 두 구간은 일치한다. 이미 갈라졌다면 $t_(j-1)>=1/2-epsilon$이므로 (10)에 모순이다. 두 호출이 이 $j$를 반환했다는 조건에서 결과가 다를 확률은 $theta$를 이용한 두 비교 또는 한 번의 균등 난수 비교에 따라 $2epsilon/a$ 이하다. $epsilon>=a$이면 이 상한은 자명하다.
]

#t[
By (9) we may bound the full probability by $C_h epsilon$, with $C_0=C_1=1$ and
][
(9)에 따라 전체 확률을 $C_h epsilon$으로 제한할 수 있다. $C_0=C_1=1$로 두고
]
$ C_h = (2C_(h-1))/(1-1/(4h^2)) + 32h^2 quad (h>=2). $
#t[
Divide by $2^h$. The product of $1/(1-1/(4h^2))$ converges since $sum h^(-2)<infinity$, and $sum h^2 / 2^h$ converges too. Thus $C_h=O(2^h)$, proving Lemma 4.
][
양변을 $2^h$로 나눈다. $sum h^(-2)<infinity$이므로 $1/(1-1/(4h^2))$의 곱은 수렴한다. $sum h^2 / 2^h$도 수렴한다. 따라서 $C_h=O(2^h)$이고 보조정리 4가 성립한다.
]
#sub([Applying the map to skew multicut],[스큐 다중 절단에 적용])
#t[
For feasible lengths take $m=k+1$, endpoints zero and one, and
][
길이 조건을 만족할 때 $m=k+1$로 놓는다. 처음과 마지막 누적값은 각각 0과 1로 두고
]
$ x_j (v)=min(1,dist(\{s_j,dots,s_k\},v)) quad (1<=j<=k). $
#t[
Across an edge the maximum discrepancy is at most its length. Since $x_i (s_i)=0$ and $x_j (t_j)=1$, the outputs are respectively at least $i+1$ and at most $j$. Cut edges with unequal outputs. Every demand is separated. Taking expectations in (8) gives the upper bound since $log_2^ast (k+1)<=log_2^ast k+1$.
][
간선 양 끝에서 누적값의 차이는 길이 이하다. $x_i (s_i)=0$, $x_j (t_j)=1$이므로 출력은 각각 $i+1$ 이상, $j$ 이하다. 출력이 다른 간선을 끊으면 지정한 모든 쌍이 분리된다. $log_2^ast (k+1)<=log_2^ast k+1$이므로 (8)을 비용에 적용하면 상한을 얻는다.
]

#sub([Deterministic evaluation],[난수 없이 절단 구하기])
#t[
For rational inputs one can also attain this LP bound deterministically. Use a single independent uniform $U$ per recursion level, taking $theta=a U$ when needed. All transformed profiles are fixed before any draws. At a level, partition $(0,1)$ at the comparison thresholds for all vertices and all possible returned depths. Replace each open interval by its midpoint with probability its length.
][
입력이 유리수이면 이 상한도 결정론적으로 달성할 수 있다. 재귀 단계마다 독립인 균등 난수 $U$ 하나만 쓰고 필요할 때 $theta=a U$로 둔다. 변환된 누적분포는 난수를 뽑기 전에 모두 정해진다. 각 단계에서 모든 정점과 가능한 반환 깊이에 대한 비교 기준으로 $(0,1)$을 나눈다. 각 열린 구간의 길이를 확률로 삼아 중점으로 대체한다.
]

#t[
For any edge propagate the joint distribution of its two labels from the innermost level out, applying each possible midpoint to both endpoints. This works also with some draws fixed. Fix one draw at a time without increasing the conditional expected cost. There are polynomially many thresholds and label pairs. Thresholds have polynomial bit length by (9)'s construction, and the product of the denominators of all interval probabilities is a common denominator for all propagated probabilities. Thus this algorithm takes polynomial time.
][
간선마다 가장 안쪽부터 두 번호의 결합분포를 계산한다. 각 중점을 양 끝에 함께 적용한다. 일부 난숫값을 미리 고정해도 계산할 수 있다. 비용의 조건부 기댓값이 늘지 않는 값으로 하나씩 고정한다. 비교 기준과 번호 쌍의 수는 다항식 이하다. (9)의 분포 변환에 따라 비교 기준의 비트 수도 다항식 이하다. 구간 확률들의 분모를 모두 곱하면 계산할 확률들의 공통분모가 되므로 시간도 다항식 이하다.
]

#pagebreak()
#sec(8,[An undirected obstruction by prefix encoding],[접두사 부호화로 얻는 무향 하한])
#t[
Call two multisets of the same size _adjacent_ if their counts in each initial segment differ by at most one. We adapt Algorithm 6 of Cohen, Lyu, Nelson, Sarlós and Stemmer #link(<clnss>)[[5, §4.3]], which builds on Bun, Nissim, Stemmer and Vadhan #link(<bns>)[[6]]. We use the same random strings to encode two inputs. Their possible outputs will be tested for equality.
][
크기가 같은 두 중복집합에서 모든 초기 구간에 들어 있는 원소 수가 1 이하로 차이 나면 두 집합이 _인접한다_고 하자. Bun, Nissim, Stemmer, Vadhan #link(<bns>)[[6]]의 연구를 발전시킨 Cohen, Lyu, Nelson, Sarlós, Stemmer의 알고리즘 6 #link(<clnss>)[[5, 4.3절]]을 응용한다. 두 입력을 같은 무작위 문자열로 부호화한 뒤 두 출력이 같은지 비교한다.
]
#sub([One pair of adjacent multisets],[인접한 중복집합 한 쌍])
#t[
Start with $X_0=\{1,2\}$. For $i>=1$ let $B_i=2^(i+5)$ and let $X_i$ be all strings over $[B_i]$ with positions indexed by $X_(i-1)$ in order. Use lexicographic order on strings. Choose $z_i$ with independent uniform digits in $\{2,dots,B_i-1\}$, independently at each level.
][
$X_0=\{1,2\}$로 시작한다. $i>=1$에 대해 $B_i=2^(i+5)$로 두고 $X_(i-1)$의 각 원소에 순서대로 한 자리씩 대응시킨다. 각 자리에 $[B_i]$의 숫자가 들어가는 모든 문자열을 사전순으로 나열한 집합이 $X_i$다. 각 단계에서 문자열 $z_i$의 각 자리 숫자를 $\{2,dots,B_i-1\}$에서 균등하게 뽑는다. 모든 추출은 서로 독립이다.
]

#t[
Encode $a in X_(i-1)$ by two strings. Both match $z_i$ through position $a$ inclusive. Fill all later positions with ones for the low string and with $B_i$ for the high string. At the last position this gives two copies of $z_i$. From $U_0=\{1\}$ and $V_0=\{2\}$, encode every occurrence on both sides this way at each level, obtaining $U_i,V_i$ of size $2^i$.
][
$a in X_(i-1)$를 문자열 두 개로 바꾼다. 둘 다 $a$ 자리까지 $z_i$와 같게 둔다. 그 뒤를 작은 문자열에서는 모두 1로, 큰 문자열에서는 모두 $B_i$로 채운다. $a$가 마지막 자리라면 둘 다 $z_i$이다. $U_0=\{1\}$, $V_0=\{2\}$에서 시작해 매 단계 양쪽의 모든 원소를 중복 횟수만큼 바꾼다. 그러면 크기 $2^i$인 $U_i,V_i$를 얻는다.
]

#t[
They remain adjacent. Below $z_i$, an initial segment counts low encodings from an old initial segment. At or above $z_i$, count the entries strictly above the threshold instead. They are high encodings from an old initial segment, since the high strings run in reverse order. The two total sizes agree, proving the claim by induction including ties.
][
인접성은 유지된다. 기준값이 $z_i$보다 작으면 그 이하인 항의 수는 이전 단계의 어떤 초기 구간에서 온 작은 문자열의 수다. 기준값이 $z_i$ 이상이면 기준값을 초과한 항을 센다. 큰 문자열은 순서가 뒤집히므로 이 역시 이전 단계의 어떤 초기 구간에서 온 개수다. 양쪽의 전체 크기가 같으므로 동률을 포함해 귀납적으로 성립한다.
]
#thm(t[Lemma 5][보조정리 5],t[
Fix $h>=1$. Let $F$ be any deterministic choice of an element of $X_h$ between the two extremes of its input multiset, inclusive. Then
][
$h>=1$을 고정하자. $F$가 입력 중복집합의 최솟값 이상 최댓값 이하인 $X_h$의 원소 하나를 결정론적으로 고르는 함수이면
] + [
$ PP[F(U_h)!=F(V_h)] >= 1/2. quad (11) $
])
#sub([Decoding in reverse order],[역순 복원])
#t[
Decode both outputs with $z_h,dots,z_1$. At level $i$ take the last position of the longest common prefix with $z_i$, using a fixed default for an empty prefix. For one of the two chains let $a,b$ be its extreme entries at level $i-1$. If the current value is between the extremes at level $i$, it matches through $a$ by lexicographic order. A decoding error at this step requires a match beyond $b$.
][
$z_h,dots,z_1$로 두 출력을 복원한다. 단계 $i$에서는 $z_i$와 처음부터 일치하는 가장 긴 접두사의 마지막 위치를 택한다. 접두사가 비면 미리 정한 값을 쓴다. 한쪽에서 단계 $i-1$의 양 끝값을 $a,b$라 하자. 현재 값이 단계 $i$의 양 끝값 사이에 있으면 사전순의 정의에 따라 $a$까지 일치한다. 이 단계에서 복원이 틀리려면 $b$ 다음 자리까지 일치해야 한다.
]

#t[
When $b$ is last this is impossible. Otherwise condition on earlier strings, the prefix of $z_i$ through $b$, and all later strings. This chain used no more of $z_i$, so both its current value and the event of lying between its extremes are fixed. We condition on no information from the other chain's output.
][
$b$가 마지막이면 그럴 수 없다. 아니면 이전 문자열들, $z_i$의 $b$까지의 접두사, 이후 문자열들을 고정한다. 이쪽에서는 $z_i$를 그 뒤로 쓰지 않았으므로 현재 값과 그 값이 양 끝값 사이에 있는지가 결정된다. 다른 쪽의 출력에 대한 정보는 조건에 넣지 않는다.
]

#t[
The probability of matching the independent digit at the successor of $b$ is at most $1/(B_i-2)$. A union bound over both chains shows that both outputs decode inside their intervals at every step, and finally to 1 and 2 respectively, except with probability at most
][
$b$의 다음 자리에서 독립인 숫자와 맞을 확률은 $1/(B_i-2)$ 이하다. 두 쪽에 합집합 상한을 적용한다. 모든 단계에서 양 끝값 사이에 머물러 마지막에 각각 1과 2를 얻는 데 실패할 확률은 다음 값 이하다.
]
$ 2 sum_(i>=1) 1/(B_i-2) < 1/2. $
#t[
Equal outputs would decode identically. This proves (11).
][
같은 출력은 같은 값으로 복원되므로 (11)이 성립한다.
]
#pagebreak()
#sub([From intervals to demands],[구간과 분리 조건])
#t[
Make a vertex for each distinct multiset in the support of either $U_h$ or $V_h$. Give each possible unordered pair of distinct vertices edge cost equal to its probability as the sampled pair. Ignore zero probabilities and loops. Use length $2^(-h)$ on these edges. Give each vertex the closed interval between its extreme entries.
][
$U_h,V_h$ 중 어느 쪽에서든 나올 수 있는 서로 다른 중복집합마다 정점을 만든다. 서로 다른 정점 쌍이 뽑힐 확률을 순서 없이 합쳐 무향 간선 비용으로 쓴다. 확률이 0인 쌍과 자기 고리는 뺀다. 이 간선들의 길이는 $2^(-h)$이다. 각 정점에는 양 끝값 사이의 닫힌 구간을 대응시킨다.
]

#t[
Vertices with disjoint intervals are at distance at least one. At the upper endpoint of the earlier interval the two counts differ by $2^h$, while an edge changes a count by at most one. Conversely, every cut separating such vertices costs at least $1/2$. Within a remaining component the intervals meet pairwise, so the largest left endpoint lies in all of them. Choose it as a common output. A disagreement in (11) requires the sampled edge to be cut.
][
두 구간이 겹치지 않으면 정점 사이의 거리가 1 이상이다. 앞 구간의 오른쪽 끝 이하인 항의 수는 두 정점에서 $2^h$만큼 다르다. 간선 하나로 바뀌는 수는 1 이하다. 한편 이런 정점들을 모두 분리하는 절단의 비용은 $1/2$ 이상이다. 남은 각 연결요소에서 구간이 둘씩 만나므로 왼쪽 끝점 중 가장 큰 값이 모든 구간에 속한다. 그 값을 공통 출력으로 고른다. (11)에서 출력이 다르려면 뽑힌 간선이 잘려야 한다.
]

#t[
Use the endpoint construction of Lupini #link(<lupini>)[[4]]. With $M$ vertices, order all $2M$ endpoint occurrences by value, placing left endpoints before right endpoints at ties. Add $2M$ fresh terminal pairs. At the position $i$ of a left endpoint attach $s_i$ by a single edge to its vertex and leave $t_i$ isolated. At a right endpoint attach $t_i$ and leave $s_i$ isolated. Use cost one and length zero.
][
Lupini #link(<lupini>)[[4]]의 끝점 구성을 쓴다. 정점이 $M$개이면 끝점 $2M$개를 값 순서로 놓는다. 값이 같으면 왼쪽 끝점을 오른쪽 끝점 앞에 둔다. 단말쌍 $2M$개를 새로 만든다. 위치 $i$가 왼쪽 끝점이면 해당 정점에 $s_i$를 간선 하나로 연결하고 $t_i$는 고립시킨다. 오른쪽 끝점이면 $t_i$를 연결하고 $s_i$를 고립시킨다. 비용은 1, 길이는 0이다.
]

#t[
Among the attached leaves the demands are exactly those with a left endpoint strictly beyond a right endpoint. These realize all disjoint interval pairs. Thus $LP<=2^(-h)$ while $OPT>=1/2$, since cutting any leaf edge already costs one. As before $LP>0$. All costs are rational.
][
연결한 단말끼리는 왼쪽 끝값이 다른 오른쪽 끝값보다 엄격히 클 때에만 분리해야 한다. 이는 겹치지 않는 모든 구간 쌍에 해당한다. 따라서 $LP<=2^(-h)$이다. 단말에 붙인 간선을 하나라도 자르면 비용이 1이므로 $OPT>=1/2$이다. 앞에서처럼 $LP>0$이다. 모든 비용은 유리수다.
]
#sub([The height of the tower],[지수 탑의 높이])
#t[
Write $N_i=abs(X_i)$. There are at most $product_(i=1)^h N_i$ choices of all strings. Thus
][
$N_i=abs(X_i)$라 하자. 모든 문자열을 고르는 경우의 수가 $product_(i=1)^h N_i$ 이하여서
]
$ N_0=2, quad N_i=2^((i+5) N_(i-1)), quad M<=2 product_(i=1)^h N_i <= 2N_h^2. $
#t[
The last inequality uses $N_(i+1)>=N_i^2$. With the towers of Section 7 we have $N_i<=sqrt(T_(i+4))$ by induction. The base case is immediate. For the step use $sqrt(T_(i+3))>=2(i+5)$ for $i>=1$, true at one and preserved by at least doubling the left side. Then
][
마지막 부등식은 $N_(i+1)>=N_i^2$에서 나온다. 7절의 지수 탑을 쓰면 귀납법으로 $N_i<=sqrt(T_(i+4))$이다. 처음에는 자명하다. 귀납 단계에는 $i>=1$일 때 $sqrt(T_(i+3))>=2(i+5)$를 쓴다. $i=1$에서 성립하고 왼쪽이 매번 적어도 두 배가 되므로 계속 성립한다. 따라서
]
$ (i+5) N_(i-1) <= T_(i+3)/2, quad 2M<=4T_(h+4)<=T_(h+5). $
#t[
For sufficiently large $k$ set $h=log_2^ast k-6$, so $T_(h+5)<k$. Pad with isolated pairs up to $k$. The ratio is at least $2^(h-1)=2^(log_2^ast k-7)$. Section 4 gives the unit-cost version. This finishes the undirected case of Theorem 1.
][
충분히 큰 $k$에서 $h=log_2^ast k-6$으로 두면 $T_(h+5)<k$다. 고립 단말쌍을 더해 $k$쌍으로 만든다. 비율은 $2^(h-1)=2^(log_2^ast k-7)$ 이상이다. 4절의 변환으로 단위 비용인 경우도 얻는다. 정리 1의 무향 부분이 증명됐다.
]

#sub([The cost of interval selection],[구간에서 한 점을 고르는 비용])
#t[
The coefficient in (8) is also sharp on its own. Use $h=log_2^ast m-6$ for large $m$ and identify $X_h$ with the first $N_h<=m$ labels. The empirical profiles of $U_h,V_h$ differ by at most $2^(-h)$ in maximum norm by adjacency. Fixing the map's randomness gives a selector on the finite family of possible multisets, so (11) applies. Average over the map to find a pair with disagreement probability at least $1/2$. The coefficient is therefore at least $2^(h-1)$.
][
(8)의 계수 자체도 이 차수가 필요하다. 큰 $m$에 대해 $h=log_2^ast m-6$으로 두고 $X_h$를 처음 $N_h<=m$개 번호와 대응시킨다. 인접성에 따라 $U_h,V_h$의 경험 누적분포는 최댓값 노름에서 $2^(-h)$ 이하로 차이 난다. 함수의 난수를 고정하면 가능한 유한개의 중복집합 위에 선택 함수가 생기므로 (11)을 쓸 수 있다. 난수에 대해 평균을 내면 불일치 확률이 $1/2$ 이상인 쌍이 있다. 따라서 계수는 $2^(h-1)$ 이상이다.
]

#t[
This uses only the requirement that the answer lie between the extremes. If the map also obeys (1) and returns $i$ almost surely on each step at $i$, comparing each fixed profile with the steps at its two extremes forces this interval requirement almost surely. Section 6 shows the additional cost of monotonicity.
][
여기서는 출력이 양 끝값 사이에 있어야 한다는 조건만 썼다. 함수가 (1)을 만족하고 $i$에 질량이 모이면 확률 1로 $i$를 반환한다고 하자. 고정한 입력을 양 끝에 각각 질량을 모은 두 분포와 비교하면 확률 1로 같은 조건이 강제된다. 6절에서 본 것처럼 단조성을 지키는 데는 더 큰 비용이 든다.
]

#pagebreak()
#sec(9,[Reduction to acyclic supply graphs],[비순환 그래프로의 환원])
#thm(t[Lemma 6][보조정리 6],t[
Fix any nonempty demand pattern from $k$ sources to a disjoint set of sinks. Its directed distance-LP gap is unchanged when the supply graph must be layered, with all arcs going to the next layer, sources in the first layer and sinks in the last. An approximation ratio depending only on the demand pattern transfers to general graphs up to any fixed factor $1+delta>1$.
][
$k$개 출발점에서 이들과 겹치지 않는 도착점들로 가는 비어 있지 않은 분리 조건을 고정한다. 모든 간선이 바로 다음 층으로 가고 출발점이 첫 층에, 도착점이 마지막 층에 있게 제한해도 거리 선형계획의 격차는 같다. 근사비가 분리 조건에만 의존하면 그 값에 임의로 고정한 $1+delta>1$을 곱한 근사비를 일반 유향 그래프에서도 얻는다.
])
#t[
Let the input have $n$ vertices, total cost $W$, cut optimum $M$ and LP optimum $P$. Remove loops. For an integer $L>n k$ copy the vertices into layers $0,dots,L$. For $0<=j<L$ copy every arc $v w$ from $v$ in layer $j$ to $w$ in layer $j+1$ at the same cost. Also join each vertex to its own next copy by a waiting arc of cost $L(W+1)$. Use only the specified first and last copies as terminals.
][
입력의 정점 수를 $n$, 비용의 합을 $W$, 최소 절단 비용을 $M$, 선형계획의 최적값을 $P$라 하자. 자기 고리는 뺀다. 정수 $L>n k$를 정하고 정점을 $0,dots,L$층에 복사한다. $0<=j<L$에서 간선 $v w$를 $j$층의 $v$에서 $j+1$층의 $w$로 비용 그대로 복사한다. 각 정점에서 바로 다음 층의 같은 정점으로 비용 $L(W+1)$인 대기 간선도 넣는다. 단말은 지정한 첫 층과 마지막 층의 복사본만 쓴다.
]

#t[
Repeating a cut or a length assignment on every transition gives optima $M'<=L M$, $P'<=L P$. Give waits length zero. A demanded path projects to a demanded walk. Conversely, given a cut of cost $Z$ in the layered graph, we find an original cut of cost at most $Z/(L-n k)$. If a waiting arc was cut, take all original arcs. Otherwise record at each copy the set of sources reaching it. The sets at each vertex increase by inclusion. At least $L-n k$ transitions have no change at any vertex.
][
모든 층 사이에 같은 절단이나 길이 배정을 반복하면 새 최적값은 $M'<=L M$, $P'<=L P$이다. 대기 간선의 길이는 0으로 둔다. 대기 단계를 빼면 원래 그래프의 지정한 단말쌍을 잇는 보행이 된다. 반대로 새 그래프에서 비용 $Z$인 절단이 주어지면 비용이 $Z/(L-n k)$ 이하인 원래 절단을 찾을 수 있다. 대기 간선이 잘렸으면 원래 간선을 모두 자른다. 아니면 각 복사본에 도달한 출발점 집합을 기록한다. 정점마다 이 집합은 포함 관계로 증가한다. 모든 정점의 집합이 그대로인 전이가 $L-n k$개 이상이다.
]

#t[
On any such transition the deleted arc copies project to a valid cut. Indeed each surviving arc respects inclusion from tail to head on the common layer. Each source records itself and no sink records a forbidden source, by waiting. Use the cheapest such transition. We have
][
그중 어느 전이에서든 잘린 간선을 원래 그래프에서 지우면 올바른 절단이다. 남은 간선을 따라 출발점 집합이 포함 관계를 지키기 때문이다. 대기할 수 있으므로 각 출발점은 자신을 기록하고 어느 도착점도 금지된 출발점을 기록하지 않는다. 이런 전이 중 비용이 가장 작은 것을 택한다. 그러면
]
$ (L-n k) M<=M'<=L M, quad P'<=L P. $
#t[
Positive $P$ gives positive $P'$ since $M'>0$ leaves a demanded path even after deleting every zero-cost arc. Let $L$ grow for equality of suprema. For approximation choose $L$ polynomial with $L/(L-n k)<=1+delta$. The construction has polynomial bit complexity for rational input.
][
$P>0$이면 $M'>0$이다. 비용이 0인 간선을 모두 지워도 지정한 경로가 남으므로 $P'>0$이다. $L$을 한없이 늘리면 두 격차가 같다. 근사비를 얻을 때는 $L/(L-n k)<=1+delta$인 다항 크기 $L$을 고른다. 유리수 입력에서 비트 연산량도 다항식 이하다.
]
#sub([The two ordered problems],[두 유향 문제])
#t[
Apply this with $L=2n k$ to Section 6's skew instance. We retain at least half its gap. Also set $u_(2i-1)=t_i$, $u_(2i)=s_i$. With no arcs into sources or out of sinks, linear cut on this list has exactly the same demanded paths. For an odd list append an isolated terminal in the last layer. Section 4 doubles the number of transitions for unit costs and preserves layering. This completes Theorem 1.
][
6절의 스큐 문제에 $L=2n k$로 적용하면 격차의 절반 이상이 남는다. $u_(2i-1)=t_i$, $u_(2i)=s_i$로 놓자. 출발점으로 들어오거나 도착점에서 나가는 간선이 없어서 선형 절단으로 바꿔도 끊어야 할 경로가 같다. 단말 수가 홀수이면 마지막 층에 고립 단말을 덧붙인다. 4절의 단위 비용 변환은 층 사이 전이 수를 두 배로 늘리면서 층 구조를 유지한다. 정리 1의 증명을 마친다.
]

#sub([A conditional consequence for approximation],[근사 알고리즘에 대한 조건부 하한])
#t[
Assume $"P" != "NP"$ and the Unique Games hardness statement #link(<ugt>)[[8]]. For each fixed $epsilon in (0,1/2)$, on some fixed alphabet it is NP-hard to distinguish maximum satisfaction fractions $>=1-epsilon$ and $<=epsilon$ for edge permutation constraints. By Chekuri and Madan #link(<cm>)[[2, Theorem 1.2]], each fixed pattern in Lemma 6 precludes polynomial-time approximation to any fixed factor at least one strictly below its gap.
][
$"P" != "NP"$와 다음 유일 게임 난이도 명제 #link(<ugt>)[[8]]를 가정한다. 임의로 고정한 $epsilon in (0,1/2)$에 대해 적당한 유한 기호 집합을 고정할 수 있다. 각 간선이 요구하는 순열 조건을 동시에 만족시킬 수 있는 최대 비율이 $1-epsilon$ 이상인 경우와 $epsilon$ 이하인 경우를 구별하는 문제는 NP 난해하다. Chekuri와 Madan #link(<cm>)[[2, 정리 1.2]]에 따르면 보조정리 6의 각 고정된 분리 조건에서 1 이상이고 격차보다 작은 고정 근사비는 다항 시간에 달성할 수 없다.
]

#t[
Thus neither directed problem on layered graphs of rational costs admits a deterministic polynomial-time $o(log log k)$-approximation. Fix $k$ so large that twice this ratio (at $2k$ for linear cut) is below the skew gap. Taking $L=2n k$ contradicts the fixed-pattern bound.
][
따라서 유리수 비용의 층 구조 그래프에서 두 유향 문제 모두 결정론적 다항 시간에 $o(log log k)$ 근사비를 얻을 수 없다. 이 비율의 두 배도 스큐 문제의 격차보다 작도록 큰 $k$를 고정한다. 선형 절단은 $2k$에서 비교한다. $L=2n k$로 환원하면 고정한 분리 조건의 하한에 모순이다.
]

#pagebreak()
#sec(10,[Unicast with a delay limit],[지연 시간이 제한된 일대일 통신])
#t[
Use the model of Chekuri, Kamath, Kannan and Viswanath #link(<ckkv>)[[1, §III]]. A finite directed network has distinct source $s$, sink $t$, finite nonnegative capacities and unit transit times. For integers $D,r>=1$ use layers $1,dots,r+D$, with vertex copies $v^([i])$. Copy each physical arc to each transition, keeping its capacity. Add uncuttable waiting arcs of unlimited capacity from each vertex to its next copy.
][
Chekuri, Kamath, Kannan, Viswanath #link(<ckkv>)[[1, III절]]의 모형을 쓴다. 유한 유향 통신망에 서로 다른 송신점 $s$와 수신점 $t$가 있다. 각 간선의 용량은 음이 아닌 유한한 값이고 통과 시간은 1이다. 정수 $D,r>=1$에 대해 $1,dots,r+D$층에 각 정점의 복사본 $v^([i])$를 둔다. 모든 간선을 잇따른 두 층 사이마다 같은 용량으로 복사한다. 정점마다 다음 층의 같은 정점으로 용량이 무한해 자를 수 없는 대기 간선을 둔다.
]

#t[
Let $F_r$ be the maximum total path flow for the $r$ pairs $s^([i]),t^([i+D])$, sharing all capacities, with freely chosen amounts. Let $C_r$ be their network coding sum capacity. Let $B_r$ be the minimum cut cost from $s^([i])$ to $t^([j+D])$ for all $1<=j<=i<=r$. Define
][
$r$개 단말쌍 $s^([i]),t^([i+D])$가 용량을 공유하고 각 쌍의 전송량을 자유롭게 정할 때 보낼 수 있는 흐름의 최대 합을 $F_r$, 망 부호화를 허용한 전송률 합의 상한값을 $C_r$라 하자. 모든 $1<=j<=i<=r$에 대해 $s^([i])$에서 $t^([j+D])$로 가는 경로를 끊는 최소 비용은 $B_r$이다. 다음처럼 정의한다.
]
$ F=limsup_(r arrow.r infinity) F_r/r, quad C=limsup_(r arrow.r infinity) C_r/r, quad B=inf_(r>=1) B_r/r. $
#thm(t[Theorem 7][정리 7],t[
For every network $F<=C<=B<=O(log log (D+3)) F$. For every sufficiently large $D$ some simple acyclic network with unit capacities satisfies $B>=c (log log D) F>0$ for an absolute $c>0$.
][
모든 통신망에서 $F<=C<=B<=O(log log (D+3)) F$이다. 충분히 큰 모든 $D$에서 용량이 모두 1인 단순 비순환 통신망 중 $B>=c (log log D) F>0$을 만족하는 예가 있다. $c>0$은 절대상수다.
])
#t[
The upper bound improves the logarithmic comparison in #link(<ckkv>)[[1, Theorem 1]]. The lower bound concerns the cuts. It leaves the worst possible coding gain $C/F$ undetermined.
][
상한은 #link(<ckkv>)[[1, 정리 1]]의 로그 인수를 줄인다. 하한의 대상은 절단으로 얻는 상한값이다. 부호화로 실제 얻는 이득 $C/F$의 최악 차수는 여기서 결정하지 못했다.
]
#sub([Repeating blocks],[시간 구간의 반복])
#t[
By routing and the generalized network sharing bound #link(<ckkv>)[[1, Theorem 2]], $F_r<=C_r<=B_r$. Repeat a cut for $q$ source times at every shift by a multiple of $q$. Restrict the last block to the available layers. This disconnects each source from its own destination and thus from each earlier one by waiting at $t$. So $B_r<=ceil(r/q) B_q$, proving $lim_(r arrow.r infinity) B_r/r=B$ and $F<=C<=B$.
][
경로 전송과 일반화된 망 공유 상한 #link(<ckkv>)[[1, 정리 2]]에 따라 $F_r<=C_r<=B_r$이다. 처음 $q$개 송신 시각에 대한 절단을 $q$의 배수만큼 옮겨 반복한다. 끝 구간은 사용할 수 있는 층만 남긴다. 각 송신점에서 짝인 수신점으로 갈 수 없으므로 $t$에서 대기할 수 있다는 점을 쓰면 앞선 수신점으로도 갈 수 없다. 따라서 $B_r<=ceil(r/q) B_q$이고 $lim_(r arrow.r infinity) B_r/r=B$, $F<=C<=B$이다.
]

#t[
The distance LP for $B_r$ has value $F_r$. Its dual packs paths for all the demands. A path to an earlier destination can wait until its own deadline, and all diagonal demands are present. Formally give each wait more capacity than the sum of finite capacities. An optimum cut avoids waits since all physical arcs can be cut. Every path needs a physical arc, so even the extended packing uses less than the assigned capacity on any wait.
][
$B_r$의 거리 선형계획 최적값은 $F_r$이다. 쌍대 문제는 분리 대상으로 지정한 모든 쌍에 흐름을 보낸다. 일찍 도착한 흐름은 자기 기한까지 기다리면 된다. 각 송신점과 짝인 수신점도 분리 대상에 포함된다. 엄밀히는 대기 간선마다 유한한 용량의 총합보다 큰 용량을 준다. 실제 간선만 모두 끊어도 되므로 최적 절단은 대기 간선을 피한다. 경로마다 실제 간선이 필요해 기다리는 구간을 늘려도 대기 간선 용량을 넘지 않는다.
]

#t[
Theorem 1 gives $B_r<=O(log log (r+3)) F_r$. Repeating a routing in disjoint blocks of $r+D$ layers gives $F>=F_r/(r+D)$. Take $r=D$ to conclude.
][
정리 1에 따라 $B_r<=O(log log (r+3)) F_r$이다. 겹치지 않는 $r+D$개 층마다 같은 전송을 반복하면 $F>=F_r/(r+D)$이다. $r=D$로 두면 상한이 나온다.
]

#sub([Selecting the core graph],[통신망의 중심 그래프])
#t[
For the lower bound take $k=floor(exp((ln D)^(1/3)))$. Use the linear cut example $H$ from Section 9 on $k$ terminals, scaling costs to positive integers. Write $M,P$ for its cut and LP optima. Then $M/P=Omega(log log k)$ and $P>0$. Its vertex count $n$ is at most $k^(O(log log k))$ because layering increased the size from Section 6 only polynomially, before any unit-cost conversion. Set
][
하한에는 $k=floor(exp((ln D)^(1/3)))$로 놓고 9절에서 만든 단말 $k$개인 선형 절단 그래프 $H$를 쓴다. 비용을 양의 정수로 확대한다. 최소 절단 비용과 선형계획의 최적값을 각각 $M,P$라 하면 $M/P=Omega(log log k)$이고 $P>0$이다. 단위 비용 변환 전에는 층을 도입해도 6절 크기의 다항식 이하이므로 정점 수 $n$은 $k^(O(log log k))$ 이하다. 다음 값을 정한다.
]
$ Q=4n k, quad R=8Q, quad L=(k+1)R. $
#t[
For large $D$ we have $2L<=D$, since $ln n=O(ln k ln ln k)=o(ln D)$.
][
$ln n=O(ln k ln ln k)=o(ln D)$이므로 $D$가 충분히 크면 $2L<=D$이다.
]
#pagebreak()
#sub([A physical network with unit capacities],[모든 용량이 1인 통신망])
#t[
Retain the $n$ core vertices. Replace each arc of cost $p$ in $H$ by $p$ private directed paths of two arcs each. From a new $s$ to each $u_i$ and from each $u_i$ to a new $t$ use $Q M$ private paths in each bundle, with respective arc counts
][
중심 그래프 $H$의 정점 $n$개를 둔다. 비용 $p$인 간선마다 간선 두 개짜리 경로 $p$개를 넣는다. 새 송신점 $s$에서 각 $u_i$로, 각 $u_i$에서 새 수신점 $t$로 경로를 각각 $Q M$개씩 넣는다. 앞쪽과 뒤쪽 경로의 간선 수를 각각 다음과 같이 둔다.
]
$ a_i=L-i R, quad b_i=D-a_i+R/2. $
#t[
All interiors are fresh and disjoint. Both counts are at least two and less than $D$. Give every arc capacity one. The network is simple and acyclic. A route taking at most $D$ steps enters the core at $u_i$ and leaves at $u_j$ with $i>j$, since
][
모든 경로의 내부 정점은 새로 만들고 서로 겹치지 않게 한다. 두 간선 수는 모두 2 이상 $D$ 미만이다. 모든 간선에 용량 1을 준다. 이 통신망은 단순 비순환 그래프다. $D$번 이하의 이동으로 $u_i$를 거쳐 중심에 들어갔다가 $u_j$로 나오면 $i>j$여야 한다. 실제로
]
$ a_i+b_j=D+(j-i)R+R/2. $
#t[
We have $F=P$. Assign each optimal LP length to the first step of every corresponding two-step path and zero elsewhere. The cost is $P$ per transition and every diagonal path has length at least one. Thus $F_r<=(r+D)P$. Conversely pack $P$ units on simple paths for the linear demands in $H$ by duality. Each extended route needs at most $D-R/2+2(n-1)<D$ steps. Split each flow uniformly over the choices within every bundle. Static load is at most one per arc by the core capacities and $P<=M$ on the outer paths.
][
$F=P$임을 보이자. 최적 길이를 해당하는 두 간선짜리 경로마다 첫 간선에 주고 나머지는 0으로 둔다. 전이당 비용은 $P$이고 짝인 단말 사이의 모든 경로는 길이가 1 이상이다. 따라서 $F_r<=(r+D)P$이다. 역으로 쌍대성에 따라 $H$의 선형 절단에서 지정한 쌍에 단순 경로로 합계 $P$를 보낸다. 양 끝을 연장한 각 경로의 이동 횟수는 $D-R/2+2(n-1)<D$이다. 경로 묶음 안에서 흐름을 균등하게 나눈다. 중심에서는 용량 조건으로, 바깥에서는 $P<=M$으로 각 간선의 부하가 1 이하다.
]

#t[
Send the same routing at every source time, waiting only at $t$ until due. Each route uses an arc at most once at a fixed offset, so the load on any time copy is at most its static load. Thus $F_r>=r P$.
][
각 송신 시각마다 같은 흐름을 보낸다. 기한까지 기다리는 곳은 $t$뿐이다. 각 경로는 출발 후 고정된 시점에 한 간선을 최대 한 번 쓴다. 복사본의 부하는 한 번 전송할 때의 부하 이하다. 따라서 $F_r>=r P$이다.
]
#sub([Stable labels in a block of times],[번호가 유지되는 시점])
#t[
For $r>D$ fix a minimum cut for $B_r$. Group times $D+1,dots,r$ in consecutive full blocks of $Q$, discarding the remainder. A block is good if for every $i$ and time $w$ in it some input path arriving at $u_i$ at $w$ and some output path departing there at $w$ are intact, with no waiting. Both fit in the layers. Each other block loses at least one arc on each of $Q M$ such paths for one requirement. Charge these losses separately. Physical arc and layer identify the path, its position and hence the arrival or departure time, which fixes the block.
][
$r>D$에서 $B_r$를 달성하는 절단을 고정한다. 시각 $D+1,dots,r$을 $Q$개씩 연속해서 묶고 남은 시각은 뺀다. 묶음 안의 모든 $w$와 모든 $i$에서 대기 없이 $w$에 $u_i$로 들어오는 경로와 나가는 경로가 하나씩 온전히 남으면 그 묶음을 양호하다고 하자. 두 경로 모두 층 범위 안에 있다. 다른 묶음은 어느 한 조건에 필요한 $Q M$개 경로에서 각각 간선을 하나 이상 잃는다. 실제 간선과 층이 경로, 경로 안의 위치, 도착 또는 출발 시각을 정하므로 이 비용은 묶음마다 따로 셀 수 있다.
]

#t[
In a good block starting at $T$ let $q_v (w)$ be the latest source time in $[r]$ reaching core vertex $v$ at $w$, or zero if none. Waiting makes this nondecreasing in $w$. The intact paths and the cut imply
][
$T$부터 시작하는 양호한 묶음에서 시각 $w$의 중심 정점 $v$에 도달한 $[r]$의 가장 늦은 송신 시각을 $q_v (w)$라 하자. 없으면 0이다. 대기할 수 있어 $w$에 따라 감소하지 않는다. 남은 경로와 절단 조건에 의해
]
$ w-a_i <= q_(u_i) (w) < w+b_i-D=w-a_i+R/2. $
#t[
Both outer time indices $w-a_i$ and $w+b_i-D$ lie in $[r]$. Reaching the upper bound would connect a forbidden pair.
][
두 시각 $w-a_i$와 $w+b_i-D$ 모두 $[r]$ 안이다. 위쪽 경계에 도달하면 분리할 쌍이 연결된다.
]

#t[Coarsen the labels in the entire block by][이 묶음 전체에서 각 정점의 번호를 다음과 같이 정한다.]
$ c_v (w)=max(1,min(k,floor((q_v (w)-T+L)/R))). $
#t[
Then $c_(u_i) (w)=i$ throughout since $Q<R/2$. At most $n(k-1)$ consecutive transitions change any label. Hence at least $Q-2-2n(k-1)>=Q/2$ pairs $(w,w+2)$ in this block keep all labels unchanged.
][
$Q<R/2$이므로 항상 $c_(u_i) (w)=i$이다. 연속한 두 시각에서 번호가 하나라도 바뀌는 전이는 $n(k-1)$개 이하다. 따라서 이 묶음에서 모든 번호가 그대로인 $(w,w+2)$쌍이 $Q-2-2n(k-1)>=Q/2$개 이상이다.
]
#pagebreak()
#t[
For each such pair every arc of $H$ with decreasing labels loses all its two-step paths starting at $w$, as an intact path propagates reachability. The decreasing arcs cut all linear demands, costing at least $M$. A deleted arc copy identifies its position in the path and thus $w$, even for overlapping time pairs. These charges are separate from the outer paths. It follows that
][
해당 시각 쌍에서 $H$의 번호가 낮아지는 간선은 $w$에 출발하는 두 간선짜리 경로를 모두 잃는다. 온전한 경로가 있으면 도달 관계가 이어지기 때문이다. 번호가 낮아지는 간선은 선형 절단의 모든 분리 조건을 만족해 비용이 $M$ 이상이다. 잘린 간선의 복사본은 경로 안의 위치와 $w$를 정하므로 시각 쌍이 겹쳐도 중복이 없다. 바깥 경로의 비용과도 겹치지 않는다. 따라서
]
$ B_r>=floor((r-D)/Q) (Q M)/2, quad B>=M/2. $
#t[
Since $F=P$ and $log log k=Theta(log log D)$, this proves Theorem 7.
][
$F=P$이고 $log log k=Theta(log log D)$이므로 정리 7이 성립한다.
]
#sec(11,[An exchange along a directed path],[유향 경로 위의 정점 교환])
#t[
A feedback vertex set meets every directed cycle. Let $S$ be a minimum one in a digraph of directed girth at least $g$, measured in arcs. Its complement $A$ induces an acyclic graph.
][
피드백 정점 집합은 모든 유향 순환과 만나는 정점 집합이다. 가장 짧은 유향 순환의 간선 수가 $g$ 이상인 그래프에서 크기가 최소인 피드백 정점 집합을 $S$라 하자. 여집합 $A$가 유도하는 그래프는 비순환이다.
]
#thm(t[Theorem 8][정리 8],t[
If $p_1,dots,p_h$ is a directed path on distinct vertices of $S$ with $1<=h<g$ for integral $g$, then
][
$S$ 안의 서로 다른 정점 $p_1,dots,p_h$가 이 순서로 유향 경로를 이루고 정수 $g$에 대해 $1<=h<g$이면
] + [
$ h(g-h)<=32 ln(2+floor(log_2 (h+1))) abs(A). quad (12) $
])
#t[
A nonempty walk from $p_i$ to $p_j$ with $i>=j$ and interior in $A$ has at least $g-h$ internal vertices counted with multiplicity. Closing it along the path adds $i-j$ arcs. This gives a positive closed walk of length at most the internal count plus $h$, proving the claim. In particular no such direct arc exists.
][
$i>=j$일 때 내부가 $A$에 속하는 $p_i$에서 $p_j$까지의 비어 있지 않은 보행은 내부 정점이 중복을 세어 $g-h$개 이상이다. 경로를 따라 간선 $i-j$개를 붙여 닫으면 길이가 내부 정점 수에 $h$를 더한 값 이하인 양의 길이의 닫힌 보행을 얻기 때문이다. 특히 이런 직접 간선은 없다.
]

#t[
Restrict to $A$ and the path vertices. Split each $p_i$ into an outgoing source and an incoming sink. Split each vertex of $A$ into input and output joined by an arc of length $1/(g-h)$. Original arcs connect the corresponding endpoints with length zero. The skew distances are at least one. Apply Lemma 2 with $h+1$ terminals via Section 4. Only split arcs are deleted. Their expected count is at most the right side of (12) divided by $g-h$.
][
$A$와 경로 위 정점만 남긴다. $p_i$마다 나가는 쪽은 출발점으로, 들어오는 쪽은 도착점으로 나눈다. $A$의 각 정점은 입구와 출구로 나눠 길이 $1/(g-h)$인 간선으로 잇는다. 원래 간선은 해당 끝점 사이에 길이 0으로 둔다. 스큐 문제에서 요구하는 거리는 1 이상이다. 4절에 따라 단말 $h+1$개로 보조정리 2를 적용한다. 잘리는 간선은 입구와 출구를 잇는 간선뿐이다. 개수의 기댓값은 (12)의 오른쪽을 $g-h$로 나눈 값 이하다.
]

#t[
Let $X subset.eq A$ be the corresponding vertices. Adding the path vertices to $A without X$ creates no cycle. A cycle would visit the path, and two consecutive visits in cyclic order would have nonincreasing indices, including the single-visit case. This would give a forbidden walk avoiding $X$. Thus replacing the $h$ vertices of $S$ by $X$ still meets every cycle. Minimality gives $h<=abs(X)$. Taking expectations proves (12).
][
해당 정점들을 $X subset.eq A$라 하자. $A without X$에 경로의 정점을 더해도 순환이 생기지 않는다. 순환이 있다면 경로를 만나고 순환을 따라 연달아 방문한 두 경로 정점의 번호가 증가하지 않는 때가 있다. 한 번만 만나도 마찬가지다. 이는 $X$를 피하는 금지된 보행을 준다. 따라서 $S$의 $h$개 정점을 $X$와 바꿔도 모든 순환과 만난다. 최소성에 따라 $h<=abs(X)$이다. 기댓값을 취하면 (12)가 나온다.
]

#sub([Two acyclic color classes],[두 색을 이용한 비순환 색칠])
#t[
Let $g$ be the length of a shortest directed cycle in a loopless $n$-vertex digraph that admits no partition into two acyclic sets. Then $S$ itself must contain a directed cycle. For $g>=3$ it therefore contains a path on $h=floor(g/2)$ vertices. Substituting in (12) and using $g<=n$ gives
][
자기 고리가 없고 두 비순환 집합으로 나눌 수 없는 정점 $n$개의 유향 그래프에서 가장 짧은 유향 순환의 길이를 $g$라 하자. $S$ 자체가 유향 순환을 포함해야 한다. $g>=3$이면 따라서 정점 $h=floor(g/2)$개짜리 경로를 포함한다. 이를 (12)에 넣고 $g<=n$을 쓰면
]
$ g=O(sqrt(n log log (n+2))). $
#t[
The case $g=2$ is immediate. For this question Theorems 1 and 2 of Keevash, Li, Mohar and Reed #link(<klmr>)[[7]] give a lower bound of order $sqrt(n)$ and an upper bound of order $sqrt(n log n log log n)$. The remaining factor here is $sqrt(log log n)$. The exchange uses only a path inside a minimum feedback vertex set. The gap examples for unrestricted ordered cuts need not come from such a path.
][
$g=2$이면 자명하다. 이 문제에서 Keevash, Li, Mohar, Reed #link(<klmr>)[[7]]의 정리 1과 2는 $sqrt(n)$ 차수의 하한과 $sqrt(n log n log log n)$ 차수의 상한을 준다. 여기서 남은 인수는 $sqrt(log log n)$이다. 교환 논증은 최소 피드백 정점 집합 안의 경로만 쓴다. 일반적인 순서 조건에서 격차를 실현한 예가 이런 경로에서 나와야 할 이유는 없다.
]

#pagebreak()
#sec(12,[Scope and sources],[결과의 범위와 문헌])
#t[
The results separate the two effects of imposing an order. For directed cuts, preserving the order on zero-length arcs forces monotonicity. For undirected skew multicut, staying inside an interval suffices. Preserving all labels at a specified set of terminals is also different from finding a low-diameter decomposition of an arbitrary digraph. The bounds here do not settle the optimal loss for the latter.
][
순서 조건의 효과는 간선의 방향에 따라 다르다. 유향 절단에서는 길이 0인 간선의 순서를 지키려면 단조성이 필요하다. 무향 스큐 다중 절단은 구간 안에서 값을 고르면 충분하다. 지정한 단말의 번호를 모두 보존하는 문제와 임의의 유향 그래프를 지름이 작은 부분으로 나누는 문제도 다르다. 후자의 최적 손실은 이 결과로 결정되지 않는다.
]

#t[
The bounds are asymptotic. For directed linear cut at $k=1000$, Section 3 gives $32 ln(11) approx 76.73$. Plain halving gives $ceil(log_2 k)=10$. At each split a minimum cut from the later half to the earlier costs at most the local LP value by flow duality. Recurse on the two sides. They are disjoint, so each depth costs at most the LP. In Sections 5 and 6 the lower ratio $d/2$ exceeds one starting at $d=3$, where $log_2 k=1+32d times 2^(8d)="1,610,612,737"$. This is a feature of the construction. The proofs do not depend on the finite checks.
][
점근적 결과이므로 유한한 예에서 상수가 클 수 있다. 유향 선형 절단에서 $k=1000$일 때 3절의 계수는 $32 ln(11) approx 76.73$이다. 단순 이분법은 $ceil(log_2 k)=10$이다. 매번 뒤쪽 절반에서 앞쪽 절반으로 가는 최소 절단 비용은 흐름의 쌍대성에 따라 해당 부분의 선형계획 값 이하다. 두 쪽에서 따로 반복하면 같은 깊이의 부분들은 겹치지 않아 각 깊이마다 원래 선형계획 값만큼만 든다. 5절과 6절의 하한 $d/2$가 1을 넘기 시작하는 $d=3$에서 $log_2 k=1+32d times 2^(8d)="1,610,612,737"$이다. 이 큰 수는 이 구성에서 나온다. 증명은 유한 예의 계산에 의존하지 않는다.
]
#heading(level: 2)[#t[References][참고 문헌]]
#block[
  #set par(justify:false,leading:.7em,spacing:1.02em,hanging-indent:1.65em)
  #set text(font:("Libertinus Serif","New Computer Modern"),size:11.65pt,lang:"en")
  \[1\] #h(.28em) Chandra Chekuri, Sudeep Kamath, Sreeram Kannan and Pramod Viswanath.
  _Delay-Constrained Unicast and the Triangle-Cast Problem._ IEEE ISIT 2015, 804-808.
  #link("https://doi.org/10.1109/ISIT.2015.7282566")[DOI 10.1109/ISIT.2015.7282566].
  #link("https://chekuri.cs.illinois.edu/papers/CKKV15.pdf")[Full version], Sections III-VI and Appendix A. <ckkv>

  \[2\] #h(.28em) Chandra Chekuri and Vivek Madan.
  _Approximating Multicut and the Demand Graph._ SODA 2017, 855-874.
  #link("https://doi.org/10.1137/1.9781611974782.54")[DOI 10.1137/1.9781611974782.54].
  #link("https://chekuri.cs.illinois.edu/papers/multicut-demand-graph.pdf")[Author version], Question 1, Corollary 1.1 and Theorem 1.2. <cm>

  \[3\] #h(.28em) Kristóf Bérczi, Karthekeyan Chandrasekaran, Tamás Király and Vivek Madan.
  _A tight $sqrt(2)$-approximation for linear 3-cut._ Mathematical Programming 184 (2020), 411-443.
  #link("https://doi.org/10.1007/s10107-019-01417-9")[DOI 10.1007/s10107-019-01417-9].
  #link("https://karthik.ise.illinois.edu/pubs/linear-3-cut.pdf")[Full text]. <bckm>

  \[4\] #h(.28em) Martino Lupini.
  _Unbounded integrality gaps for skew multicut and directed linear cut._ Zenodo (2026).
  #link("https://doi.org/10.5281/zenodo.25157468")[DOI 10.5281/zenodo.25157468].
  Theorem 1.1 and Section 2. <lupini>

  \[5\] #h(.28em) Edith Cohen, Xin Lyu, Jelani Nelson, Tamás Sarlós and Uri Stemmer.
  _Õptimal Differentially Private Learning of Thresholds and Quasi-Concave Optimization._
  #link("https://arxiv.org/abs/2211.06387v1")[arXiv 2211.06387v1] (2022), Sections 4.1-4.3, especially Algorithm 6. <clnss>

  \[6\] #h(.28em) Mark Bun, Kobbi Nissim, Uri Stemmer and Salil Vadhan.
  _Differentially Private Release and Learning of Threshold Functions._
  #link("https://arxiv.org/abs/1504.07553")[arXiv 1504.07553], FOCS 2015, revised 2024. <bns>

  \[7\] #h(.28em) Peter Keevash, Zhentao Li, Bojan Mohar and Bruce Reed.
  _Digraph Girth via Chromatic Number._ SIAM Journal on Discrete Mathematics 27 (2013), 693-696.
  #link("https://doi.org/10.1137/120875892")[DOI 10.1137/120875892].
  #link("https://people.maths.ox.ac.uk/keevash/papers/digraph-girth-chromatic-journal.pdf")[Full text], Theorems 1 and 2. <klmr>

  \[8\] #h(.28em) OpenAI. _The Unique Games Theorem._ September 23, 2026.
  #link("https://github.com/openai/math/blob/main/preprints/The-Unique-Games-Theorem-September-23-2026/paper.pdf")[Theorem 1.1]. <ugt>
]
  ]
}

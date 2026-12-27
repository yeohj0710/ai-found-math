#let study(ko) = {
  let t(en, kr) = if ko { kr } else { en }
  let title = t("Directed girth and recursive sparse cuts", "유향 그래프의 최단 순환과 희소 절단의 반복")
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
      [#t[Directed girth and recursive sparse cuts][유향 그래프의 최단 순환과 희소 절단의 반복] #h(1fr) #author]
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
  let ALG = math.op("ALG")
  let OPT = math.op("OPT")
  let TV = math.op("TV")
  let Fpow = $F_alpha$
  let logtwo = $log_2$
  let ref = (dest,body) => link(dest,body)
  [
#block(above:0pt, below:11pt)[
  #set par(justify:false,leading:.54em)
  #set text(font:sans,fill:ink,weight:t(700,800),size:t(20.5pt,20pt))
  #if ko [유향 그래프의 최단 순환과 희소 절단의 반복] else [Directed girth and\ recursive sparse cuts]
]
#block(above:0pt,below:13pt)[
  #text(font:sans,weight:t(700,600),size:10.6pt,fill:ink,author)\
  #text(font:sans,weight:400,size:9.2pt,fill:muted,institution)
]
#t[
We construct lopsided expanders whose shortest directed cycle attains the known diameter bound up to constants. Both degrees are at most two. On these graphs, recursively minimizing the lopsided cut ratio costs $Theta(ln n ln ln n)$ times the uniform fractional cycle cover $V/g$ and $Theta(ln n)$ times the minimum integral cost. The optimum itself is $Theta(ln ln n)$ times $V/g$. We give sharp bounds for smaller logarithmic powers and a separate lower bound when both degrees equal two. We make no claim of efficient minimization.
][
작은 집합의 확장률이 큰 유향 그래프에서 최단 순환 길이가 알려진 지름 상한에 상수배 이내로 도달하는 예를 만든다. 진입 차수와 진출 차수는 모두 2 이하다. 이 예에서 매번 로그 인자를 포함한 절단 비율을 최소화하면 비용은 균일한 분수 해 $V/g$의 $Theta(ln n ln ln n)$배이고 최소 삭제 비용의 $Theta(ln n)$배이다. 최소 삭제 비용 자체가 $V/g$의 $Theta(ln ln n)$배이다. 로그의 지수가 더 작을 때의 최적 차수와 양쪽 차수가 모두 2일 때의 하한도 보인다. 효율적인 최소화 방법은 다루지 않는다.
]

#sec(1,[Cut ratios and shortest cycles],[절단 비율과 최단 순환])
#t[
Consider a simple digraph on $n>=2$ vertices. It has no loops or repeated arcs. Arc lengths and costs stay one throughout deletion. Only auxiliary graphs in the construction use arbitrary positive costs. Write $v_x,u_x$ for outgoing and incoming cost at $x$, $V=sum_x v_x$, $C(S)$ for cost from $S$ to its complement, $p=v(S)/V$ and $q=min(p,1-p)$. With natural logarithms set
][
정점이 $n>=2$개이고 자기 고리와 중복 간선이 없는 유향 그래프를 보자. 삭제 과정에서 남은 간선의 길이와 비용은 1로 유지한다. 구성에 쓰는 보조 그래프에서만 임의의 양의 비용을 허용한다. 정점 $x$에서 나가는 비용과 들어오는 비용을 $v_x,u_x$로 쓰고 $V=sum_x v_x$로 둔다. $C(S)$는 $S$에서 여집합으로 나가는 비용이다. $p=v(S)/V$, $q=min(p,1-p)$로 두고 자연로그를 쓴다.
]
$ F_alpha (p)=q ln^alpha (e/q), quad phi(p)=q ln(1/q), quad H(p)=-p ln p-(1-p)ln(1-p). $
#t[
Set endpoint values to zero. Fix $0<=alpha<=1$. In a nonsingleton strongly connected component recompute all quantities using the remaining internal arcs only. For a nonempty proper $S$ minimize
][
양 끝에서 함수값은 0이다. $0<=alpha<=1$을 고정한다. 정점이 둘 이상인 강연결 성분에서 그 안에 남은 간선만으로 모든 양을 다시 구한다. 공집합과 전체를 제외한 $S$ 중 다음 비율이 최소인 집합을 고른다.
]
$ C(S)/(V F(p)), quad F=F_alpha. $
#t[
Delete the arcs from $S$ to its complement there. Repeat to acyclicity. At $alpha=0$ also allow $p(1-p)$ and at $alpha=1$ also allow $H$ and $phi$. The function may change at every step. Let $ALG$ be the number deleted, $g$ the original directed girth and $V$ again the original arc count. Putting $1/g$ on each arc gives a fractional cover of all cycles of cost $V/g$.
][
그 성분에서 $S$를 나가는 간선을 지운다. 순환이 없어질 때까지 반복한다. $alpha=0$이면 $p(1-p)$도, $alpha=1$이면 $H$와 $phi$도 허용한다. 허용한 함수 중 매번 다른 함수를 써도 된다. 지운 간선 수를 $ALG$, 원래 그래프의 최단 유향 순환 길이를 $g$, 전체 간선 수를 다시 $V$로 쓴다. 모든 간선에 $1/g$씩 주면 순환마다 합이 1 이상인 분수 해가 되고 총비용은 $V/g$이다.
]
#thm(t[Theorem 1][정리 1],t[
On inputs with cycles, for each fixed $alpha$,
][
순환이 있는 입력에서 $alpha$를 고정하면 다음 상한이 성립한다.
] + [
$ (g ALG)/V=O_alpha (ln n T_alpha (n)), quad T_alpha (n)=cases((ln n)^(1-alpha) & quad alpha<1, 1+ln ln(e n) & quad alpha=1). $
] + t[
The same bound holds for $D ALG/V$ if only components of weak diameter above $D>0$ are split, until none remains.
][
약한 지름이 $D>0$을 넘는 성분만 자르고 그런 성분이 없어지면 멈출 때 $D ALG/V$에도 같은 상한이 성립한다.
])

#pagebreak()
#sec(2,[Matching examples],[상한에 맞는 예])
#t[
Weak diameter uses the largest directed distance in the original graph between ordered pairs in the component. Write $OPT$ for the minimum number of arcs meeting every directed cycle. Constants and size thresholds may depend on the fixed exponent. All asymptotic formulas concern sufficiently large orders.
][
성분 안의 순서쌍마다 원래 그래프에서 방향을 따라 거리를 재고 그 최댓값을 약한 지름이라 한다. 모든 유향 순환과 만나는 간선 집합의 최소 크기를 $OPT$로 쓴다. 상수와 정점 수의 하한은 고정된 지수에 따라 달라질 수 있다. 점근식은 모두 정점 수가 충분히 클 때 적용한다.
]
#thm(t[Theorem 2][정리 2],t[
There are arbitrarily large strongly connected simple unit-cost examples of girth at least $g_0$ with $g_0/(ln n) -> infinity$. Each row specifies a family, a degree condition for both directions, and a factor $T$.
][
강연결 단순 유향 그래프 중 모든 간선 비용이 1이고 최단 순환 길이가 $g_0$ 이상이며 $g_0/(ln n) -> infinity$인 예가 임의로 큰 크기로 존재한다. 각 행은 한 계열의 지수와 양쪽 차수, 인수 $T$를 정한다.
] + [
#align(center, table(
 columns:(1.2fr,1fr,1fr),align:center,stroke:none,inset:(x:7pt,y:4.4pt),
 fill:(x,y)=>if y==0 {rgb("#e3f1ef")} else if y==2 {rgb("#f2f5f8")},
 table.header(t[Power][지수],t[Each degree][각 차수],[$T$]),
 [$alpha=1$],[$<=2$],[$ln ln n$],
 [$0<=alpha<1$],[$=2$],[$(ln n)^(1-alpha)$],
 [$alpha=1$],[$=2$],[$ln ln ln n$],
))
] + t[
Every cut with fraction $p$ and every execution satisfy
][
부피 비율이 $p$인 모든 절단과 모든 실행에 대해 다음이 성립한다.
] + [
$ C(S)>=c T V/g_0 F_alpha (p), quad OPT=Theta(T V/g_0), quad ALG>=c T ln n V/g_0. $
] + t[
The deletion bound also holds for weak diameter $D=g_0/2$.
][
목표가 약한 지름 $D=g_0/2$일 때도 삭제 수의 하한이 성립한다.
])
#t[
Thus the first two rows attain Theorem 1 up to constants regardless of ties. The third row leaves a gap for two incoming and two outgoing arcs at every vertex. For any row, even an arc left in a nonsingleton component has reverse distance at least $g_0-1>D$, so both stopping tests have the same effect. At $alpha=1$ both families still force their respective deletion bounds if one chooses freely among all the listed functions, including other powers. Section 22 gives this extension.
][
처음 두 행은 동률을 어떻게 처리해도 정리 1의 상한에 상수배 이내로 도달한다. 셋째 행에서는 양쪽 차수가 모두 2일 때 상한과 하한 사이에 차이가 남는다. 세 계열 모두 정점이 둘 이상인 성분에 남은 간선의 역방향 거리가 $g_0-1$ 이상이라 $D$를 넘으므로 두 종료 조건이 일치한다. $alpha=1$인 두 계열에서는 다른 지수까지 포함해 모든 함수 중 임의로 골라도 각 계열의 삭제 수 하한이 유지된다. 22절에서 보인다.
]
#sub([Relation to directed decompositions],[유향 저지름 분해와의 관계])
#t[
Bringmann, Fischer, Haeupler and Latypov #link(<bfhl>)[[1]] use the ratio with $phi$ and a threshold to get lopsided expanders. Their diameter estimate is sharp even for girth by the first row. Their decomposition and the algorithms in #link(<li>)[[2]], #link(<lmr>)[[3]] need not choose a minimizer. Whether loss $O(ln n)$ suffices without restrictions remains open here #link(<filtser>)[[4]].
][
Bringmann, Fischer, Haeupler, Latypov #link(<bfhl>)[[1]]는 $phi$를 쓰는 절단 비율에 기준값을 두어 작은 집합의 확장률이 큰 그래프를 얻는다. 첫 행은 이들의 지름 상한이 최단 순환에서도 최적 차수임을 보인다. 이들의 분해와 #link(<li>)[[2]], #link(<lmr>)[[3]]의 방법은 매번 최솟값을 고를 필요가 없다. 일반 분해에서 $O(ln n)$ 손실로 충분한지는 풀지 못했다 #link(<filtser>)[[4]].
]

#sub([How the lower bounds fit together],[하한 증명의 구성])
#t[
We build three weighted graphs. In the first, an edge either preserves containment of sets or moves a record of sets through time while permuting its symbols. Short returns then require accidental matches, which we can isolate. A random regular graph supplies the second input. The third uses independent coordinates with rapidly decaying tails. One construction converts all three inputs to unit costs. Two cyclic increments make a cheap way to break cycles. Competing cuts between neighboring copies on a cube force all minimizers to take the more expensive route.
][
먼저 가중 그래프 세 개를 만든다. 첫 그래프에서 각 간선은 집합 사이의 포함 관계를 보존하거나 기호를 치환하면서 시간별 기록을 한 칸씩 옮긴다. 그러면 짧은 순환은 기호가 우연히 맞는 경우로 제한된다. 두 번째에는 무작위 정규 그래프를, 세 번째에는 꼬리확률이 빠르게 작아지는 독립 좌표를 쓴다. 세 그래프의 비용을 같은 방법으로 모두 1로 바꾼다. 순환하는 좌표를 두 가지 보폭으로 전진시키면 적은 비용으로 모든 순환을 끊을 수 있다. 그래프를 초입방체 위에 복제하면 매번 최소 비율을 고르는 규칙은 이웃한 복사본을 갈라 결국 더 많은 비용을 쓴다.
]

#pagebreak()
#sec(3,[Growth of balls and the upper bounds],[거리 공의 성장과 상한])
#t[
Work inside a current component of at least two vertices. Write $M$ for its arc count and $psi$ for the minimum ratio at this step. All allowed functions for the fixed power are comparable to $F_alpha$. We adapt the ball and potential estimates of #link(<bfhl>)[[1]], Lemmas 2.5 and 2.6 in the arXiv version.
][
현재 강연결 성분 중 정점이 둘 이상인 하나를 택한다. 간선 수를 $M$, 이 단계에서 절단 비율의 최솟값을 $psi$로 쓴다. 지수가 정해지면 허용한 함수들은 모두 $F_alpha$와 상수배 이내로 일치한다. #link(<bfhl>)[[1]]의 arXiv판 보조정리 2.5와 2.6에서 쓴 공의 성장과 잠재량 계산을 적용한다.
]
#sub([One shell per radius],[반지름별 부피 증가량])
#t[
Take an incoming or outgoing ball about any vertex, using the current directed distances. Write $p_j$ for the outgoing volume fraction at radius $j>=0$, $p_(-1)=0$. If $p_j<=1/2$ then
][
현재 그래프에서 한 정점까지 또는 그 정점에서부터 거리가 $j>=0$ 이하인 정점들을 모은다. 이 공의 진출 부피 비율을 $p_j$라 하고 $p_(-1)=0$으로 둔다. $p_j<=1/2$이면 다음이 성립한다.
]
$ cases(p_(j+1)-p_j & #t[incoming ball][중심까지의 거리], p_j-p_(j-1) & #t[outgoing ball][중심에서부터의 거리]) >= c psi p_j ln^alpha (e/p_j). $
#t[
For the incoming ball, use its complement as the source of the cut. All tails of the entering arcs lie in the next shell. For the outgoing ball, tails of the exits lie in the last shell. In a band $2^(-i-1)<p_j<=2^(-i)$ with $i>=1$, all but at most one of these increments are within the band and have disjoint interiors in the volume scale. Hence there are at most $1+C/(psi i^alpha)$ such radii. Summing to $ceil(log_2 M)$ bounds the time to exceed half. Intersect an outgoing ball and an incoming ball with this much volume. The diameter is at most
][
중심까지 거리를 잴 때는 여집합을 출발 쪽으로 잡는다. 공에 들어오는 간선의 시작점은 모두 다음 층에 있다. 중심에서부터 거리를 재면 나가는 간선의 시작점은 모두 마지막 층에 있다. $i>=1$일 때 $2^(-i-1)<p_j<=2^(-i)$에 속하는 반지름을 모으자. 위 증가량은 하나를 제외하면 모두 이 구간 안에 있고 서로 내부가 겹치지 않는다. 따라서 반지름 수는 $1+C/(psi i^alpha)$ 이하다. $ceil(log_2 M)$까지 더하면 부피가 절반을 넘는 시점을 제한한다. 양방향에서 각각 이만큼 커진 공은 서로 만난다. 따라서 지름의 상한은
]
$ O_alpha (ln n + (T_alpha (n))/psi). $
#t[
Here $M<=n^2$. Put $R=g$ for acyclicity and $R=D$ for diameter stopping. In the former case any internal arc has reverse distance at least $g-1$. In the latter, every component split has current diameter above $D$. If $R<=C_0 ln n$ the bound in Theorem 1 follows by deleting at most $V$ arcs. Otherwise take $C_0$ sufficiently large to infer $psi<=(C T_alpha (n))/R$.
][
이다. $M<=n^2$을 썼다. 순환이 없어질 때까지 자르면 $R=g$, 약한 지름으로 멈추면 $R=D$로 둔다. 전자에서는 내부 간선의 역방향 거리가 $g-1$ 이상이다. 후자에서는 자를 성분의 현재 지름이 $D$를 넘는다. $R<=C_0 ln n$이면 삭제 수가 $V$ 이하라는 사실로 정리 1을 얻는다. 그 밖에는 $C_0$을 충분히 크게 잡으면 $psi<=(C T_alpha (n))/R$이다.
]
#sub([Paying for the cuts],[전체 삭제 비용])
#t[
Use the potential $sum M ln M$ over current components, initially $O(V ln n)$. A cut releases at least $M H(p)$ since the new components lie on one side each and $x ln x$ (with $0 ln 0=0$) is superadditive and nondecreasing on nonnegative integers. The step costs $psi M F(p)<= C psi M H(p)$. Summing proves Theorem 1.
][
현재 성분들에 대한 잠재량 $sum M ln M$은 처음에 $O(V ln n)$이다. 새 성분은 각각 한쪽에만 속한다. 음이 아닌 정수에서 $x ln x$는 $0 ln 0=0$으로 두면 감소하지 않고 합에 적용한 값이 따로 적용한 값의 합 이상이므로 절단으로 줄어드는 잠재량은 $M H(p)$ 이상이다. 한 단계 비용은 $psi M F(p)<=C psi M H(p)$이다. 모두 더하면 정리 1이 성립한다.
]

#sub([A girth estimate],[최단 순환 길이의 상한])
#thm(t[Corollary 3][따름정리 3],t[
For a strongly connected simple unit-cost graph with at least two vertices, take $psi$ to be the minimum ratio for $F_alpha$. Then $psi g=O_alpha (T_alpha (n))$.
][
강연결 단순 유향 그래프에 정점이 둘 이상 있고 모든 간선 비용이 1이라고 하자. $F_alpha$를 쓸 때 절단 비율의 최솟값을 $psi$라 하면 $psi g=O_alpha (T_alpha (n))$이다.
])
#t[
A singleton of fraction at most $1/n$ gives $psi<=1/(ln^alpha (e n))$. Hence $psi(1+ln n)=O(T_alpha (n))$ and $g$ is at most one plus the diameter. In the first row of Theorem 2, $psi>=c T/g_0$ and $T_1 (n)=Theta(T)$ imply $g=Theta(g_0)$. Thus $(g OPT)/V=Theta(ln ln n)$ and, by Theorems 1 and 2 at $alpha=1$, $ALG/OPT=Theta(ln n)$.
][
부피 비율이 $1/n$ 이하인 정점 하나로 자르면 $psi<=1/(ln^alpha (e n))$이므로 $psi(1+ln n)=O(T_alpha (n))$이다. $g$는 지름에 1을 더한 값 이하다. 정리 2의 첫 행에서 $psi>=c T/g_0$이고 $T_1 (n)=Theta(T)$이므로 $g=Theta(g_0)$이다. 따라서 $(g OPT)/V=Theta(ln ln n)$이다. $alpha=1$일 때 정리 1과 2로 $ALG/OPT=Theta(ln n)$을 얻는다.
]

#pagebreak()
#sec(4,[Three inputs for the construction],[세 가지 입력 그래프])
#t[
For the lower bounds we use the following weighted inputs $G$. Write $V$ for their total cost and $g(G)$ for their girth. The integer scale $W$ tends to infinity. We require $W<=V$, $ln V=o(W)$ and
][
하한을 위해 다음 조건을 만족하는 가중 그래프 $G$를 쓴다. 총비용은 $V$이고 최단 순환 길이는 $g(G)$이다. 정수 $W$가 무한대로 커질 때 $W<=V$, $ln V=o(W)$이고 다음 부등식을 요구한다.
]
$ g(G)>=k W, quad C(S)>=a V/W F_alpha (v(S)/V) quad (forall S). $
#t[
Here $a>0$ is constant, $k>=1$ and the costs are positive integers. The graph is simple and strongly connected. An integral circulation $0<=z_e<=c_e$ has the same outgoing and incoming sum $z_x$ at each vertex. Put $Z=sum_x z_x$. Use one of the following hypotheses.
][
여기서 $a>0$은 상수이고 $k>=1$이다. 그래프는 강연결이고 단순하며 비용은 양의 정수다. 각 정점에서 나가고 들어오는 양의 합이 각각 $z_x$로 같은 정수 흐름 $0<=z_e<=c_e$를 순환류라 하자. $Z=sum_x z_x$로 쓴다. 아래 조건 중 하나를 택한다.
]
- #t[*Near balance* at $alpha=1$.][*$alpha=1$에서 균형에 가까운 경우*] $V tilde W^3$, $Z>=(1-W^(-1/2))V$,
  $ min_e c_e>=W^1.8, quad max_x max(u_x,v_x)<= W^2.3. $
- #t[*Balance* at any fixed $alpha$.][*균형이 맞는 경우*] $z=c$.

#t[
In the first condition $tilde$ means that the quotient tends to one. Sections 5 to 12 produce a near-balanced input with $k=Theta(ln ln V)$. Sections 13 to 15 produce a balanced one with $alpha=1$, $k=Theta(ln ln ln V)$. Section 16 gives the remaining balanced input with $alpha<1$, $k=Theta((ln V)^(1-alpha))$. The last part of the paper gives a common construction for all three.
][
첫 조건에서 $tilde$는 비가 1로 수렴한다는 뜻이다. 5절부터 12절까지는 $k=Theta(ln ln V)$이고 균형에 가까운 입력을 만든다. 13절부터 15절까지는 $alpha=1$이고 $k=Theta(ln ln ln V)$인 균형 입력을 만든다. 16절은 $alpha<1$, $k=Theta((ln V)^(1-alpha))$인 균형 입력을 다룬다. 마지막에 세 경우에 같은 구성을 적용한다.
]
#sub([The role of each condition],[각 조건의 역할])
#t[
The girth bound prevents early stopping. Large outgoing cuts keep a minimizer from cutting through a copy of the input. The circulation specifies which connections to use between copies. In the first case the small unmatched part of the cost must be controlled even on cuts of very small volume. The lower bound on individual costs lets us absorb that error.
][
최단 순환이 길면 약한 지름 기준을 일찍 만족할 수 없다. 나가는 절단 비용이 크면 최소 비율을 고를 때 입력의 복사본을 쪼개기 어렵다. 순환류는 복사본 사이에 어떤 간선을 넣을지 정한다. 첫 조건에서는 순환류에 쓰이지 않는 비용이 조금 남는다. 부피가 아주 작은 절단에서도 간선 하나의 비용에 둔 하한을 써서 이 오차를 처리한다.
]

#t[
Conversely, a feedback set in the output graph need only delete the steps that wrap around one cyclic coordinate. The proof separates the cost of splitting the copies from the cost of breaking cycles. All parameters used locally in the three inputs are reset for the common construction.
][
최종 그래프에서 모든 순환을 끊으려면 순환하는 좌표가 끝을 넘어 처음으로 돌아오는 간선만 지워도 된다. 복사본을 분리하는 비용과 순환을 끊는 비용을 따로 추정한다. 세 입력에서 각각 쓴 국소 기호는 공통 구성을 시작할 때 다시 정의한다.
]
#import "diagram.typ": picture
#align(center,picture())
#t[
*A.* All neighboring copies eventually lose one direction between them. *B.* Removing just the arcs that wrap in phase breaks every directed cycle. The diagrams show the cube and the phases separately. $V'$ counts output arcs.
][
*A.* 이웃한 두 복사본 사이에서는 결국 한 방향의 간선이 모두 사라진다. *B.* 좌표가 처음으로 돌아가는 간선만 지워도 모든 순환이 끊어진다. 초입방체와 순환 좌표를 따로 그렸다. $V'$는 최종 간선 수다.
]

#pagebreak()
#sec(5,[Rows and profiles],[행과 시간별 기록])
#t[
A row is a subset of $[M]={1,...,M}$. For two families of rows write $F prec.eq G$ if each row of $F$ contains some row of $G$. For example,
][
$[M]={1,...,M}$의 부분집합 하나를 행이라고 부른다. 행들의 모임 $F$에서 어떤 행을 골라도 그 안에 $G$의 행이 하나 이상 들어 있으면 $F prec.eq G$로 쓴다. 다음은 이 관계가 성립하는 예다.
]
$ {{1,2,3},{3,4}} prec.eq {{2},{4},{5}}. $
#t[
The relation is reflexive and transitive. The empty family is a least element. A family containing an empty row is a greatest element. In a profile $x$, each index $j=0,...,T$ carries a family $x(j)$. Write $x prec.eq y$ for comparison at all indices. Identify two families or profiles when both comparisons hold, so we obtain partial orders. A permutation of labels preserves all comparisons.
][
왼쪽의 첫 행은 $lr({2})$를, 둘째 행은 $lr({4})$를 포함한다. 이 관계는 반사성과 추이성을 갖는다. 빈 모임은 가장 작고 빈 행이 있는 모임은 가장 크다. 각 기록 $x$는 시점 $j=0,...,T$마다 행의 모임 $x(j)$를 담는다. 모든 시점에서 관계가 성립하면 $x prec.eq y$로 쓴다. 행의 모임이나 기록에서 양방향으로 관계가 성립하면 두 대상을 동일시한다. 그러면 부분 순서가 된다. 기호를 치환해도 이 관계는 보존된다.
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
The time step is $delta$, and $R$ is the number of unit arcs for one shift. In particular $T R=k W$ and $delta ln W=o(1)$.
][
시점 사이의 간격은 $delta$이고 한 칸 미루는 데 길이 1인 간선 $R$개가 필요하다. 따라서 $T R=k W$이고 $delta ln W=o(1)$이다.
]
#sub([A family of laws],[기록의 확률분포])
#t[
For $-delta ln 2<=s<=0$ generate a profile of law $mu_s$ as follows.
][
$-delta ln 2<=s<=0$에서 다음 방법으로 기록을 뽑고 그 분포를 $mu_s$로 쓴다.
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
Write $mu=mu_0$ and $nu=mu_(-delta ln 2)$. A set $S subset.eq domain$ is closed if $x in S$ and $x prec.eq y$ imply $y in S$. Membership in a closed set is preserved on adding rows, moving births earlier without changing their symbols, or removing symbol copies.
][
$mu=mu_0$, $nu=mu_(-delta ln 2)$로 쓴다. $x in S$와 $x prec.eq y$에서 항상 $y in S$가 따르면 $S subset.eq domain$을 닫힌 집합이라고 한다. 행을 더하거나, 기호를 그대로 두고 행이 나타나는 시점을 앞당기거나, 기호를 지워도 닫힌 집합에 속한 기록은 그 안에 남는다.
]

#pagebreak()
#sec(6,[One-sided entropy estimates],[지시함수의 엔트로피 추정])
#t[
For a bounded nonnegative function $f$ of random inputs put
][
확률변수들에 의존하는 유계 함수 $f>=0$에 대해 다음 양을 쓴다.
]
$ Ent(f) = EE[f ln f] - (EE f) ln(EE f). $
#t[
For a bit of mean $p$ this gives $p ln(1/p)$, just one term of $H(p)$. We will bound the two terms separately. Conditioning on $Z$ gives the identity
][
평균이 $p$인 지시함수에서는 $H(p)$의 한 항인 $p ln(1/p)$만 남는다. 두 항을 나눠서 추정할 것이다. $Z$에 대해 조건을 걸면 다음 등식이 성립한다.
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
Approximate $N$ by the sum of $m$ independent Bernoulli variables of parameter $lambda/m$. When changing one trial can change the indicator, its one-input entropy is $-(1-lambda/m)ln(1-lambda/m)<=lambda/m$. Sum over trials and pass to the Poisson limit in the other $m-1$ trials.
][
성공 확률이 $lambda/m$인 독립 베르누이 시행 $m$개의 합으로 $N$을 근사한다. 한 시행을 바꿔 지시함수가 달라지는 경우 그 시행의 엔트로피는 $-(1-lambda/m)ln(1-lambda/m)<=lambda/m$이다. 모든 시행에 대해 더한 뒤 나머지 $m-1$개 시행의 합에 푸아송 극한을 취한다.
]

#t[
For nondecreasing $g$ in $[0,1]$ and sufficiently large $lambda$, there are absolute constants $C,c>0$ such that
][
$g$가 $[0,1]$에 값을 갖고 감소하지 않는다고 하자. $lambda$가 충분히 크면 어떤 절대상수 $C,c>0$에 대해 다음이 성립한다.
]
$ Ent(g(N))<=C lambda EE[g(N+1)-g(N)]+C e^(-c lambda) EE[1-g(N)]. quad (3) $
#t[
It suffices to check $g=one_(N>=r)$, $r>=1$, and integrate thresholds. Set $p=PP[N>=r]$. The main term without $C$ is $lambda PP[N=r-1]=EE[(N-lambda)one_(N>=r)]$. If $r<=lambda$, the masses through $r-1$ are nondecreasing and $p ln(1/p)<=1-p<=r PP[N=r-1]$. For $lambda<r<=lambda+sqrt(lambda)+1$, Stirling's bounds give $PP[N=r-1]>=c/sqrt(lambda)$. For $lambda+sqrt(lambda)+1<r<=2lambda$ they give
][
$g=one_(N>=r)$, $r>=1$만 확인하고 문턱값에 대해 적분하면 충분하다. $p=PP[N>=r]$로 두자. 첫 항에서 $C$를 뺀 값은 $lambda PP[N=r-1]=EE[(N-lambda)one_(N>=r)]$이다. $r<=lambda$이면 $r-1$까지 확률질량이 증가하므로 $p ln(1/p)<=1-p<=r PP[N=r-1]$이다. $lambda<r<=lambda+sqrt(lambda)+1$이면 스털링 부등식에서 $PP[N=r-1]>=c/sqrt(lambda)$를 얻는다. $lambda+sqrt(lambda)+1<r<=2lambda$이면 같은 부등식을 다시 쓴다.
]
$ ln(1/p) <= ln(1/(PP[N=r])) <= r ln(r/lambda)-r+lambda+O(ln lambda) <= C(r-lambda). $
#t[
Use $EE[(N-lambda)one_(N>=r)]>=(r-lambda)p$. Finally, for $r>2lambda$, $EE[2^N]=e^lambda$ gives $p<=(e/4)^lambda$, so the error term suffices. Absolute constants may change below.
][
여기에 $EE[(N-lambda)one_(N>=r)]>=(r-lambda)p$를 적용한다. 끝으로 $r>2lambda$에서는 $EE[2^N]=e^lambda$이므로 $p<=(e/4)^lambda$이다. 이때는 오차항만으로 충분하다. 이후에도 절대상수는 식마다 달라질 수 있다.
]

#pagebreak()
#sec(7,[Change of measure on closed sets],[분포에 따른 닫힌 집합의 확률])
#thm(t[Lemma 4.][보조정리 4.],t[
For any closed set $S$, put $p(s)=mu_s (S)$. Uniformly for $-delta ln 2<=s<=0$,
][
닫힌 집합 $S$에 대해 $p(s)=mu_s (S)$로 두자. $-delta ln 2<=s<=0$에서 다음 부등식이 같은 절대상수 $c>0$에 대해 성립한다.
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
$ (1-p) ln(1/(1-p)) <= D_1. quad (6) $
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
#sec(8,[Entropy of the birth positions],[행의 생성 위치와 엔트로피])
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
$ Ent(h(U))<= 1/b integral_l^r ln((e b)/(u-l)) [ h(u)-g(cal(P)') ] dif u. $
#t[
Indeed each nonconstant threshold is one on an initial segment of length $a$. Its entropy $(a/b)ln(b/a)$ is bounded by the integral of the displayed weight over that segment divided by $b$. Thresholds below $g(cal(P)')$ are constant. Integrate over thresholds.
][
상수가 아닌 문턱값 지시함수는 왼쪽 끝에서 길이 $a$인 구간에서만 1이다. 엔트로피 $(a/b)ln(b/a)$는 이 구간에서 위 식의 로그를 적분해 $b$로 나눈 값 이하다. 문턱값이 $g(cal(P)')$보다 작으면 지시함수는 상수다. 문턱값에 대해 적분하면 된다.
]

#t[
Sum over positions conditionally and then average over counts. The identity $m PP[Z_i=m]=lambda_i PP[Z_i=m-1]$ restores the unconditioned law of the other points. The entire contribution from this interval is at most
][
위치를 하나씩 바꾸어 얻은 상한을 더한 뒤 점의 수에 대해 평균을 취한다. $m PP[Z_i=m]=lambda_i PP[Z_i=m-1]$이므로 나머지 점들은 조건을 걸기 전의 분포를 따른다. 이 구간에서 나오는 항의 합은 다음 값 이하다.
]
$ e^s integral_l^r ln((e b)/(u-l)) I(u) dif u <= 4e^s integral_(J_(i-1)) I(u) dif u. $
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
$ p ln(1/p)<= D_2 + C D_1+C(k+1)e^(-(c A)/2)(1-p). $
#t[
Since $p ln(1/p)>=p(1-p)$ and $p>=e^(-2B)$ by (5), the error is at most half the left side for large $k$. Combining with (6) proves the derivative bound. If $nu(S)>=mu(S)/2$, concavity gives $H(p(s))>=H(mu(S))/2$ throughout the interval, so integrate. Otherwise $mu(S)-nu(S)>mu(S)/2$ suffices since $H(p)<=p ln(e/p)$ and $delta(1+2B)=o(1)$. The two constant events give equality.
][
$p ln(1/p)>=p(1-p)$이고 식 (5)에 의해 $p>=e^(-2B)$이다. 따라서 $k$가 크면 오차항은 좌변의 절반 이하다. 식 (6)과 합하면 미분 부등식이 성립한다. $nu(S)>=mu(S)/2$이면 오목성에 의해 구간 전체에서 $H(p(s))>=H(mu(S))/2$이므로 적분하면 된다. 그 밖의 경우에는 $H(p)<=p ln(e/p)$이고 $delta(1+2B)=o(1)$이므로 $mu(S)-nu(S)>mu(S)/2$로 충분하다. 공집합과 전체에서는 등호가 성립한다.
]

#pagebreak()
#sec(9,[A joint distribution and a graph],[결합분포와 그래프])
#t[
Fix any permutation $sigma$ of the labels. We couple $x tilde mu$ and $y tilde nu$ by using two overlapping windows on a common sequence. Start at index zero of $y$ and continue to index $T$ of $x$. Use independent Poisson increments for births so that the cumulative means are
][
기호의 치환 $sigma$를 정한다. 한 과정에서 서로 겹치는 두 구간을 읽어 $x tilde mu$와 $y tilde nu$를 함께 뽑는다. $y$의 시점 0부터 $x$의 시점 $T$까지 진행한다. 행이 생기는 수는 시점마다 독립인 푸아송분포를 따른다. 누적 평균은 차례로 다음과 같다.
]
$ A 2^(-delta), quad A, quad A 2^delta, quad dots.h, quad A 2^k. $
#t[
In each row start with a Poisson count of mean $B 2^delta$, use independent uniform labels and retain each copy independently at each step with probability $2^(-delta)$. Use the common starting time even for later births. At the second index the mean is $B$. Restrict to the last $T+1$ indices for $x$ and the first $T+1$ for $y$, with the same overflow rule. Apply $sigma^(-1)$ to all labels when reading $x$. The resulting joint law $P$ has the required marginals and satisfies $y(j+1)=sigma x(j)$ for $0<=j<T$.
][
행마다 평균이 $B 2^delta$인 푸아송분포에서 기호 수를 뽑고 번호를 독립으로 균등하게 고른다. 매 단계에서 각 기호가 독립으로 살아남을 확률은 $2^(-delta)$이다. 나중에 생기는 행도 같은 시계로 수명을 센다. 두 번째 시점의 기호 수 평균은 $B$다. 마지막 $T+1$개 시점에서 $x$를, 처음 $T+1$개 시점에서 $y$를 읽고 행 수의 제한을 똑같이 적용한다. $x$를 읽을 때 모든 기호에 $sigma^(-1)$을 적용한다. 이 결합분포 $P$는 원하는 주변분포를 가지며 $0<=j<T$에서 $y(j+1)=sigma x(j)$이다.
]
#t[
Permuting the labels leaves their law unchanged. For instance, $x(0)$ reappears, permuted, at index one of $y$.
][
기호를 치환해도 분포는 그대로다. 가령 $x(0)$에서 기호를 치환한 모임이 $y$의 시점 1에 나타난다.
]
#sub([Size and probability of individual outcomes],[기록의 수와 각 결과의 확률])
$ abs(domain)<=W^(1/10), quad min_(P(x,y)>0) P(x,y)>=W^(-1/10). quad (10) $
#t[
To see this, distribute a Poisson number of births of mean $A 2^k$ among the extended indices. Each category probability is at least $2^(-C k)$ since $1-2^(-delta)>=c delta$. The same bound holds for every possible pair of label and last index for one copy. For any feasible outcome prescribe the first $L+1$ births, or all births if fewer, in order of appearance. Later births cannot change either window after overflow. For each label in a row keep just a copy with latest last index. Prescribe exactly the resulting numbers and categories in one specified order. By $ln(m!)<=m ln(m+1)$, the negative log probability of these Poisson counts and independent choices is at most
][
평균 $A 2^k$인 푸아송분포에서 행의 수를 뽑아 위 시점들에 배분하자. $1-2^(-delta)>=c delta$이므로 각 시점에 배정될 확률은 $2^(-C k)$ 이상이다. 기호 하나의 번호와 마지막 시점의 가능한 각 조합도 마찬가지다. 가능한 결과 하나를 정하고 처음 생긴 행을 $L+1$개까지 순서대로 지정한다. 행 수가 상한을 넘은 뒤에는 나중에 생긴 행이 어느 기록에도 영향을 주지 않는다. 각 행에서 같은 번호의 기호는 가장 오래 살아남은 것 하나만 남긴다. 이렇게 정한 개수와 순서대로 뽑힐 확률에 음의 로그를 취한다. $ln(m!)<=m ln(m+1)$을 쓰면 다음 상한을 얻는다.
]
$ C(A 2^k + (L+1)(B 2^delta + (M+1) k)) < (ln W)/10. $
#t[This proves the probability bound, which implies the support bound.][따라서 각 결과의 확률 하한이 성립하고 가능한 기록의 수도 제한된다.]
#sub([Unit-length arcs with provisional costs],[길이가 1인 간선과 임시 비용])
#t[
Make vertices $(x,i)$ for $x in domain$, $0<=i<R$. Call $(x,0)$ an original. Use exactly the arcs in the following table. Call the last two types shift arcs. Their total cost is $W=R/delta$. The first type has total cost $m<=abs(domain)^2/delta$.
][
$x in domain$, $0<=i<R$마다 정점 $(x,i)$를 만들고 $(x,0)$을 기준 정점이라 부른다. 표에 있는 간선만 쓴다. 아래 두 종류를 이동 간선이라 부른다. 두 종류의 비용 합은 $W=R/delta$이고 첫째 종류의 비용 합은 $m<=abs(domain)^2/delta$이다.
]
#align(center,table(
  columns:(auto,auto,auto),stroke:none,inset:(x:11pt,y:6.7pt),align:(left,left,right),
  fill:(x,y)=> if y==0 {rgb("#e3f1ef")} else if y==2 {rgb("#f2f5f8")},
  table.header(t[Arc][간선],t[Condition][조건],t[Cost][비용]),
  $(x,0) arrow.r (y,0)$,$x!=y, x prec.eq y$,$1/delta$,
  $(x,i) arrow.r (x,i+1)$,$0<=i<R-1$,$mu(x)/delta$,
  $(x,R-1) arrow.r (y,0)$,$P(x,y)>0$,$P(x,y)/delta$,
))

#pagebreak()
#sec(10,[The cut bound and the exceptional set],[절단 하한과 예외 집합])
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
The other arcs add at most $m/W$ to either fraction. For nontrivial $S$, this is at most $q$ by (10). For empty or full $S$ the corresponding smaller side of originals gets none of this cost. Thus $r<=2q+delta C_U$. If $r<=4q$, concavity and monotonicity up to $1/2$ give $H(s)<=4H(r/4)<=4 H(p)$. Otherwise $0<r<2delta C_U$. Each vertex has $pi_*$-mass at least $W^(-2)$ by (10), so
][
나머지 간선이 두 비율에 더하는 양은 각각 $m/W$ 이하다. $S$가 공집합이나 전체가 아니면 식 (10)에 의해 $m/W<=q$다. 공집합이나 전체라면 기준 정점이 없는 쪽에는 비용이 더해지지 않는다. 따라서 $r<=2q+delta C_U$이다. $r<=4q$이면 오목성과 $1/2$까지의 단조성으로 $H(s)<=4H(r/4)<=4 H(p)$를 얻는다. 아니면 $0<r<2delta C_U$이다. 식 (10)에 의해 각 정점의 $pi_*$ 확률이 $W^(-2)$ 이상이므로 다음과 같이 추정한다.
]
$ H(s)<=r ln(e/r)<=2delta C_U (1+2ln W)<=C C_U. $
#t[This proves expansion and strong connectivity.][이로써 절단 하한과 강연결성을 얻는다.]

#sub([Seven blocks of labels],[기호를 나눈 일곱 묶음])
#t[
For seven fixed distinct primes let $d_i$ be the smallest power of the $i$th prime at least $2^(10k)$. Each is $O(2^(10k))$ and their product exceeds $T$. Use disjoint blocks of sizes the largest multiples of $d_i$ at most $M/7$, each at least $M/8$. In block $i$ let all orbits of $sigma$ have size $d_i$. Fix the unused labels. Call $x$ exceptional if
][
서로 다른 소수 일곱 개를 고정한다. $i$번째 소수의 거듭제곱 중 $2^(10k)$ 이상인 가장 작은 수를 $d_i$로 쓴다. 각각은 $O(2^(10k))$이고 일곱 수의 곱은 $T$보다 크다. $M/7$ 이하인 $d_i$의 최대 배수만큼 기호를 모아 서로 겹치지 않는 묶음 일곱 개를 만든다. 각 묶음의 크기는 $M/8$ 이상이다. $i$번째 묶음에서 치환 $sigma$의 모든 궤도 길이를 $d_i$로 잡고 남는 기호는 고정한다. 아래 조건을 만족하는 기록 $x$를 예외로 둔다.
]
$ exists h in {1,...,T-1} : quad sigma^h x(0) prec.eq x(h). quad (11) $
#t[
These profiles have $mu$-mass $O(2^(-2k))$. With $s=0$ the probability of overflow, no birth by zero, or some row missing a block by $T$ is at most
][
예외의 $mu$ 확률은 $O(2^(-2k))$이다. $s=0$에서 행 수 초과, 시점 0의 행 부재, 시점 $T$에 한 행에서 한 묶음이 빠지는 사건의 확률 합은
]
$ (A 2^k)/L + exp(-A) + 7 A 2^k exp(-(B 2^(-k))/8). $
#t[
Use Markov's inequality and Poisson thinning. By the first two factorial moments, the expected number of ordered pairs of distinct symbol copies in a common orbit is at most
][
이하다. 마르코프 부등식과 푸아송분포의 분할 성질을 썼다. 1차와 2차 계승 모멘트를 쓰면 같은 궤도에 놓인 서로 다른 사본의 순서쌍 수의 기댓값은
]
$ ((A 2^k)^2+A 2^k) B^2 (max_i d_i)/M=O(2^(-2k)). $
#t[
Outside these failures, $sigma^h$ moves every label in at least one block by coprimality. Each row at $h$ has a label in that block absent from all rotated rows at zero. There is a row at zero, so (11) fails.
][
이하다. 위 사건들이 일어나지 않으면 서로소 조건에 의해 $sigma^h$가 어떤 한 묶음 안의 모든 기호를 바꾼다. 시점 $h$의 각 행에는 그 묶음의 기호가 있고, 이 기호는 시점 0의 행들을 치환해도 나타나지 않는다. 시점 0에는 행이 있으므로 식 (11)은 성립하지 않는다.
]

#pagebreak()
#sec(11,[Excluding short returns],[짧은 순환의 배제])
#t[
An arc between originals follows a strict partial order. Hence every nonempty closed walk uses a final arc, the last type in Section 9. Count shifts by traversals of final arcs with multiplicity. Read the walk cyclically from any visited original. Each shift then takes $R$ arcs, of which only the last changes the profile.
][
기준 정점 사이의 간선은 엄격한 부분 순서를 따른다. 따라서 길이가 양수인 닫힌 보행에는 반드시 9절 표의 마지막 종류인 끝 간선이 있다. 이 간선을 지난 횟수로 이동 수를 세되 반복도 센다. 방문한 기준 정점 어디서든 보행을 시작해 한 바퀴 돈다. 한 번 이동할 때마다 간선 $R$개를 지나며 마지막 간선에서만 기록이 바뀔 수 있다.
]
#t[
If the walk uses $1<=h<T$ shifts, its starting profile $x$ satisfies (11). Track $x(0)$ at the index given by the number of completed shifts. A direct arc preserves the comparison. A shift advances this index by one and applies $sigma$ to both sides of the comparison by the coupling in Section 9. Transitivity gives (11) on return. Thus all visited originals have exceptional profiles. The same holds at their internal path vertices.
][
이동 수가 $1<=h<T$라면 출발 기록 $x$는 식 (11)을 만족한다. $x(0)$을 추적하면서 마친 이동 수를 시점으로 쓴다. 기준 정점 사이의 간선은 비교 관계를 보존한다. 한 번 이동하면 9절의 결합분포에 의해 시점이 하나 늘고 비교 양쪽에 $sigma$가 작용한다. 돌아왔을 때 추이성을 쓰면 식 (11)을 얻는다. 따라서 방문한 기준 정점과 그 경로의 내부 정점은 모두 예외 기록을 가졌다.
]
#sub([Copying the exceptional vertices],[예외 정점의 복제])
#t[
Give each vertex with an exceptional profile $T$ copies indexed modulo $T$. If both endpoints of an arc have copies, join equal indices except on final arcs, where the index advances by one. If just one endpoint has copies, use every copy. Divide the cost equally over the $T$ new arcs. Leave other arcs unchanged. Each endpoint marginal is uniform on the copies. The graph stays simple.
][
예외 기록을 가진 정점마다 $T$개로 복제하고 번호는 $T$로 나눈 나머지로 쓴다. 양 끝을 모두 복제한 간선은 같은 번호끼리 잇되 끝 간선에서만 번호를 하나 올린다. 한쪽만 복제했다면 모든 사본을 쓴다. 비용은 새 간선 $T$개에 똑같이 배분한다. 나머지 간선은 그대로 둔다. 양 끝에서 각각 비용이 사본 사이에 균등하게 나뉘고 그래프는 단순하다.
]
#t[
Every cycle projects to a closed walk. With fewer than $T$ shifts the entire cycle would stay on copied vertices, so the index would advance by a positive amount below $T$ and could not return. Thus the girth is at least $T R=k W$.
][
어떤 순환도 원래 그래프에 투영하면 닫힌 보행이 된다. 이동이 $T$번 미만이라면 복제한 정점만 지나므로 번호 증가량은 양수이고 $T$ 미만이다. 따라서 돌아올 수 없다. 최단 순환의 길이는 $T R=k W$ 이상이다.
]
#sub([Projecting a cut],[절단의 투영])
#t[
Let $f(y)$ be the fraction selected among copies of an old vertex $y$, counting an unchanged vertex once. The new volume fraction is $p=EE_(pi_*) f$. An arc $y z$ contributes at least $c_(y z)(f(y)-f(z))_+$ to the exits. With $p_t=pi_* {f>t}$ their cost is therefore at least
][
이전 정점 $y$의 사본 중 선택한 비율을 $f(y)$라 하자. 복제하지 않은 정점은 하나로 센다. 새 부피 비율은 $p=EE_(pi_*) f$이다. 간선 $y z$가 절단에 기여하는 비용은 $c_(y z)(f(y)-f(z))_+$ 이상이다. $p_t=pi_* {f>t}$로 두면 총비용은
]
$ sum_(y z) c_(y z)(f(y)-f(z))_+ = integral_0^1 C_({f>t}) dif t >= c integral_0^1 H(p_t) dif t. quad (12) $
#t[
The integral of entropy is unchanged by replacing $f$ by $1-f$, by symmetry and $t mapsto 1-t$, ignoring finitely many thresholds.
][
이상이다. 마지막 적분에서 $f$를 $1-f$로 바꿔도 값이 같다. 유한 개 경계값을 제외하고 $t$를 $1-t$로 바꾼 뒤 대칭성을 쓰면 된다.
]

#sub([How much entropy remains],[복제 후 남는 엔트로피])
#t[
Suppose the mass copied is at most $eta=o(1)$, with $ln T=O(ln(1/eta))$. Here $eta=2^(-k/2)$ suffices by Section 10 and the extra $m/W$ from direct arcs. Assume $0<p<=1/2$ to estimate the integral. Since positive fractions are at least $1/T$ and $f$ is binary off the copied vertices,
][
복제 대상의 부피 비율이 $eta=o(1)$ 이하이고 $ln T=O(ln(1/eta))$라 하자. 여기서는 10절과 기준 정점 사이의 간선이 더하는 $m/W$를 고려해 $eta=2^(-k/2)$로 두면 된다. 적분을 추정할 때 $0<p<=1/2$로 가정한다. 양수인 비율은 $1/T$ 이상이고 복제하지 않은 정점에서 $f$는 0이나 1이므로
]
$ p_t <= min(T p, p+eta), quad 0<=t<1. $
#t[
For positive $p_t$ this gives $ln(1/p_t)>=c ln(1/p)$. If $p>=eta$, use $p_t<=2p$ up to $p=1/4$ and $p_t<=3/4$ thereafter. For $p<eta$ use $p_t<=2eta$ and $ln(1/p)<=ln(1/p_t)+ln T$. Integrating $p_t ln(1/p_t)$ gives a lower bound $c p ln(1/p)>=c' H(p)$. The constant sets are immediate.
][
이다. $p_t>0$이면 $ln(1/p_t)>=c ln(1/p)$이다. $p>=eta$이면 $p<=1/4$까지는 $p_t<=2p$를 쓰고 그 뒤에는 $p_t<=3/4$를 쓴다. $p<eta$이면 $p_t<=2eta$와 $ln(1/p)<=ln(1/p_t)+ln T$를 쓴다. $p_t ln(1/p_t)$를 적분하면 $c p ln(1/p)>=c' H(p)$라는 하한을 얻는다. 공집합과 전체에서도 성립한다.
]

#pagebreak()
#sec(12,[Integral costs and circulation],[정수 비용과 순환류])
#t[
We verify the near-balance conditions of Section 4. All costs after copying are at least $W^(-1/10)/T>=W^(-1/5)$ by (10). Multiply each by $W^2$ and round up. The smallest new cost is at least $W^(9/5)$. The ratios of new to old costs are uniformly $W^2 (1+o(1))$. Each side's normalized volume thus changes by a factor $1+o(1)$ for nontrivial cuts. By concavity and symmetry of $H$, (12) still gives the required expansion, since $H(p)>= c F_1 (p)$.
][
4절의 균형에 가까운 경우를 확인한다. 식 (10)에 의해 복제 후 모든 비용은 $W^(-1/10)/T>=W^(-1/5)$이다. 각각 $W^2$을 곱하고 올림하면 최소 비용이 $W^(9/5)$ 이상이다. 모든 비용에 곱한 비율은 균일하게 $W^2 (1+o(1))$이다. 양쪽이 비어 있지 않은 절단에서 각 쪽의 부피 비율에는 $1+o(1)$이 곱해진다. $H$의 오목성과 대칭성, $H(p)>=c F_1 (p)$에 의해 식 (12)가 주는 확장률은 상수배 이내로 유지된다.
]
#sub([Sizes],[크기 추정])
#t[
The vertices number between $R$ and $T R abs(domain)$. The arc count bounds the rounding error. In particular
][
정점 수는 $R$ 이상 $T R abs(domain)$ 이하이다. 올림 오차의 합은 간선 수 이하다. 특히
]
$ 0<=V-W^3<=W^2 m + O(T R abs(domain)^2)<=W^(23/10). $
#t[
Here $m<=abs(domain)^2/delta$ and $1/delta= W^(o(1))$. All outgoing costs at originals together, including their copies, sum to at most
][
이다. $m<=abs(domain)^2/delta$이고 $1/delta=W^(o(1))$임을 썼다. 모든 기준 정점과 그 사본에서 나가는 비용의 합은
]
$ W^2 (m+1/delta)+2T abs(domain)^2<=W^(23/10). $
#t[
The same estimate holds for incoming costs. At each internal vertex either sum is at most $W^2/delta+T abs(domain)+1$. This gives the size conditions and $k=Theta(ln ln V)$.
][
이하다. 들어오는 비용도 마찬가지다. 내부 정점 하나에서 들어오거나 나가는 비용의 합은 각각 $W^2/delta+T abs(domain)+1$ 이하다. 따라서 크기 조건과 $k=Theta(ln ln V)$가 성립한다.
]
#sub([Balancing the shifts],[이동 간선의 균형])
#t[
There is a coupling $Q$ from $nu$ to $mu$ on pairs $y prec.eq x$. Add independent births to reach intensity one and thin the existing symbol copies independently by the factor $2^(-delta)$ at zero. Give new births their required marks. These operations preserve the comparison, also at overflow.
][
$y prec.eq x$인 쌍에만 양의 확률을 주는 $nu$에서 $mu$로의 결합분포 $Q$를 만든다. 행을 독립으로 추가해 세기를 1로 맞춘다. 기존 기호 사본은 시점 0에 각각 독립으로 $2^(-delta)$의 확률로 남긴다. 새 행에는 정해진 분포로 표지를 준다. 행 수가 한도를 넘어도 이 조작은 비교 관계를 보존한다.
]

#t[
Before copying, put full flow on the shift arcs. At original $x$ the incoming and outgoing totals are $nu(x)/delta$ and $mu(x)/delta$. Send $Q(y,x)/delta$ directly from $y$ to $x$ if distinct. The diagonal cancels. This respects the costs in Section 9 and gives a circulation of total at least $W$. Divide the flow among copies as for the costs. Uniform marginals preserve balance. Scaling gives feasible flow of total at least $W^3$.
][
복제 전 이동 간선에 비용만큼 흐르게 하면 기준 정점 $x$에서 유입량과 유출량은 $nu(x)/delta$, $mu(x)/delta$이다. 서로 다른 $y,x$에 대해 $y$에서 $x$로 직접 $Q(y,x)/delta$를 보낸다. 대각선 항은 상쇄된다. 이 순환류는 9절의 비용 이하이고 총량은 $W$ 이상이다. 복제 시 비용처럼 흐름을 나눈다. 각 끝의 주변분포가 균등하므로 균형이 유지된다. 비용을 늘린 뒤에는 총량 $W^3$ 이상을 흘릴 수 있다.
]

#t[
Fractional arcs, viewed as undirected, cannot have degree one by balance. On a cycle of them adjust with signs from a traversal, choosing the sign that does not reduce total flow. Stop at the next integer on any arc. This preserves feasibility and removes a fractional arc. Repetition gives $Z>=W^3>=(1-W^(-1/2))V$.
][
흐름이 정수가 아닌 간선만 무향으로 보면 균형에 의해 차수 1인 정점이 없다. 그중 한 순환의 진행 방향으로 부호를 정하고 총량이 줄지 않는 쪽으로 조정한다. 어느 간선이든 다음 정수에 닿으면 멈춘다. 제약을 지키면서 정수가 아닌 간선이 줄어든다. 반복하면 $Z>=W^3>=(1-W^(-1/2))V$를 얻는다.
]

#pagebreak()
#sec(13,[A balanced input with $alpha=1$],[지수 1에서 균형을 맞춘 입력])
#t[
We start a separate construction. A vertex records $m$ integer coordinates. A long step permutes them and increases each by at most one. Short steps can only decrease a coordinate. The distribution below guarantees substantial flow across cuts. Unusually large coordinates will rule out short returns.
][
별도 구성을 시작한다. 정점 하나는 정수 좌표 $m$개를 기록한다. 긴 이동은 좌표를 치환하면서 각각을 최대 1만큼 올린다. 짧은 이동은 한 좌표만 낮춘다. 아래 분포로 절단을 가로지르는 흐름의 양을 확보한다. 값이 큰 좌표들이 짧은 순환을 막는다.
]
#sub([A distribution on one coordinate],[한 좌표의 분포])
#t[
Take a large odd integer $r$, $m=3r+3$, $eta=m^(-2)$, $L=ceil((ln ln m)/eta)$ and $W=m/eta$. For $0<=j<=L$, put
][
큰 홀수 $r$에 대해 $m=3r+3$, $eta=m^(-2)$, $L=ceil((ln ln m)/eta)$, $W=m/eta$로 둔다. $0<=j<=L$에서
]
$ u_j=ceil(m^10 exp(-exp(j eta))), quad P=sum_(i=0)^L u_i, quad p_j=u_j/P, $
$ a_j=min(1,(j+1)/m,(L-j)/m), quad a_(-1)=0. $
#t[
The ceiling changes each weight by relative $O(m^(-8))$, since $exp(-exp(L eta))>=m^(-2)$. The ratio of an unrounded weight to its successor is in $[1,exp(2eta ln m)]$. Thus $1<=p_(j-1)/p_j<=1+1/m$ for $j>=1$. Also $P=Theta(m^10/eta)$ by summing through $j eta<=1$ for the lower bound and using $exp(-1-j eta)$ for an upper envelope before rounding. Hence $p_L>=c m^(-4)$.
][
로 정한다. $exp(-exp(L eta))>=m^(-2)$이므로 올림에 따른 상대 오차는 $O(m^(-8))$이다. 올림 전 연속한 두 무게의 비는 앞쪽을 분자로 두면 $[1,exp(2eta ln m)]$에 속한다. 따라서 $j>=1$에서 $1<=p_(j-1)/p_j<=1+1/m$이다. $j eta<=1$까지 더해 하한을 얻고 올림 전에 $exp(-1-j eta)$로 위에서 누르면 $P=Theta(m^10/eta)$이다. 따라서 $p_L>=c m^(-4)$이다.
]

#t[
Increment a sample $j$ from $p$ with probability $a_j$, obtaining law $q$. Then $q_j=p_j(1-a_j)+p_(j-1) a_(j-1)$ with the second term omitted at zero. Since $abs(a_j-a_(j-1))<=1/m$,
][
$p$에서 $j$를 뽑고 확률 $a_j$로 1을 더한 결과의 분포를 $q$라 하자. $q_j=p_j(1-a_j)+p_(j-1) a_(j-1)$이며 0에서는 둘째 항을 생략한다. $abs(a_j-a_(j-1))<=1/m$이므로
]
$ 1-2/m<=q_j/p_j<=1+2/m. quad (13) $
#sub([Cutting an interval],[한 좌표를 가르는 절단])
#t[
For $0<=j<L$ write $b_j=sum_(i>j) p_i$. We claim
][
$0<=j<L$에서 $b_j=sum_(i>j) p_i$로 두자. 다음을 보인다.
]
$ H(b_j)<= C (p_j a_j)/eta. quad (14) $
#t[
For $a_j=1$, set $t=exp(j eta)$. Use $exp(-t e^(s eta))<=exp(-t)exp(-t s eta)$ and the rounding bound to get $b_j<=2p_j/(eta t)$. If the right side exceeds one, (14) follows from $H<=ln 2$. Otherwise substitute this upper estimate in $b_j ln(e/b_j)$, increasing in $b_j$. Use $ln((e eta t)/(2 p_j))<=C t$.
][
$a_j=1$이면 $t=exp(j eta)$로 둔다. $exp(-t e^(s eta))<=exp(-t)exp(-t s eta)$와 올림 오차를 쓰면 $b_j<=2p_j/(eta t)$이다. 우변이 1보다 크면 $H<=ln 2$로 충분하다. 아니면 $b_j$에 대해 증가하는 $b_j ln(e/b_j)$에 이 상한을 넣고 $ln((e eta t)/(2p_j))<=C t$를 쓴다.
]

#t[
If $j+1<m$, then $1-b_j<=C(j+1)p_j$ by the ratio estimate. If $L-j<m$, then $b_j<=(L-j)p_j$. Both sides have mass at least $p_L$, so the extra $O(ln m)$ in bounding entropy is absorbed by $1/(m eta)=m$.
][
$j+1<m$이면 연속한 확률의 비를 써서 $1-b_j<=C(j+1)p_j$이다. $L-j<m$이면 $b_j<=(L-j)p_j$이다. 양쪽 확률이 $p_L$ 이상이라 엔트로피를 추정할 때 생기는 $O(ln m)$은 $1/(m eta)=m$으로 충분하다.
]

#pagebreak()
#sec(14,[Increasing and undoing coordinates],[좌표의 증가와 복원])
#t[
Use $mu=p^(⊗ m)$ on $X={0,...,L}^m$ for the product of $m$ independent copies. For any bit $f$ on $X$,
][
분포 $p$를 따르는 좌표 $m$개를 독립으로 뽑아 $X={0,...,L}^m$에서 곱분포 $mu=p^(⊗ m)$를 얻는다. $X$의 지시함수 $f$마다
]
$ H(EE_mu f)<=C/eta sum_(i=1)^m sum_z mu_(-i) (z)sum_(j=0)^(L-1) p_j a_j abs(f(z,j)-f(z,j+1)). quad (15) $
#t[
Here $z$ fixes all coordinates except $i$. By Section 6 applied to both $f$ and $1-f$, it suffices to bound the average entropies with just one coordinate free. On that coordinate the bit is determined by its comparisons to the positions where it changes. Use subadditivity of entropy for the comparisons and (14).
][
이다. $z$는 $i$번째를 제외한 좌표를 고정한다. 6절을 $f$와 $1-f$에 쓰면 한 좌표만 바꿀 때의 평균 엔트로피를 추정하면 된다. 한 좌표에서는 함수값이 바뀌는 위치들을 지났는지 알면 함수값을 알 수 있다. 비교 결과들의 결합 엔트로피는 각각의 엔트로피 합 이하이므로 식 (14)를 적용한다.
]
#sub([A random walk with equal endpoint laws],[출발과 도착의 분포가 같은 보행])
#t[
Let $sigma$ permute coordinates in cycles of lengths $r,r+1,r+2$. Use $X$ as original vertices, each with a private directed path of $m-1$ arcs starting there. Sample $x$ from $mu$, add independent bits $d_i$ of probabilities $a_(x_i)$ given $x$, and put $y=x+d$. Follow the path from $x$, then a final arc to $sigma y$. These $m$ steps form a shift. From $sigma y$ undo the increments one by one in a fixed coordinate order using direct arcs, ending at $sigma x$.
][
길이가 $r,r+1,r+2$인 순환들로 좌표를 치환하는 $sigma$를 잡는다. $X$의 원소를 기준 정점으로 두고 각 정점에서 간선 $m-1$개의 전용 유향 경로를 시작한다. $mu$에서 $x$를 뽑은 뒤 $x$를 고정하고 1일 확률이 $a_(x_i)$인 비트 $d_i$를 독립으로 뽑아 $y=x+d$로 둔다. $x$의 경로를 따라간 뒤 끝 간선을 타고 $sigma y$에 도착한다. 이 $m$단계를 한 번의 이동으로 센다. 그다음 기준 정점 사이의 간선을 써서 고정된 좌표 순서대로 증가분을 하나씩 되돌려 $sigma x$에 도착한다.
]

#t[
Give each arc cost equal to its expected traversal count divided by $eta$. Combine identical arcs and keep positive costs. The graph is simple, the costs balance by the common endpoint law, and the total $V_0$ lies in $[W,2W]$. At a decrement from $j+1$ to $j$ the mass from this coordinate is $p_j a_j$. Other coordinates are independent of law $p$ or $q$, so their joint law is between constant multiples of $mu_(-i)$ by (13). Each cut's outgoing cost equals half its total crossing cost. Thus for any set $U$ with $S=U inter X$ and outgoing cost $b$, (15) gives
][
각 간선을 지나는 횟수의 기댓값을 $eta$로 나눠 비용으로 쓴다. 같은 간선은 합치고 비용이 양수인 간선만 남긴다. 그래프는 단순하고 출발과 도착의 분포가 같아 비용이 균형을 이룬다. 총비용 $V_0$은 $[W,2W]$에 속한다. 좌표 하나를 $j+1$에서 $j$로 되돌릴 때 이 좌표가 기여하는 확률은 $p_j a_j$이다. 나머지 좌표는 독립이고 각각 $p$나 $q$를 따른다. 식 (13)에 의해 이들의 결합분포는 $mu_(-i)$와 상수배 이내로 일치한다. 나가는 비용은 양방향 절단 비용의 절반이다. 따라서 집합 $U$에서 나가는 비용을 $b$, $S=U inter X$로 두면 식 (15)로
]
$ b>= c H(mu(S)). quad (16) $
#t[
Let $pi_0$ denote normalized outgoing volume. Each internal vertex on the path from $x$ contributes $mu(x)/eta$ before normalization. At $x$ the first arc contributes as much, and all decrements together at most $C m mu(x)/eta$ by the same product estimate and $p_(j-1) a_(j-1)<=2p_j$. Thus $pi_0$ projected to starting vertices is at most $C mu$ pointwise, and each vertex has mass at least $(min_x mu(x))/(2m)$.
][
를 얻는다. 정규화한 진출 부피를 $pi_0$라 하자. $x$의 경로에서 내부 정점 하나의 정규화 전 부피는 $mu(x)/eta$이다. $x$의 첫 간선도 그만큼 기여한다. $x$에서 나가는 감소 간선의 기여는 같은 곱분포 추정과 $p_(j-1) a_(j-1)<=2p_j$로 $C m mu(x)/eta$ 이하다. 따라서 경로의 출발점에 모은 $pi_0$는 각 점에서 $C mu$ 이하이고 각 정점의 질량은 $(min_x mu(x))/(2m)$ 이상이다.
]

#sub([Volume on the paths],[경로의 부피])
#t[
Let $h,q_0$ denote the smaller fractions for $pi_0 (U),mu(S)$ respectively. To have an internal vertex in $U$ when the path starts outside requires an entry, and the path contributes at most $m$ times that arc's cost in internal volume. The reverse comparison uses an exit. Balance and $V_0>=m/eta$ now give
][
$pi_0 (U)$와 $mu(S)$에서 각각 작은 쪽의 비율을 $h,q_0$로 둔다. 밖에서 시작한 경로에 $U$의 내부 정점이 있으려면 들어오는 간선이 필요하다. 경로 내부의 부피는 그 간선 비용의 $m$배 이하다. 반대로 비교할 때는 나가는 간선을 쓴다. 비용 균형과 $V_0>=m/eta$를 쓰면
]
$ h<=C q_0 + eta b. $
#t[
For $h<=2C q_0$ use concavity and (16). Otherwise $H(h)<= h ln(e/h)<= C eta b m ln m<= C' b$, since $p_L>=c m^(-4)$. Thus $b>=c H(pi_0 (U))$.
][
이다. $h<=2C q_0$이면 오목성과 식 (16)을 쓴다. 아니면 $p_L>=c m^(-4)$이므로 $H(h)<=h ln(e/h)<=C eta b m ln m<=C' b$이다. 따라서 $b>=c H(pi_0 (U))$이다.
]

#pagebreak()
#sec(15,[Coordinates preventing a return],[순환을 막는 좌표])
#t[
Set $R=(ln ln m)/2$, $K=floor(R/eta)$. A shift permutes coordinates and increases each by at most one. Direct arcs decrease a coordinate. Any nonempty closed walk must have a shift. If the number $h$ of shifts is below $K$, then, starting at any visited original $x$, the walk gives
][
$R=(ln ln m)/2$, $K=floor(R/eta)$로 둔다. 한 번 이동하면 좌표들이 치환되고 각 값이 최대 1만큼 늘어난다. 기준 정점 사이의 간선은 한 좌표를 낮추므로 길이가 양수인 닫힌 보행은 이동을 포함한다. 이동 수 $h$가 $K$보다 작으면 방문한 기준 정점 $x$ 어디서 시작해도
]
$ x_i<=(sigma^h x)_i + h quad (1<=i<=m). quad (17) $
#t[
Call $x$ exceptional if (17) holds for some $1<=h<K$. Its probability under $mu$ is at most $exp(-m^(2/3))$ for large $m$.
][
이다. $1<=h<K$인 어떤 $h$에서 식 (17)이 성립하면 $x$를 예외로 둔다. $m$이 충분히 크면 $mu$에서 예외일 확률은 $exp(-m^(2/3))$ 이하다.
]
#sub([Independent pairs],[독립인 좌표쌍])
#t[
The three lengths of the cycles of $sigma$ are pairwise coprime since $r$ is odd. Their product exceeds $K$. For fixed $h$, one block of at least $r$ coordinates has no fixed point under $sigma^h$. Taking alternating pairs on each cycle there, dropping one point on odd cycles, gives at least $r/3$ disjoint ordered pairs $(i,j)$ with $(sigma^h x)_i=x_j$. For each pair the event
][
$r$이 홀수이므로 $sigma$의 세 순환 길이는 쌍마다 서로소이고 그 곱이 $K$보다 크다. $h$를 정하면 적어도 한 묶음에서는 $sigma^h$의 고정점이 없고 그 크기는 $r$ 이상이다. 각 순환에서 이웃한 두 좌표씩 겹치지 않게 뽑고 홀수 길이이면 하나를 버린다. 그러면 $(sigma^h x)_i=x_j$인 순서쌍 $(i,j)$가 $r/3$개 이상 나온다. 각 쌍에서
]
$ eta x_j<=1, quad R+2<=eta x_i<=R+3 $
#t[
prevents (17), since $h eta<=R$. Both intervals lie in the scaled support range for large $m$. Summing the masses gives probability at least $c exp(-e^3 sqrt(ln m))>=m^(-1/5)$, since the second interval contains order $1/eta$ indices each of mass at least $c eta exp(-exp(R+3))$. Independence and the union bound give the asserted estimate from $K exp(-r m^(-1/5)/3)$.
][
이면 $h eta<=R$이므로 식 (17)이 성립할 수 없다. 큰 $m$에서 두 구간은 모두 가능한 값의 범위에 들어간다. 두 번째 구간에는 $1/eta$ 차수의 시점이 있고 각각 확률이 $c eta exp(-exp(R+3))$ 이상이다. 합하면 사건의 확률은 $c exp(-e^3 sqrt(ln m))>=m^(-1/5)$ 이상이다. 독립성과 합집합 상한을 쓰면 예외 확률은 $K exp(-r m^(-1/5)/3)$ 이하이므로 원하는 추정이 따른다.
]
#sub([Copying and scaling],[복제와 비용 조정])
#t[
Use $K$ copies for every exceptional original and its private path, exactly as in Section 11, with the final arcs advancing the copy index. Uniform marginals preserve balance. The copied mass is at most $C exp(-m^(2/3))$ by Section 14. Since $ln K=O(ln m)$ the integral argument of Section 11 gives the same cut bound up to constants. By (17) and the copy index, girth is at least $m K$. Strong connectivity follows from the cuts.
][
11절과 같이 예외 기준 정점과 그 전용 경로를 $K$개로 복제하고 끝 간선에서 번호를 하나 올린다. 주변분포가 균등하므로 비용 균형이 유지된다. 14절에 의해 복제 대상의 부피 비율은 $C exp(-m^(2/3))$ 이하다. $ln K=O(ln m)$이므로 11절의 적분 추정이 상수배 이내에서 같은 절단 하한을 준다. 식 (17)과 복제 번호에 의해 최단 순환 길이는 $m K$ 이상이다. 절단 조건으로 강연결성도 얻는다.
]

#t[
Multiply costs by $K(m P)^m$. They become integers by the sampling probabilities. The new total $V$ has $ln V=Theta(m ln m)$, hence $ln V=o(W)$. Use $k=(m K)/W=Theta(ln ln ln V)$.
][
비용에 $K(m P)^m$을 곱한다. 표본 확률의 분모를 보면 모두 정수가 된다. 새 총비용 $V$는 $ln V=Theta(m ln m)$이므로 $ln V=o(W)$이다. $k=(m K)/W=Theta(ln ln ln V)$로 둔다.
]

#pagebreak()
#sec(16,[Balanced inputs for powers below one],[지수 1 미만에서 균형을 맞춘 입력])
#t[
Fix $0<=alpha<1$. Start with $N$ vertices and the arcs of $d=100$ independent uniform permutations, keeping multiplicities. We seek cuts that stay large after all short cycles are removed.
][
$0<=alpha<1$을 고정한다. 정점 $N$개 위에서 순열 $d=100$개를 독립으로 균등하게 뽑아 각 순열이 보내는 대로 간선을 긋는다. 중복 횟수도 센다. 짧은 순환을 모두 없애고도 모든 절단 비용이 큰 경우를 찾는다.
]
#sub([A union bound over small sides],[작은 쪽을 모두 고려한 확률 상한])
#t[
The probability that some set of size $t<=N/2$, $t>=1$, has at most $2t$ exits is at most
][
$1<=t<=N/2$를 고정한다. 크기가 $t$인 집합 중 나가는 간선이 $2t$개 이하인 집합이 있을 확률은
]
$ binom(N,t) binom(d t,2t) (t/N)^((d-2)t) <= [ e ((e d)/2)^2 (t/N)^(d-3) ]^t . $
#t[
Indeed choose the set and all but $(d-2)t$ arcs from it. The other arcs must stay inside, and sampling without replacement within a permutation has probability at most the independent estimate. The bracket is bounded away from one on the low side and tends to zero for fixed $t$, so the sum is $o(1)$. Balance handles complements.
][
이하다. 집합을 고르고 거기서 출발하는 간선 중 $(d-2)t$개를 제외할 나머지 간선을 정한다. 제외한 간선은 모두 안에 도착해야 한다. 한 순열에서 비복원 추출로 이 조건을 만족할 확률은 독립으로 뽑을 때 이하다. 대괄호 안은 1보다 작은 상수 이하이고 고정한 $t$에서 0으로 가므로 모두 더하면 $o(1)$이다. 여집합에는 균형을 쓴다.
]
#sub([Short cycles do not meet with high probability],[짧은 순환의 교점])
#t[
Put $c=1/(10ln d)$. Count loops and distinguish permutation arcs. From any one vertex explore forward by breadth-first search to depth $ceil(c ln N)$, exposing each required arc once. There are at most $D_0=ceil(d^(c ln N+3))$ exposures. At each step the conditional probability of hitting an already discovered vertex is at most $(D_0+1)/(N-D_0)$. Two distinct simple cycles of length below $c ln N$ through the start require two such hits, since a rooted discovery tree plus just one extra arc has at most one cycle. The probability over all starts is at most
][
$c=1/(10ln d)$로 둔다. 자기 고리도 순환으로 세고 순열이 다른 간선은 구별한다. 한 정점에서 너비 우선으로 깊이 $ceil(c ln N)$까지 나가는 간선을 따라가며 필요한 간선을 한 번씩만 확인한다. 횟수는 $D_0=ceil(d^(c ln N+3))$ 이하다. 매번 이미 발견한 정점에 도착할 조건부 확률은 $(D_0+1)/(N-D_0)$ 이하다. 시작점을 지나는 길이 $c ln N$ 미만의 서로 다른 두 단순 순환이 있다면 이런 일이 두 번 이상 필요하다. 탐색 트리에 간선을 하나만 더하면 순환이 많아야 하나이기 때문이다. 모든 시작점을 합친 확률은
]
$ N binom(D_0,2) ((D_0+1)/(N-D_0))^2=o(1). $
#t[
Take an outcome satisfying both conclusions. Remove all arcs on short cycles. Each vertex loses at most one incoming and one outgoing arc, equally. All cuts cost at least the smaller vertex count.
][
이하다. 두 조건이 모두 성립하는 경우를 택해 짧은 순환에 속한 간선을 모두 지운다. 각 정점이 잃는 두 방향의 간선 수는 같고 1 이하다. 모든 절단 비용은 작은 쪽 정점 수 이상이다.
]
#sub([Replacing arcs by paths],[간선을 경로로 교체])
#t[
Replace each arc separately by a private path of length $r=ceil((ln N)^3)$. The new simple graph has $V=Theta(N r)$ arcs and girth at least $c r ln N$. For a cut of cost $b$, its projection to the original vertices costs at most $b$. The side with fewer original vertices has volume at most $r(d+1)b$. At most $d b$ paths start on that side. Other paths contributing an interior vertex there must cross, and either direction costs $b$. This proves strong connectivity. Use
][
각 간선을 길이 $r=ceil((ln N)^3)$인 전용 경로로 바꾼다. 새 단순 그래프의 간선 수는 $V=Theta(N r)$이고 최단 순환 길이는 $c r ln N$ 이상이다. 비용이 $b$인 절단을 원래 정점에 투영하면 비용은 $b$ 이하다. 원래 정점이 적은 쪽의 부피는 $r(d+1)b$ 이하다. 여기서 시작하는 경로가 $d b$개 이하이고 다른 경로가 이쪽에 내부 정점을 두려면 절단을 건너야 한다. 두 방향 비용은 각각 $b$다. 따라서 강연결이다. 이제
]
$ W=ceil(r ln^alpha (e V)), quad k=(c r ln N)/W. $
#t[
Since positive $q$ is at least $1/V$, this gives Section 4 with $k=Theta((ln V)^(1-alpha))$.
][
로 둔다. $q>0$이면 $q>=1/V$이므로 $k=Theta((ln V)^(1-alpha))$인 4절의 조건을 얻는다.
]

#pagebreak()
#sec(17,[An inequality for two independent inputs],[두 독립 입력에 대한 부등식])
#t[
For all three inputs we must compare any cut to one using entire copies of the graph. The coefficient one on the first expectation in (18) is essential.
][
세 입력 모두에서 임의의 절단과 그래프의 복사본을 통째로 고르는 절단을 비교해야 한다. 식 (18)에서 첫 기댓값의 계수가 정확히 1인 점이 중요하다.
]
#thm(t[Lemma 5][보조정리 5],t[
Let $f(X,Y)$ be a bit of independent finite inputs. Put $p=EE f$, $p_x=EE_Y f(x,Y)$ and $t_y=EE_X f(X,y)$. For every function $F$ allowed at $alpha$,
][
유한한 값만 갖는 독립 입력 $X,Y$와 지시함수 $f(X,Y)$를 택한다. $p=EE f$, $p_x=EE_Y f(x,Y)$, $t_y=EE_X f(X,y)$로 둔다. 지수 $alpha$에서 허용하는 모든 함수 $F$에 대해
] + [
$ F(p)<=EE_X F(p_X)+K EE_Y F_alpha (t_Y). quad (18) $
])
#t[
Use the observation
][
먼저 다음을 관찰한다.
]
$ EE_X abs(p_X-p)<= EE abs(f-t_Y)=EE_Y 2 t_Y (1-t_Y). $
#t[
This suffices for $alpha=0$ since both allowed functions are Lipschitz. For $0<alpha<=1$, set $u(t)=t ln^alpha (e/t)$ with $u(0)=0$ and $Phi=-u$. We use the convexity criterion for generalized entropies as in Chafaï #link(<chafai>)[[5]], giving the calculation here.
][
$alpha=0$이면 두 함수 모두 립시츠 연속이므로 이 부등식으로 충분하다. $0<alpha<=1$에서 $u(t)=t ln^alpha (e/t)$, $u(0)=0$, $Phi=-u$로 둔다. Chafaï #link(<chafai>)[[5]]의 일반화된 엔트로피에 대한 볼록성 기준을 적용한다. 계산은 아래와 같다.
]
#sub([Convexity of a functional],[범함수의 볼록성])
#t[
For a random variable $h$ with values in $(0,1)$ the second derivative of $EE Phi(h)-Phi(EE h)$ in direction $z$ is
][
$(0,1)$에 값을 갖는 확률변수 $h$에서 $EE Phi(h)-Phi(EE h)$를 방향 $z$로 두 번 미분하면
]
$ EE[Phi''(h) z^2]-Phi''(EE h)(EE z)^2. $
#t[
This is nonnegative by Cauchy-Schwarz if $1/Phi''$ is concave. Put $b=1-alpha$, $l=ln(e/t)$, $w(l)=l^(1+b)/(l+b)$. Then
][
이다. $1/Phi''$이 오목하면 코시와 슈바르츠의 부등식으로 이 값이 음이 아님을 얻는다. $b=1-alpha$, $l=ln(e/t)$, $w(l)=l^(1+b)/(l+b)$로 두면
]
$ 1/(Phi''(t))=(t w(l))/alpha, quad (dif^2)/(dif t^2) (1/(Phi''(t)))=(w''(l)-w'(l))/(alpha t). $
#t[
For $b=0$ the function $w$ is constant. Otherwise $w'(l)=(b l^b (l+1+b))/(l+b)^2>0$, with logarithmic derivative $b/l+1/(l+1+b)-2/(l+b)<=1$. Thus $w''<=w'$. Extend convexity to the endpoints by continuity.
][
이다. $b=0$이면 $w$는 상수다. 그 밖에는 $w'(l)=(b l^b (l+1+b))/(l+b)^2>0$이고 그 로그의 도함수는 $b/l+1/(l+1+b)-2/(l+b)<=1$이다. 따라서 $w''<=w'$이다. 연속성으로 양 끝에서도 볼록성을 얻는다.
]
#sub([From convexity to (18)],[볼록성에서 식 (18)로])
#t[
Conditional decomposition and convexity as in Section 6, now for this functional, apply to $f$ and $1-f$. With $D(t)=u(t)+u(1-t)-1$ we get
][
6절과 같이 조건부 분해와 볼록성을 이 범함수에 써서 $f$와 $1-f$에 적용한다. $D(t)=u(t)+u(1-t)-1$로 두면
]
$ D(p)<= EE_X D(p_X)+EE_Y D(t_Y). $
#t[
We have $0<=D<=F_alpha$ since $u$ is concave and increasing with $u(1)=1$. Also $F-D$ is uniformly Lipschitz. For $F_alpha$ differentiate the larger-side term, whose argument is at least half. At $alpha=1$ we have $D=H$ and $phi=F_1-q$. Thus the initial observation gives (18).
][
이다. $u$가 오목한 증가함수이고 $u(1)=1$이라 $0<=D<=F_alpha$이다. 또 $F-D$의 립시츠 상수는 지수에 무관하게 유계다. $F_alpha$에서는 큰 쪽 항의 인수가 절반 이상이므로 미분하면 된다. $alpha=1$이면 $D=H$, $phi=F_1-q$이다. 따라서 처음 부등식으로 식 (18)을 얻는다.
]

#pagebreak()
#sec(18,[A cyclic coordinate and a cut estimate],[순환 좌표와 절단 비용])
#t[
Use any input from Section 4. Local symbols from the input proofs will be reused. In $G^+$ the vertices are $(x,i)$ with $i$ modulo $W$. We call $i$ the phase. For each arc $x y$ of $G$ add the two arcs to $(y,i+j)$ from $(x,i)$, $j=1,2$, each of cost $c_(x y)$. Lifting the circulation in the same way gives total $2W Z$ and normalized outgoing law
][
4절의 입력 중 하나를 쓰고 앞의 개별 구성에서만 쓴 기호는 새로 정의한다. $G^+$의 정점은 $(x,i)$이며 순환 좌표 $i$는 $W$로 나눈 나머지다. $G$의 간선 $x y$마다 $(x,i)$에서 $(y,i+j)$로 가는 간선을 $j=1,2$에 대해 한 개씩 넣고 비용은 각각 $c_(x y)$로 둔다. 순환류도 같은 방법으로 옮긴다. 총량은 $2W Z$이고 정규화한 진출량의 분포는
]
$ rho(x,i)=z_x/(W Z). $
#t[
Let $C^+(S)$ be outgoing cost in $G^+$. We claim
][
이다. $G^+$에서 집합 $S$를 나가는 비용을 $C^+(S)$로 쓸 때 다음을 보인다.
]
$ F_alpha (rho(S))<=K (C^+(S))/V. quad (19) $
#sub([Two estimates from the two increments],[두 보폭으로 얻는 부등식])
#t[
Let $p_x$ be the fraction of phases at $x$ in $S$, and $S_t={x:p_x>t}$. Each matching over one old arc has uniform endpoint marginals. Hence
][
$x$에서 $S$에 속하는 순환 좌표의 비율을 $p_x$라 하고 $S_t={x:p_x>t}$로 둔다. 원래 간선의 양 끝을 각 보폭으로 연결한 매칭은 양쪽에서 균등하다. 따라서
]
$ C^+(S)>=2 W sum_(x y) c_(x y) (p_x-p_y)_+ = 2 W integral_0^1 C(S_t) dif t. quad (20) $
#t[
If $0<p_x<1$, the membership bit $f(x,i)$ changes at least twice around the circle. Insert $f(y,i+2)$ between $f(x,i)$ and $f(x,i+1)$ in the absolute difference. Multiply by $z_(x y)$ and sum over phases and old arcs. The two increments count each lifted arc once. Entering and leaving circulation are equal and each at most $C^+(S)$. Thus
][
이다. $0<p_x<1$이면 지시함수 $f(x,i)$는 한 바퀴 돌며 두 번 이상 바뀐다. $f(x,i)$와 $f(x,i+1)$의 차의 절댓값을 $f(y,i+2)$를 거쳐 두 항으로 나눈다. $z_(x y)$를 곱해 모든 좌표와 간선에 대해 더한다. 두 보폭 덕분에 새 간선이 한 번씩 세어진다. 들어오고 나가는 순환류는 같고 각각 $C^+(S)$ 이하다. 따라서
]
$ 2 sum_(x: 0<p_x<1) z_x <= 2 C^+(S). $
#t[
Apply (18) with $F_alpha$ to the bit $one_(p_X > T)$, taking uniform $T$ on $[0,1]$ as first input and independent $X$ of law $z_x/Z$ as second. Partition $[0,1]$ at the finitely many fractions. The second term is bounded by the preceding estimate since $Z$ is comparable to $V$. In the first term use $z_x/Z<=2v_x/V$ on both sides, and monotonicity and concavity in the smaller fraction. This gives $F_alpha (z(S_t)/Z)<=2 F_alpha (v(S_t)/V)$. Apply (20) and Section 4 to prove (19).
][
이다. $[0,1]$의 균등한 $T$를 첫 입력, 분포 $z_x/Z$의 독립인 $X$를 둘째 입력으로 삼아 $one_(p_X > T)$에 식 (18)을 $F_alpha$로 적용한다. 구간은 유한 개의 비율에서 나누면 된다. $Z$와 $V$는 같은 차수이므로 둘째 항은 바로 위 부등식으로 처리한다. 첫 항에는 $z_x/Z<=2v_x/V$를 양쪽에 쓰고 작은 쪽 비율에 대한 단조성과 오목성을 적용한다. 그러면 $F_alpha (z(S_t)/Z)<=2 F_alpha (v(S_t)/V)$이다. 식 (20)과 4절을 적용하면 식 (19)를 얻는다.
]
#sub([A change in the projected law],[투영한 분포의 변화])
#t[
For near balance let $lambda$ be a probability law within $O(W^(-1/2))$ of $z_x/Z$ in total variation. Write $lambda^+$ for its product with uniform phase. Then
][
균형에 가까운 경우 분포 $lambda$와 $z_x/Z$의 총변동 거리가 $O(W^(-1/2))$라고 하자. $lambda$에 균등한 순환 좌표를 독립으로 붙인 분포를 $lambda^+$라 쓰면
]
$ (ln V) abs(lambda^+(S)-rho(S))<=K (C^+(S))/V. quad (21) $
#t[
Indeed integrate the discrepancies on $S_t$. On a nontrivial cut $W^(-1/2) ln V=o(W C(S_t)/V)$ by the minimum cost. On trivial cuts the discrepancy vanishes. Use (20). Under balance we need (21) only for $lambda^+=rho$.
][
이다. $S_t$에서의 차를 적분한다. 양쪽이 비어 있지 않으면 최소 비용 조건으로 $W^(-1/2) ln V=o(W C(S_t)/V)$이고 한쪽이 비면 차이가 없다. 이제 식 (20)을 쓴다. 균형이 맞는 경우에는 $lambda^+=rho$일 때만 식 (21)을 쓴다.
]

#pagebreak()
#sec(19,[Routing two paths per vertex],[정점마다 경로 두 개를 보내는 망])
#t[
We need to control the number of arcs in a cut that can disappear when we replace a vertex by a network. The factor two in the next lemma will leave a strict margin when comparing minimizers.
][
한 정점을 연결망으로 바꿀 때 절단에서 빠질 수 있는 간선 수를 제한해야 한다. 다음 보조정리에서 정점당 경로 두 개를 확보하면 최소 비율을 비교할 때 엄격한 부등식을 얻을 수 있다.
]
#thm(t[Lemma 6][보조정리 6],t[
Put $j=ceil(4 log_2 V)$ and $J=4j-2$. For each width $h>=4$ with $2h<=V^4$, there is a simple network with $J+1$ levels of $h$ vertices. Between consecutive levels each vertex on the left sends two arcs forward and each on the right receives two. Attach two input ports to each first vertex and two output ports to each last vertex. Every bijection between the $2h$ inputs and $2h$ outputs can be routed by arc-disjoint paths.
][
$j=ceil(4log_2 V)$, $J=4j-2$로 둔다. $h>=4$, $2h<=V^4$이면 각 단에 정점이 $h$개씩 있는 $J+1$단 단순 연결망이 존재한다. 연속한 두 단에서 왼쪽의 각 정점은 오른쪽으로 간선 두 개를 보내고 오른쪽의 각 정점은 두 개를 받는다. 첫 단의 정점마다 입력 단자 두 개를, 끝 단의 정점마다 출력 단자 두 개를 둔다. 입력과 출력 각각 $2h$개 사이의 어떤 일대일 대응도 간선을 공유하지 않는 경로로 연결할 수 있다.
])
#sub([Pairing the wires],[연결선의 짝])
#t[
We give a version of a rearrangeable switching network of the kind studied by Beneš #link(<benes>)[[6]]. A stage pairs wires, allowing each pair to swap its two values or leave them in place. First allow partial pairings, with unmatched wires unchanged.
][
Beneš #link(<benes>)[[6]]가 연구한 순열 연결망의 한 형태를 구성한다. 각 단에서 연결선을 둘씩 짝지어 각 쌍의 두 값을 바꾸거나 그대로 둔다. 처음에는 짝이 없는 선도 허용하고 그 선의 값은 바꾸지 않는다.
]

#t[
By induction, $2j$ fixed stages suffice to realize every permutation on $1<=l<=2^j$ wires. For $l=1$ leave the wire alone. Otherwise use identical pairings at the first and last stages with at most one singleton. Split the intermediate wires into two groups, taking one member per pair in each and putting the singleton in the first group. Recurse on the two groups in parallel for the intervening $2j-2$ stages.
][
연결선이 $1<=l<=2^j$개일 때 고정된 $2j$단으로 모든 순열을 실현할 수 있음을 귀납법으로 보인다. $l=1$이면 그대로 둔다. 아니면 첫 단과 끝 단에서 같은 짝을 쓰고 홀로 남는 선은 하나 이하로 한다. 중간의 선을 두 무리로 나눈다. 각 쌍에서 하나씩 두 무리에 보내고 홀로 남은 선은 첫 무리에 넣는다. 사이의 $2j-2$단을 두 무리에서 각각 재귀적으로 구성한다.
]

#t[
For a prescribed permutation, make a bipartite multigraph joining input groups of size one or two to output groups of size one or two by one edge per requested match. Degrees are two except possibly one vertex on each side of degree one. Color alternately on its even cycles, including parallel pairs, and on its one path if present. The path has odd length so both end edges can have the first color. This routes each request through its color group using the two recursive permutations. For even total width, complete all partial pairings arbitrarily.
][
주어진 순열의 각 대응마다 시작과 끝의 짝 또는 홀로 남은 선을 잇는 간선을 그어 이분 다중 그래프를 만든다. 양쪽에 하나씩 있을 수 있는 차수 1인 정점을 빼면 모두 차수가 2다. 평행 간선 둘로 된 순환을 포함해 짝수 길이 순환을 번갈아 두 색으로 칠한다. 경로가 있다면 양 끝이 다른 쪽에 있어 길이가 홀수다. 양 끝 간선에 첫 색을 쓰며 번갈아 칠할 수 있다. 색에 따라 두 무리로 보내면 재귀적으로 구한 순열로 대응을 실현한다. 전체 선의 수가 짝수일 때 짝이 없던 선들은 각 단에서 임의로 짝짓는다.
]
#sub([Removing parallel arcs],[평행 간선의 방지])
#t[
On $2h$ wires insert a new pairing between each two consecutive stages, disjoint from both as a set of pairs. Split into equal halves and match across. Forbidding two partners leaves bipartite minimum degree at least $h-2>=h/2$, so Hall's condition holds. These stages may act as identities. Use one vertex per pair and one arc per wire between successive stages. Disjointness makes the graph simple. There are $4j-1$ levels. The switches route the desired paths. Also choose a perfect matching between each two levels by alternation on even cycles. This gives $h$ disjoint paths covering all vertices, which we call tracks.
][
$2h$개 선에서 연속한 두 단 사이마다 양쪽과 짝이 겹치지 않는 단을 하나 넣는다. 선을 반으로 나눠 양쪽을 잇는 매칭을 구한다. 두 상대를 금지해도 이분 그래프의 최소 차수가 $h-2>=h/2$이므로 홀 조건이 성립한다. 새 단은 값을 그대로 보낼 수 있다. 각 쌍을 정점으로 만들고 다음 단까지 선 하나당 간선 하나를 그린다. 짝이 겹치지 않아 단순 그래프가 된다. 단의 수는 $4j-1$이고 각 쌍에서 값을 바꾸는 선택으로 원하는 경로가 정해진다. 또 두 단 사이마다 짝수 순환에서 번갈아 간선을 골라 완전 매칭을 택한다. 이로써 모든 정점을 덮는 서로소 경로 $h$개를 얻는다. 이를 고정 경로라 부른다.
]

#pagebreak()
#sec(20,[The cube of copies],[초입방체의 복사본])
#t[
Take $s=A W$ for a sufficiently large fixed integer $A$ to be chosen, and $m=floor(log_2 V)$. Thus $m/s=o(1)$. Each vertex of the $m$-dimensional cube will have a copy of the following digraph. We call the copy a layer. All new arcs have cost and length one.
][
뒤에서 정할 충분히 큰 정수 $A$를 고정하고 $s=A W$, $m=floor(log_2 V)$로 둔다. 따라서 $m/s=o(1)$이다. $m$차원 초입방체의 각 정점에 다음 그래프를 복제해 두고 각 복사본을 층이라 부른다. 새 간선의 비용과 길이는 모두 1이다.
]
#sub([One block for each phase and vertex],[정점과 순환 좌표에 따른 블록])
#t[
For each $(x,i)$ of $G^+$ use a network as in Section 19 of width $h_x=2s max(u_x,v_x)$. Since $W<=V$, the width conditions hold for large $V$. Use the first vertices as leaves of full binary trees directed from $2s u_x$ input roots. Independently use the last vertices as leaves of trees directed toward $2s v_x$ output roots. All tree vertices except leaves are new. A group of one leaf is its own root. Under balance we need only singletons.
][
$G^+$의 각 $(x,i)$에 대해 19절의 연결망을 폭 $h_x=2s max(u_x,v_x)$로 만든다. $W<=V$라서 $V$가 크면 폭 조건이 맞는다. 첫 단의 정점들을 잎으로 삼아 입력 뿌리 $2s u_x$개에서 잎으로 향하는 정이진 트리를 만든다. 끝 단의 정점들로는 별도로 잎에서 출력 뿌리 $2s v_x$개로 향하는 트리를 만든다. 잎이 아닌 트리 정점은 새로 만든다. 잎 하나인 무리에서는 잎이 곧 뿌리다. 균형이 맞으면 모두 이런 무리다.
]

#t[
For every unit of arc cost in $G^+$ assign $s$ output roots at its source and $s$ input roots at its target, using all roots exactly once. Index each list modulo $s$. Add arcs from each output root to the corresponding input root at the same index and also at the next index. Call them straight and shifted external arcs. For each arc designate as many cost units as its lifted circulation. On every designated unit mark the shifted arcs from the first $m$ indices, one per cube direction.
][
$G^+$의 간선 비용 한 단위마다 출발점에서 출력 뿌리 $s$개, 도착점에서 입력 뿌리 $s$개를 배정한다. 모든 뿌리를 한 번씩 쓴다. 각 목록에 $s$로 나눈 나머지로 번호를 매긴다. 각 출력 뿌리에서 같은 번호와 다음 번호의 입력 뿌리로 각각 간선을 잇는다. 이를 각각 직결 간선과 이동 간선이라 하고 둘을 합쳐 외부 간선이라 부른다. 각 간선의 비용 단위 중 옮겨 온 순환류 크기만큼을 지정한다. 지정한 각 단위의 처음 $m$개 번호에서 나가는 이동 간선에 초입방체의 방향을 하나씩 표시한다.
]
#sub([The marked roots],[표시한 뿌리])
#t[
At each end of a block there are $2m z_x$ roots on marked arcs. Give each a singleton group. Divide the remaining leaves as evenly as possible among the remaining roots. This works by $m/s=o(1)$. Group sizes are $O(R)$, with $R=sqrt(W)$ in near balance by Section 4 and $R=1$ under balance. Repeat all choices identically at each phase. Under balance, assign roots so the tracks of Section 19 carry the marked inputs of each direction onto the marked outputs of that direction. Their counts agree.
][
블록의 양 끝에 표시한 간선과 만나는 뿌리가 각각 $2m z_x$개 있다. 각 뿌리를 잎 하나로 두고 남은 뿌리마다 잎을 최대한 고르게 배분한다. $m/s=o(1)$이라 가능하다. 각 무리의 크기는 $O(R)$이다. 균형에 가까울 때는 4절에 의해 $R=sqrt(W)$이고 균형이 맞으면 $R=1$이다. 모든 순환 좌표에서 같은 선택을 반복한다. 균형이 맞을 때는 19절의 고정 경로가 각 방향의 표시된 입력을 같은 방향의 표시된 출력으로 보내도록 뿌리를 배정한다. 두 쪽 개수가 같아서 가능하다.
]

#t[
From each cube layer redirect each marked arc to its original target in the neighboring layer in the marked direction. Both degrees stay one or two, exactly two under balance. There are no loops or repeated arcs. Every cycle projects to a nonempty closed walk in $G$ with the external arcs as steps. At least $J$ internal steps occur per external one. Thus girth is at least $g_0=k W J$.
][
각 층에서 표시한 간선의 도착점을 표시한 방향의 이웃 층에 있는 같은 정점으로 바꾼다. 두 차수는 1이나 2이고 균형이 맞으면 정확히 2다. 자기 고리와 중복 간선은 없다. 어떤 순환도 외부 간선을 한 걸음씩으로 세면 $G$에서 길이가 양수인 닫힌 보행이 된다. 외부 간선 하나마다 내부 간선이 $J$개 이상 필요하므로 최단 순환 길이는 $g_0=k W J$ 이상이다.
]

#pagebreak()
#sec(21,[Projection and volume in a layer],[한 층에서 절단의 투영과 부피])
#t[
Keep the full layers over a connected induced subgraph $D$ of the cube, using all arcs between retained vertices. Each layer has $B=Theta(J W s V)$ arcs within it, by the widths, tree sizes and degrees. It sends $2W Z$ arcs to each neighbor. Write
][
초입방체의 연결된 유도 부분 그래프 $D$ 위에서 각 층 전체와 남는 정점 사이의 모든 간선을 취한다. 각 층 내부의 간선 수는 폭과 트리 크기, 차수에 의해 $B=Theta(J W s V)$이다. 이웃 층마다 간선 $2W Z$개를 보낸다. 다음 기호를 쓴다.
]
$ d_b=deg_D b, quad epsilon=(2 W Z)/B, quad w_b=1+epsilon d_b, quad L=sum_(b in D) w_b, quad sigma_b=w_b/L. $
#t[
The current total is $B L$, with $1<=w_b<=2$ for large $W$ as $epsilon=Theta(1/(s J))$. For a proposed cut, let $l_b$ be its exits within layer $b$, and $p_b$ its selected fraction of the outgoing volume $B w_b$ there, including interlayer departures. In each block count first leaves inside the cut by $I$ and last leaves outside by $O$. Define
][
현재 총비용은 $B L$이다. $epsilon=Theta(1/(s J))$이므로 큰 $W$에서 $1<=w_b<=2$이다. 한 절단을 택하고 층 $b$ 안에서 나가는 절단 간선 수를 $l_b$라 한다. 다른 층으로 나가는 간선도 포함한 그 층의 진출 부피 $B w_b$ 중 선택한 비율을 $p_b$로 둔다. 각 블록에서 선택한 첫 단의 잎 수를 $I$, 선택하지 않은 끝 단의 잎 수를 $O$로 두고 다음과 같이 정의한다.
]
$ f_b (x,i)=one_(I>=O), quad S_b={f_b=1}, quad t_b=rho(S_b). $
#sub([Exits inside a block],[블록 내부의 절단])
#t[
At least $2min(I,O)$ network exits occur by Lemma 6. Use both ports of each matched leaf. Any projected exit lost on a straight external arc uses a missing output root in a selected block or an included input root in an unselected block. Each such root costs a tree exit unless its leaves all lie on its own side. Then charge one distinct leaf to $min(I,O)$. As straight arcs use roots only once, we have
][
보조정리 6에서 짝지은 잎의 단자를 둘 다 쓰면 연결망 안의 절단 간선 수는 $2 min(I,O)$ 이상이다. 투영으로 센 간선 중 실제 절단에서 빠지는 직결 간선은 선택한 블록에서 빠진 출력 뿌리 또는 선택하지 않은 블록에 포함된 입력 뿌리를 쓴다. 그런 뿌리마다 트리에서 나가는 간선이 있거나 모든 잎이 뿌리와 같은 쪽에 있다. 후자에서는 서로 다른 잎 하나씩을 $min(I,O)$에서 센다. 직결 간선은 뿌리를 한 번씩만 쓰므로
]
$ s C^+ (S_b)<=l_b. quad (22) $
#t[
The same argument counts at most $l_b$ offending roots. We next prove
][
이다. 같은 논리로 위 뿌리 수의 합도 $l_b$ 이하다. 다음을 보이자.
]
$ F_alpha (t_b)+(ln V) abs(p_b-t_b)<= C l_b/(s V). quad (23) $
#sub([Paths to the next or previous block],[앞뒤 블록까지의 경로])
#t[
The first term follows from (19) and (22). For the second, send one path per vertex forward to the next input root, via its track and a straight external arc. Assign each internal vertex of each input tree a distinct descendant leaf as its route to a track. This works by induction since each full binary subtree has one fewer internal vertex than leaves. From an output tree simply follow the tree to its root and take the straight arc.
][
첫 항은 식 (19)와 (22)에서 따른다. 둘째 항을 위해 각 정점에서 고정 경로와 직결 간선을 따라 다음 입력 뿌리까지 경로를 하나씩 보낸다. 입력 트리의 내부 정점마다 서로 다른 자손 잎을 배정해 그곳에서 고정 경로를 타게 한다. 정이진 부분 트리마다 내부 정점이 잎보다 하나 적어 귀납법으로 가능하다. 출력 트리에서는 뿌리까지 가서 바로 직결 간선을 탄다.
]

#t[
Also form the backward paths to the previous output roots, reversing roles. Always use the same tracks and identical choices in each phase. In both systems give paths the current outgoing degree of their starting vertex as weight. Each track carries $O(J)$ paths, so the load on any arc or endpoint is $O(J R)$ by tree size.
][
역할을 바꿔 앞의 출력 뿌리까지 거슬러 가는 경로도 만든다. 같은 고정 경로를 쓰고 각 순환 좌표에서 똑같이 선택한다. 두 경우 모두 출발점의 현재 진출 차수를 가중치로 준다. 고정 경로마다 $O(J)$개가 지나므로 트리 크기에 의해 간선이나 도착점이 받는 가중치는 $O(J R)$이다.
]

#pagebreak()
#sec(22,[Distribution of the endpoints],[도착점의 분포])
#t[
Divide the weights delivered by the two path systems by $B w_b$. Project endpoints to their blocks. The resulting laws $lambda_+^+$ and $lambda_-^+$ have independent uniform phase by the identical choices. We verify the hypotheses of (21).
][
두 경로 모음에서 도착점이 받은 가중치를 $B w_b$로 나누고 도착점을 블록으로 투영한다. 이를 각각 $lambda_+^+$와 $lambda_-^+$라 쓴다. 모든 순환 좌표에서 같은 선택을 했으므로 이 좌표는 독립이고 균등하다. 식 (21)의 가정을 확인한다.
]
#sub([Near balance],[균형에 가까울 때])
#t[
Set $E=sum_x (u_x-v_x)_+<=V-Z$. Per phase the number of tracks in excess of the input root count, and likewise of the output root count, is $2s E$. Thus at either end at most $4s E$ leaves are in groups of size at least two. In all there are $4s E$ internal tree vertices per phase.
][
$E=sum_x (u_x-v_x)_+<=V-Z$로 둔다. 각 순환 좌표에서 고정 경로의 수는 입력 뿌리 수보다 $2s E$만큼 많고 출력 뿌리에 대해서도 같다. 따라서 한쪽 끝에서 크기가 2 이상인 무리에 속한 잎은 $4s E$개 이하다. 양쪽 트리의 내부 정점은 좌표마다 총 $4s E$개다.
]

#t[
Credit each arrival root with $2(J+1)$ in either system. The error in sum of absolute weights is $O(J W s E+W m Z)$. Indeed, straight arcs match the roots. Apart from the exceptional groups just counted, one root gets a full track. Each exceptional track adds error $O(J)$. The internal tree starts contribute $O(W s E)$. Each network vertex has weight two except possibly last leaves in exceptional groups and up to $2W m Z$ vertices missing a departure in a direction absent at $b$.
][
각 경우에 일단 도착한 뿌리마다 $2(J+1)$을 준다. 오차의 절댓값 합은 $O(J W s E+W m Z)$이다. 직결 간선이 뿌리를 일대일로 연결하므로 위에서 센 예외를 빼면 뿌리 하나에 고정 경로 하나가 대응한다. 예외인 경로당 오차는 $O(J)$이고 트리 내부에서 출발하는 가중치 합은 $O(W s E)$이다. 연결망 정점의 가중치는 끝 단에서 예외 무리에 속한 잎과 $b$에서 빠진 방향으로 갈 수 없는 정점 최대 $2W m Z$개를 빼면 모두 2다.
]

#t[
Hence the relative error is $O(E/V+m/(J s))=O(W^(-1/2))$. The ideal vertex marginals are $u_x/V$ forward and $v_x/V$ backward. Both have total variation distance at most $1-Z/V$ from $z_x/Z$, since both contain mass $z_x/V$. This proves the required approximation.
][
따라서 상대 오차는 $O(E/V+m/(J s))=O(W^(-1/2))$이다. 위의 가중치로 얻는 정점 분포는 순방향에서 $u_x/V$, 역방향에서 $v_x/V$다. 둘 다 $z_x/V$만큼을 공통으로 포함하므로 $z_x/Z$와의 총변동 거리가 $1-Z/V$ 이하다. 이로써 필요한 근사치를 얻는다.
]
#sub([Balance],[균형이 맞을 때])
#t[
Each arrival root gets one track of weight $2(J+1)$, less one if that track loses its marked departure. In both systems each cost unit gets $2s(J+1)-(m-d_b)$ across its $s$ indices, losing one per absent direction. For backward paths use the alignment in Section 20. As all units are designated, both laws equal $rho$.
][
도착한 뿌리마다 가중치 $2(J+1)$의 고정 경로 하나를 받되 그 경로에서 표시한 진출 간선이 빠지면 1을 뺀다. 양쪽 모두 비용 한 단위의 $s$개 번호를 합하면 빠진 방향마다 1씩 줄어 $2s(J+1)-(m-d_b)$가 된다. 역방향에는 20절에서 표시한 뿌리끼리 경로를 맞춘 조건을 쓴다. 모든 단위를 지정했으므로 두 분포 모두 $rho$와 같다.
]
#sub([Finishing (23)],[식 (23)의 결론])
#t[
Forward paths from inside the cut either cross an exit, end at an offending root or end in $S_b$. Apply the backward argument from outside the cut. By the load bound and Section 21,
][
선택한 정점의 순방향 경로는 절단 간선을 지나거나 21절에서 센 잘못된 쪽의 뿌리에서 끝나거나 $S_b$에 닿는다. 선택하지 않은 쪽에서는 역방향으로 본다. 가중치 한도와 21절에 의해
]
$ lambda_-^+ (S_b)-O(J R l_b/B)<=p_b<=lambda_+^+ (S_b)+O(J R l_b/B). $
#t[
Use (21), (22) and $R ln V=O(W)$ to finish (23). In particular, $l_b=0$ implies $p_b=0$ or $1$. Every vertex has an internal departure, so each layer is strongly connected.
][
이다. 식 (21), (22)와 $R ln V=O(W)$를 쓰면 식 (23)을 얻는다. 특히 $l_b=0$이면 $p_b=0$ 또는 $1$이다. 모든 정점에서 층 안으로 나가는 간선이 있으므로 각 층은 강연결이다.
]

#sub([Comparing the denominators],[분모의 비교])
#t[
Write $p=EE_sigma p_b$, $p^*=EE_sigma t_b$ and $P_(x i)=EE_sigma f_b (x,i)$. By (18) with independent inputs $(x,i)$ and $b$, and by (23),
][
$p=EE_sigma p_b$, $p^*=EE_sigma t_b$, $P_(x i)=EE_sigma f_b (x,i)$로 둔다. 독립 입력 $(x,i)$와 $b$에 대한 식 (18)과 식 (23)으로
]
$ F(p)<=EE_rho F(P_(x i))+K EE_sigma [l_b/(s V)]. quad (24) $
#t[
Indeed the denominators of $p$ and $p^*$ divide $W Z B L<=V^20$ for large $V$. Interpolating linearly to the endpoints from distance $V^(-20)$ gives Lipschitz bound $O(ln V)$ to pass from $p^*$ to $p$. At $alpha=1$ we can also use (24) for all other powers and $p(1-p)$ since $F_beta<=F_1$ for $0<=beta<=1$. All constants here are uniform in fixed $A$ for sufficiently large $W$ depending on $A$.
][
를 얻는다. 실제로 $V$가 크면 $p,p^*$의 분모는 $W Z B L<=V^20$의 약수다. 양 끝점에서 거리 $V^(-20)$까지 직선으로 이으면 립시츠 상수가 $O(ln V)$이므로 $p^*$에서 $p$로 옮길 수 있다. $0<=beta<=1$에서 $F_beta<=F_1$이라 $alpha=1$이면 다른 모든 지수와 $p(1-p)$에도 식 (24)를 쓸 수 있다. $A$에 따라 $W$를 충분히 크게 잡으면 여기 상수들은 고정된 $A$에 무관하다.
]

#pagebreak()
#sec(23,[Every minimizing cut uses entire layers],[최소 비율의 절단이 층 전체를 고르는 이유])
#t[
Assume $abs(D)>1$. Fix any function $F$ covered by (24). The best ratio among cuts using entire layers is
][
$abs(D)>1$이라 하고 식 (24)가 적용되는 함수 $F$를 하나 고정한다. 층을 통째로 고르는 절단 중 비율의 최솟값은
]
$ lambda=min_(emptyset!=Q subset.neq D) (epsilon abs(partial_D Q))/(L F(sigma(Q)))<=C_0 epsilon. quad (25) $
#t[
The boundary counts undirected edges. Each has exactly $2W Z$ departures in the required direction. For the upper bound take a varying coordinate. Its boundary is a matching. Both sides have weight at least the size of that matching, and $F(p)>=q/2$. Thus $C_0=2$ works.
][
이다. 경계는 무향 간선 수로 센다. 각 간선에는 원하는 방향의 진출 간선이 정확히 $2W Z$개 있다. 상한에는 값이 하나로 고정되지 않은 좌표를 쓴다. 그 좌표에 따른 경계는 매칭이다. 양쪽 모두 가중치가 매칭 크기 이상이고 $F(p)>=q/2$이므로 $C_0=2$면 된다.
]
#sub([A lower bound on the cost of an arbitrary cut],[임의의 절단에 대한 비용 하한])
#t[
Count interlayer exits first by the projected bits $f_b$. Each such exit absent from the true cut uses a missing output leaf in a selected block or a selected input leaf in an unselected block. Marked roots are singleton leaves, each used at most once per end. Thus losses are bounded by the sum of $min(I,O)$ over blocks. Half the network exits suffice to cover these losses. At least $1/2 sum_b l_b$ remains from the intralayer exits.
][
먼저 층 사이에서 나가는 간선을 투영한 값 $f_b$로 센다. 실제 절단에서 빠지는 간선마다 선택한 블록에서 빠진 출력 잎이나 선택하지 않은 블록에 포함된 입력 잎이 있다. 표시한 뿌리는 잎 하나로 이루어지고 각 끝에서 한 번 이하로 쓰인다. 따라서 빠지는 수는 모든 블록에서 $min(I,O)$를 더한 값 이하다. 연결망 안의 절단 간선 절반으로 이 손실을 메울 수 있다. 층 안에서 센 $1/2 sum_b l_b$개 이상이 남는다.
]

#t[
For each ordered pair $b,b'$ of neighboring layers, replace the target bit $f_(b') (y,i+j)$ by $f_(b') (x,i)$ at the source block in the target layer. Any artificial increase has $f_(b') (x,i)=0$ and $f_(b') (y,i+j)=1$. There is one redirected arc per unit of lifted circulation in this direction. Thus the increase is at most the circulation entering $S_(b')$, equal to the circulation leaving it and at most $l_(b')/s$ by (22).
][
이웃한 층의 순서쌍 $b,b'$마다 도착점의 값 $f_(b') (y,i+j)$를 도착 층의 출발 블록 값 $f_(b') (x,i)$로 바꾼다. 수가 늘려면 $f_(b') (x,i)=0$이고 $f_(b') (y,i+j)=1$이어야 한다. 이 방향에는 옮겨 온 순환류 한 단위마다 층을 바꾼 간선이 하나씩 있다. 따라서 증가는 $S_(b')$에 들어오는 순환류 이하다. 이 양은 나가는 순환류와 같고 식 (22)에 의해 $l_(b')/s$ 이하다.
]

#t[
Now $(x,i)$ contributes the boundary of ${b:f_b (x,i)=1}$ with multiplicity $2z_x$. Divide by $B L$ and apply (25), using zero for trivial boundaries. The true cut cost divided by $B L$ is at least
][
이제 $(x,i)$마다 집합 ${b:f_b (x,i)=1}$의 경계가 $2z_x$배로 세어진다. $B L$로 나누고 식 (25)를 쓴다. 한쪽이 빈 경계는 0을 쓴다. 실제 절단 비용을 $B L$로 나눈 값은 다음 이상이다.
]
$ lambda EE_rho F(P_(x i))+(1/2-m/s) (sum_b l_b)/(B L). quad (26) $
#sub([Strict inequality],[엄격한 부등식])
#t[
Take a fixed integer $A>16 C_0 K$, with $K$ from (24). By (25), $Z<=V$, $w_b<=2$ and $s=A W$,
][
식 (24)의 $K$에 대해 정수 $A>16 C_0 K$를 고정한다. 식 (25)와 $Z<=V$, $w_b<=2$, $s=A W$를 쓰면
]
$ lambda K EE_sigma [l_b/(s V)]<=(4 C_0 K)/A (sum_b l_b)/(B L). $
#t[
If any $l_b>0$, the second term of (26) strictly exceeds this bound for large $W$. By (24) the cut ratio then exceeds $lambda$. Otherwise all layers are taken whole or omitted, by (23). This proves the claim for every tie.
][
이다. $l_b>0$인 층이 있으면 큰 $W$에서 식 (26)의 둘째 항이 이 상한보다 크다. 식 (24)에 의해 절단 비율이 $lambda$를 넘는다. 그렇지 않으면 식 (23)에 의해 각 층을 전부 택하거나 전부 뺀다. 따라서 동률도 모두 처리했다.
]

#pagebreak()
#sec(24,[Proof of Theorem 2],[정리 2의 증명])
#t[
The full graph is strongly connected. Each layer is strongly connected, and adjacent layers communicate in both directions. The number of arcs is $V'=2^m B(1+m epsilon)$. Since both degrees are one or two, $ln n=Theta(ln V)$. Recall $g_0=k W J$. Thus $g_0/(ln n)->infinity$ and $k=Theta(T)$ in each row of Theorem 2.
][
전체 그래프는 강연결이다. 각 층이 강연결이고 이웃한 층 사이에서는 양방향으로 오갈 수 있다. 간선 수는 $V'=2^m B(1+m epsilon)$이다. 양쪽 차수가 1이나 2이므로 $ln n=Theta(ln V)$이다. $g_0=k W J$이므로 $g_0/(ln n)->infinity$이고 정리 2의 각 행에서 $k=Theta(T)$이다.
]
#sub([Cost of every cut],[모든 절단의 비용])
#t[
For the full cube, $sigma$ is uniform. Apply the entropy inequality of Section 6 to the indicator of $Q$ and its complement, with the independent coordinates of a uniform vertex. Conditional on the other bits, the remaining bit contributes $ln 2$ just when its edge crosses. Thus
][
초입방체 전체에서는 $sigma$가 균등하다. 균등하게 뽑은 정점의 독립 좌표를 써서 $Q$와 여집합의 지시함수에 6절의 엔트로피 부등식을 적용한다. 나머지 좌표를 고정하면 한 좌표는 그 방향의 간선이 경계를 지날 때만 $ln 2$를 기여한다. 따라서
]
$ H(abs(Q)/2^m)<=(ln 2) (abs(partial Q))/2^(m-1). $
#t[
Since $F_alpha<=F_1<=C H$, (25) gives $lambda>=c epsilon$ for $F_alpha$. By Section 23 this is a lower bound for all cut ratios. Use $epsilon=Theta(1/(W J))=Theta(T/g_0)$ to get the cut inequality.
][
이다. $F_alpha<=F_1<=C H$이므로 $F_alpha$에 대해 식 (25)에서 $lambda>=c epsilon$을 얻는다. 23절에 의해 모든 절단 비율이 이 이상이다. $epsilon=Theta(1/(W J))=Theta(T/g_0)$를 대입하면 절단 부등식이 나온다.
]
#sub([Cost of the recursive rule],[반복 규칙의 비용])
#t[
After a split along whole layers the new components are full products over the connected induced pieces on each side. No path crossing the split can return. Arcs between components cannot become internal again. Hence Section 23 applies until each layer stands alone. In particular each adjacent pair loses one direction before either layer is split internally. This forces
][
층 전체를 단위로 자르고 나면 양쪽의 연결된 유도 부분마다 그 위의 층 전체로 된 성분이 남는다. 절단을 가로지른 경로는 돌아올 수 없고 성분 사이의 간선이 다시 내부 간선이 될 수 없다. 따라서 각 층이 따로 남을 때까지 23절이 적용된다. 특히 이웃한 두 층 중 어느 한 층의 내부를 자르기 전에 둘 사이 한 방향이 사라진다. 따라서
]
$ ALG>=2W Z m 2^(m-1)=Omega((V' ln n)/(W J)). $
#sub([Cost of breaking cycles],[순환을 끊는 비용])
#t[
Delete every external arc whose phase wraps from a larger representative to a smaller one in $0,dots,W-1$. Each unit of original cost has one wrap for increment one and two for increment two, with $2s$ arcs each in every layer. Redirection preserves phase differences. Blocks are acyclic and any remaining external step increases phase. Thus
][
순환 좌표를 $0,dots,W-1$로 나타내고 큰 값에서 작은 값으로 돌아가는 외부 간선을 모두 지운다. 원래 비용 한 단위마다 보폭 1에서 한 번, 보폭 2에서 두 번 돌아간다. 각각 층마다 $2s$개이고 층을 옮겨도 좌표는 같다. 블록 안에는 순환이 없고 남은 외부 간선은 좌표를 늘린다. 따라서
]
$ OPT<=6s V 2^m=O(V'/(W J)). $
#t[
Conversely, in a topological order after any successful deletions, take a suffix with original outgoing volume between $V'/4$ and $3V'/4$. This exists by the degree bound. Every original exit from the suffix was deleted. The cut inequality gives the reverse bound. Section 2 handles weak diameter. This completes the proof.
][
이다. 거꾸로 모든 순환을 끊은 뒤 위상 순서의 끝에서부터 원래 진출 부피가 $V'/4$ 이상 $3V'/4$ 이하가 되도록 정점을 모은다. 차수 한도로 가능하다. 이 집합을 나가는 원래 간선은 모두 삭제했다. 절단 부등식에서 반대쪽 한도가 나온다. 약한 지름은 2절에서 다뤘으므로 증명이 끝난다.
]

#pagebreak()
#sec(25,[Scope and related work],[결과의 범위와 관련 연구])
#t[
Huang, Ma, Shapira, Sudakov and Yuster #link(<hm>)[[7]] bound the shortest cycle and the minimum feedback arc set of an Eulerian digraph in terms of its order and size. Here the parameters are the outgoing cost of every cut and the length of a shortest directed cycle. The upper bound uses the potential in #link(<bfhl>)[[1]]. Related accounting by smaller sides and by size levels occurs in undirected clustering #link(<kvv>)[[8]], #link(<cc>)[[9]]. We claim no novelty for this accounting.
][
Huang, Ma, Shapira, Sudakov, Yuster #link(<hm>)[[7]]는 오일러 유향 그래프에서 정점 수와 간선 수를 써서 최단 순환과 최소 피드백 간선 집합의 크기를 추정했다. 여기서는 모든 절단에서 나가는 비용과 최단 순환 길이의 관계를 다뤘다. 상한에서는 #link(<bfhl>)[[1]]의 잠재량을 썼다. 무향 그래프의 군집화에서도 작은 쪽과 크기별 단계에 비용을 배분하는 논증을 쓴다 #link(<kvv>)[[8]], #link(<cc>)[[9]]. 이 계산 방법에 대해서는 독창성을 주장하지 않는다.
]

#t[
The examples separate exact recursive minimization from other ways of meeting the diameter requirement. They leave open the best unrestricted loss and the sharp girth bound for $alpha=1$ under exact balance. Small computational checks illustrate the arguments. No proof depends on computation.
][
이 예에서는 비율을 매번 최소화할 때와 순환 좌표를 써서 지름을 줄일 때 비용 차이가 난다. 일반 분해의 최적 손실과 $alpha=1$에서 균형이 정확히 맞을 때의 최적 최단 순환 한도는 구하지 못했다. 작은 예의 계산은 논증을 확인하는 용도다. 증명은 계산에 의존하지 않는다.
]
#sub([References],[참고문헌])
#block[
  #set par(justify:false,leading:.57em,spacing:.76em,hanging-indent:1.65em)
  #set text(font:("Libertinus Serif","New Computer Modern"),size:10.8pt,lang:"en")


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

  \[5\] #h(.28em) Djalil Chafaï. _Entropies, Convexity, and Functional Inequalities._
  Journal of Mathematics of Kyoto University 44 (2004), 325-363.
  #link("https://doi.org/10.1215/kjm/1250283556")[DOI 10.1215/kjm/1250283556].
  #link("https://arxiv.org/pdf/math/0211103v2")[Full text], Section 3.1. <chafai>

  \[6\] #h(.28em) V. E. Beneš. _Optimal Rearrangeable Multistage Connecting Networks._
  Bell System Technical Journal 43 (1964).
  #link("https://doi.org/10.1002/j.1538-7305.1964.tb04103.x")[DOI 10.1002/j.1538-7305.1964.tb04103.x]. <benes>

  \[7\] #h(.28em) Hao Huang, Jie Ma, Asaf Shapira, Benny Sudakov and Raphael Yuster.
  _Large Feedback Arc Sets, High Minimum Degree Subgraphs, and Long Cycles in Eulerian Digraphs._
  #link("https://arxiv.org/pdf/1202.2602v1")[arXiv 1202.2602v1] (2012). <hm>

  \[8\] #h(.26em) Ravi Kannan, Santosh Vempala and Adrian Vetta.
  _On Clusterings: Good, Bad and Spectral._ Journal of the ACM 51 (2004), 497-515.
  #link("https://faculty.cc.gatech.edu/~vempala/papers/jacm-spectral.pdf")[Full text], Theorem 3.1. <kvv>

  \[9\] #h(.26em) Moses Charikar and Vaggos Chatziafratis.
  _Approximate Hierarchical Clustering via Sparsest Cut and Spreading Metrics._
  #link("https://arxiv.org/pdf/1609.09548")[arXiv 1609.09548] (2016), Section 2. <cc>
]
  ]
}

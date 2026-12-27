#let study(ko) = {
  let t(en, kr) = if ko { kr } else { en }
  let title = t("Recursive directed cuts for feedback arc sets", "유향 절단을 반복해 찾는 피드백 간선 집합")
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
      [#t[Recursive directed cuts][유향 절단과 피드백 간선 집합] #h(1fr) #author]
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
  let one = $bold(1)$
  let OPT = math.op("OPT")
  let LP = math.op("LP")
  let ALG = math.op("ALG")
  [
#block(above:0pt, below:12pt)[
  #set par(justify:false,leading:.51em)
  #set text(font:sans,fill:ink,weight:t(700,800),size:t(22pt,20.6pt))
  #if ko [유향 절단을 반복해 찾는 피드백 간선 집합] else [Recursive directed cuts\ for feedback arc sets]
]
#block(above:0pt,below:14pt)[
  #text(font:sans,weight:t(700,600),size:10.6pt,fill:ink,author)\
  #text(font:sans,weight:400,size:9.2pt,fill:muted,institution)
]
#t[
In a directed graph, repeatedly cut a strongly connected component by minimizing outgoing cost per unit of smaller-side volume. With unit costs the worst-case ratio to the minimum feedback arc set is of order $ln n$. Including a logarithmic factor in the denominator raises this to $ln^2 n$. Against the cycle relaxation the two orders are $ln^2 n$ and $ln^3 n$. For each fixed exponent, the bounds match up to constants as the cost range varies. One example gives both lower bounds under every tie choice. We claim no efficient way to find a minimizing cut.
][
강연결 성분을 두 쪽으로 가르고 한쪽에서 반대쪽으로 가는 간선을 지우는 일을 반복한다. 지울 비용을 작은 쪽의 부피로 나눈 값이 최소가 되도록 자르면, 모든 간선의 비용이 1일 때 최소 피드백 간선 집합에 대한 최악 근사비는 $ln n$ 차수다. 분모에 로그 인자를 곱하면 $ln^2 n$ 차수로 커진다. 순환 제약을 분수로 완화한 최적값과 비교하면 두 차수는 각각 $ln^2 n$과 $ln^3 n$이다. 로그의 지수를 고정하면 비용 범위에 따른 상한과 하한이 상수배 이내로 일치한다. 한 예에서 동률을 어떻게 처리해도 두 하한이 성립한다. 최소 비율의 절단을 효율적으로 찾는 방법은 제시하지 않는다.
]
#sec(1,[The two ratios],[두 근사비])
#t[
A feedback arc set meets every directed cycle. Let $OPT$ be its minimum cost in a simple loopless digraph on $n>=2$ vertices with positive costs $c_e$. Opposite arcs are allowed. Write $LP$ for the minimum of $sum_e c_e ell_e$ over nonnegative lengths with sum at least one on each directed cycle. We consider ratios only on graphs with cycles.
][
자기 고리와 중복 간선이 없는 정점 $n>=2$개의 유향 그래프에서 각 간선의 비용 $c_e$는 양수다. 서로 반대 방향인 간선은 허용한다. 모든 유향 순환과 만나는 간선 집합을 피드백 간선 집합이라 하고 그 최소 비용을 $OPT$로 쓴다. 각 순환에서 길이의 합이 1 이상이도록 음이 아닌 길이 $ell_e$를 정할 때 $sum_e c_e ell_e$의 최솟값을 $LP$라 한다. 근사비는 순환이 있는 그래프에서만 따진다.
]
#t[
At each step choose any nonsingleton strongly connected component. Use only its remaining internal arcs. Let $V$ be their total cost and $v(S)$ the cost starting in $S$. Delete the arcs from a nonempty proper set $S$ to its complement, of cost $C(S)$, minimizing
][
매 단계에서 정점이 둘 이상인 강연결 성분 하나를 고른다. 그 안에 남은 간선만 써서 총비용 $V$와 $S$에서 출발하는 간선의 총비용인 부피 $v(S)$를 다시 구한다. 공집합도 전체도 아닌 $S$에서 여집합으로 나가는 간선의 비용을 $C(S)$라 하자. 다음 비율을 최소화하는 $S$를 골라 그 간선들을 삭제한다.
]
$ (C(S))/(V F(p)), quad p=(v(S))/V, quad q=min(p,1-p), quad F(p)=q ln^alpha (e/q), $
#t[
with $0<=alpha<=1$. Here $e$ in logarithms is Euler's number. Stop when acyclic. Denote the total cost by $ALG$. Section 2 gives alternative denominators.
][
$0<=alpha<=1$이고 로그 안의 $e$는 자연로그의 밑이다. 순환이 없어지면 멈춘다. 총 삭제 비용을 $ALG$라 하자. 2절에서 다른 분모도 다룬다.
]
#thm(t[Theorem 1][정리 1],t[
Fix $alpha$. Over inputs with largest to smallest cost ratio at most $R>=1$, put $d=min(n,ln(n R))$, $U=ln((e n)/d)$. The constants and the lower threshold on $n$ may depend on $alpha$ only. For all such $n$,
][
$alpha$를 고정하자. 최대 비용과 최소 비용의 비가 $R>=1$ 이하인 입력에서 $d=min(n,ln(n R))$, $U=ln((e n)/d)$로 둔다. 상수와 $n$의 하한은 $alpha$에만 의존할 수 있다. 이 범위에서
] + [
$ sup (ALG/OPT)=Theta(d U^alpha), quad sup (ALG/LP)=Theta(d U^(1+alpha)). $
] + t[
One graph attains both lower bounds for every execution. Its costs are integers, all one if $R<=n^100$.
][
가 성립한다. 한 그래프의 모든 실행이 두 하한을 동시에 달성한다. 비용은 정수이며 $R<=n^100$이면 모두 1로 잡을 수 있다.
])
#sub([Unit costs],[단위 비용])
#align(center,table(
 columns:(1.6fr,1fr,1fr),align:(left,center,center),inset:(x:8pt,y:5pt),stroke:none,
 fill:(x,y)=>if y==0 {rgb("#e5efef")} else if y==2 {rgb("#f1f5f9")},
 table.header(t[Denominator factor][분모의 함수],[$ALG/OPT$],[$ALG/LP$]),
 [$q$],[$Theta(ln n)$],[$Theta(ln^2 n)$],
 [$q ln(e/q)$],[$Theta(ln^2 n)$],[$Theta(ln^3 n)$]
))
#t[
The table gives the worst orders. Sections 14 and 15 give examples with all cycles of equal length.
][
표는 최악 근사비의 차수를 보인다. 14절과 15절에서는 모든 순환의 길이가 같은 예도 보인다.
]
#pagebreak()
#sec(2,[Other denominators and approximate cuts],[다른 분모와 근사 절단])
#t[
For $alpha=0$ we also allow $F(p)=p(1-p)$. For $alpha=1$ we also allow the lopsided normalization $phi$ of Bringmann, Fischer, Haeupler and Latypov #link(<bfhl>)[[1]], up to the base of logarithms, or binary entropy $H$. Thus
][
$alpha=0$일 때는 $F(p)=p(1-p)$도 허용한다. $alpha=1$일 때는 Bringmann, Fischer, Haeupler, Latypov #link(<bfhl>)[[1]]가 비대칭 절단에 쓴 함수 $phi$나 이진 엔트로피 $H$도 허용한다. 로그의 밑은 자연로그로 통일한다.
]
$ phi(p)=q ln(1/q), quad H(p)=-p ln p-(1-p)ln(1-p). $
#t[
All functions are zero at the endpoints. At fixed $alpha$ the function may change at every step. For $alpha=1$, #link(<bfhl>)[[1]] uses cuts below a threshold to obtain components satisfying an expansion condition. Here the rule continues to acyclicity and compares each chosen ratio to the current minimum.
][
모든 함수는 양 끝에서 0으로 둔다. $alpha$를 고정한 채 매 단계 함수를 바꿔도 된다. #link(<bfhl>)[[1]]에서는 비율이 문턱값보다 작은 절단을 써서 팽창 조건을 만족하는 성분을 얻는다. 여기서는 순환이 없어질 때까지 매번 고른 절단의 비율을 그 단계의 최솟값과 비교한다.
]
#thm(t[Theorem 2][정리 2],t[
Allow a cut with ratio at most $kappa$ times the minimum, for fixed $kappa>=1$. The upper bounds in Theorem 1 hold with an extra factor $kappa$. For $alpha>0$ the following lower bounds hold for every allowed execution, with constants depending on $alpha,kappa$.
][
고정한 $kappa>=1$에 대해 최솟값의 $kappa$배 이하인 절단을 허용하자. 정리 1의 상한에 $kappa$를 곱하면 여전히 성립한다. $alpha>0$이면 다음 하한도 모든 허용 실행에서 성립한다. 상수는 $alpha,kappa$에 의존한다.
] + [
- #t[For $kappa<2^alpha$, both lower bounds hold for every $R$, with the same unit-cost option.][$kappa<2^alpha$이면 모든 $R$에 대해 두 하한이 성립하고 정리 1과 같이 단위 비용을 쓸 수 있다.]
- #t[For arbitrary fixed $kappa$, both hold when $R>n^100$. With polynomially bounded integer costs one can always force ratios $Omega(ln^(1+alpha) n)$ and $Omega(ln^(2+alpha) n)$ respectively.][임의의 고정된 $kappa$에 대해 $R>n^100$이면 두 하한이 성립한다. 다항식으로 제한한 정수 비용으로 각각 $Omega(ln^(1+alpha) n)$과 $Omega(ln^(2+alpha) n)$의 근사비를 강제할 수 있다.]
])
#sub([Why the ratios differ],[두 근사비가 다른 이유])
#t[
In the upper bound, future losses in a chain of components identify useful centers for a comparison cut. A topological ordering gives this cut directly for the integral benchmark. For fractional lengths we pay an extra logarithm in the number of centers. In the examples, a graph with large outgoing cuts on specified terminals already has a logarithmic gap between the two benchmarks. Parallel paths then make the recursive rule pay a further factor on top of this gap.
][
상한을 증명할 때는 한 줄로 이어지는 성분들에서 앞으로 빠질 정점 중에 비교할 절단의 중심을 고른다. 정수 최적값을 쓸 때는 위상 순서로 곧장 비교 절단을 얻는다. 분수 길이를 쓸 때는 중심 수의 로그만큼 인자가 더 든다. 하한에서는 지정한 단말들을 가르는 비용이 큰 그래프에서 이미 두 최적값 사이에 로그 인자만큼 차이가 난다. 병렬 경로를 더하면 절단을 반복하는 과정에서 비용이 더 늘어난다.
]
#t[
No efficient minimization oracle is assumed. The estimates concern this local choice. The stronger general feedback approximation in Even, Naor, Schieber and Sudan #link(<enss>)[[2]] uses a different method. Leighton and Rao #link(<lr>)[[3]], Section 3.9, analyze recursive balanced separation.
][
최소 비율을 효율적으로 찾을 수 있다고 가정하지 않는다. 이 결과는 각 단계의 선택 규칙에 관한 것이다. Even, Naor, Schieber, Sudan #link(<enss>)[[2]]은 다른 방법으로 피드백 문제의 더 좋은 일반 근사비를 얻었다. Leighton과 Rao #link(<lr>)[[3]]는 3.9절에서 균형을 맞추며 자르는 방법을 분석한다.
]

#t[
Related charging arguments occur in undirected clustering. Kannan, Vempala and Vetta #link(<kvv>)[[6]], Theorem 3.1 and Claim 1 in its proof, count visits to a smaller side. Charikar and Chatziafratis #link(<cc>)[[7]], Claim 2.2 and Theorem 2.3, charge recursive sparsest cuts to size levels of an optimal hierarchy. We make no novelty claim for the $alpha=0$ upper bounds.
][
무향 그래프의 군집화에도 비슷한 비용 계산이 쓰인다. Kannan, Vempala, Vetta #link(<kvv>)[[6]]는 정리 3.1의 증명 중 주장 1에서 한 정점이 작은 쪽에 속하는 횟수를 센다. Charikar와 Chatziafratis #link(<cc>)[[7]]는 주장 2.2와 정리 2.3에서 절단을 반복하며 든 비용을 최적 계층의 크기별 단계에 배분한다. $alpha=0$일 때의 상한에 대해서는 독창성을 주장하지 않는다.
]
#sub([Cost range and parameters],[비용 범위와 매개변수])
#t[
If $R=n^c$ for fixed $c>=0$ then $d=(1+c) ln n$ for large $n$ and $U$ has order $ln n$. If $R=exp(n/(ln n))$, then $d$ has order $n/(ln n)$ and $U$ has order $ln ln n$. At $R>=exp(n)$ both ratios have order $n$. This last regime explains why bounding just the number of vertices without controlling the costs gives a different answer.
][
고정된 $c>=0$에 대해 $R=n^c$이면 큰 $n$에서 $d=(1+c)ln n$이고 $U$는 $ln n$ 차수다. $R=exp(n/(ln n))$이면 $d$는 $n/(ln n)$, $U$는 $ln ln n$ 차수다. $R>=exp(n)$에서는 두 근사비가 모두 $n$ 차수다. 정점 수만 정하고 비용의 범위를 제한하지 않으면 이 마지막 경우까지 고려해야 한다.
]
#t[
For $alpha>0$ and $kappa>=2^alpha$, we use a sufficiently large fixed polynomial in the second lower bound. The dependence on $kappa$ need not be sharp. We leave open whether $2^alpha$ is a threshold for unit costs.
][
$alpha>0$이고 $kappa>=2^alpha$인 근사 절단의 하한에는 차수가 충분히 큰 고정 다항식까지 비용을 허용한다. $kappa$에 따른 최적 차수와 단위 비용에서 $2^alpha$가 실제 경계인지 여부는 미정이다.
]

#pagebreak()
#sec(3,[Future losses in a chain of components],[한 성분에서 차례로 빠질 정점들])
#t[
We first prove both upper bounds. Scale costs so the minimum is one. Fix either an optimal feedback arc set or a feasible fractional solution. Give each arc a charge weight $z_e$. In the integral case it is the cost of the arc if selected, zero otherwise. In the fractional case it is $c_e ell_e$. At a step put $B=sum z_e$ on the remaining internal arcs. Since the component has a cycle, $B>0$.
][
먼저 두 상한을 증명한다. 최소 비용이 1이 되도록 비용을 일괄 조정한다. 최소 비용 피드백 간선 집합이나 분수 제약을 만족하는 해를 하나 고정한다. 각 간선에 비용을 나눠 받을 가중치 $z_e$를 준다. 정수 해에서는 고른 간선의 경우 그 비용, 나머지는 0이다. 분수 해에서는 $c_e ell_e$다. 각 단계에 성분 안에 남은 간선의 가중치를 더해 $B=sum z_e$로 둔다. 성분에 순환이 있으므로 $B>0$이다.
]
#t[
Distribute the deletion cost in proportion to these weights. A path leaving the component cannot return. After a cut no new strongly connected component can straddle the two sides, as all crossing arcs left go one way. Thus a fixed arc of positive weight receives charges along a single strictly descending chain of components. Ignore the steps in other components.
][
삭제 비용은 가중치에 비례해 나눈다. 성분을 벗어났다가 되돌아오는 경로는 없다. 절단을 가로지르는 간선은 한 방향으로만 남으므로 새 강연결 성분이 양쪽에 걸칠 수도 없다. 따라서 양의 가중치를 가진 한 간선이 비용을 나눠 받는 동안에는 이 간선을 포함하는 성분들이 차례로 작아진다. 다른 성분에서 진행한 단계는 건너뛴다.
]
#sub([A volume that can be charged only once],[한 번만 세는 부피])
#t[
For this chain use step indices $i$, total cost $V_i$, volume function $v_i$, smaller side volume $t_i$, and $m_i=V_i-max_x v_i (x)$. Write $L_i$ for the set of vertices lost before the next chain step. On the last step take the entire current component for $L_i$. These sets are disjoint and nonempty. Since one whole side is lost and outgoing volumes can only decrease, for $j>=i$ we have $v_i (L_j)>=t_j$. Hence
][
한 간선에 대한 단계를 $i$로 표시한다. 총비용은 $V_i$, 부피 함수는 $v_i$, 작은 쪽 부피는 $t_i$, 가장 큰 정점을 뺀 부피는 $m_i=V_i-max_x v_i (x)$로 둔다. 다음 단계까지 빠지는 정점 집합을 $L_i$로 쓴다. 마지막에는 현재 성분 전체가 $L_i$다. 이 집합들은 비어 있지 않고 서로 겹치지 않는다. 한쪽이 통째로 빠지고 나가는 부피가 증가하지 않으므로 $j>=i$이면 $v_i (L_j)>=t_j$다. 따라서
]
$ T_i=sum_(j>=i)t_j, quad 1<=T_i<=V_i, quad T_i<=2m_i. $
#t[
For the last inequality note that $t_i<=m_i$, as one side avoids a largest vertex. If this vertex is lost, subsequent total volume is at most $m_i$. If it stays, omitting it in the next component shows $m_(i+1)<=m_i-t_i$. Backward induction gives the inequality, including the last step.
][
마지막 부등식을 보자. 한쪽에는 부피가 가장 큰 정점이 없으므로 $t_i<=m_i$다. 그 정점이 빠지면 다음 총부피가 $m_i$ 이하다. 남는다면 다음 성분에서 그 정점을 빼고 세어 $m_(i+1)<=m_i-t_i$를 얻는다. 마지막 단계부터 거꾸로 귀납하면 된다.
]
#sub([Two adjacent ranges],[서로 이웃한 두 구간])
#t[
Group steps by $2^h<=T_i<2^(h+1)$. Let $l_h$ be the total number of vertices lost in group $h$, zero for missing groups. At step $i$ in group $h$ let $A_i$ be the union of $L_j$ for $j>=i$ in groups $h,h-1$. The tail sum after these groups is less than $2^(h-1)$, so
][
$2^h<=T_i<2^(h+1)$인 단계들을 묶고 이 구간에서 빠지는 정점 수를 $l_h$로 둔다. 해당 단계가 없으면 0이다. 구간 $h$의 단계 $i$에서 $j>=i$이고 구간 $h$ 또는 $h-1$에 속하는 $j$에 대해 $L_j$의 합집합을 $A_i$라 하자. 이후의 합은 $2^(h-1)$보다 작으므로
]
$ abs(A_i)<=l_h+l_(h-1), quad v_i (A_i)>=T_i/2. $

#sub([A common bound for the denominators],[분모에 공통으로 쓰는 부등식])
#t[
For $0<z<=V$ put $g_V (z)=z ln^alpha (e V/z)$ and set $g_V (0)=0$. It is increasing and concave, as its derivative is $u^alpha-alpha u^(alpha-1)$ with $u=ln((e V)/z)>=1$. For $t=V q$, all allowed denominators satisfy
][
$0<z<=V$에서 $g_V (z)=z ln^alpha (e V/z)$, $g_V (0)=0$으로 둔다. $u=ln((e V)/z)>=1$로 쓰면 도함수가 $u^alpha-alpha u^(alpha-1)$이므로 증가하는 오목함수다. $t=V q$일 때 모든 분모에 대해
]
$ (g_V (t))/3 <= V F(p) <= g_V (t). $
#t[
For $alpha=1$ use $phi(p)<=H(p)<=q ln(e/q)$ and $ln(1/q)>=ln 2$. For $alpha=0$ use $p(1-p)>=q/2$. We will only compare ratios of cuts in the same component.
][
$alpha=1$이면 $phi(p)<=H(p)<=q ln(e/q)$와 $ln(1/q)>=ln 2$를, $alpha=0$이면 $p(1-p)>=q/2$를 쓰면 된다. 절단의 비율은 같은 성분 안에서만 비교한다.
]
#pagebreak()
#sec(4,[Comparison cuts from a small set of centers],[중심을 일부만 써서 얻는 비교 절단])
#t[
Fix a step and drop its subscript. Use $A,T,m$ from Section 3. We need a comparison cut with smaller volume at least $T/8$. Its cost will be at most $B$ in the integral case and at most $8ln(e abs(A)) B$ in the fractional case.
][
한 단계를 고정하고 첨자를 생략한다. 3절의 $A,T,m$을 쓴다. 작은 쪽 부피가 $T/8$ 이상인 비교 절단을 구하자. 정수 해에서는 비용 $B$ 이하, 분수 해에서는 비용 $8ln(e abs(A)) B$ 이하로 할 수 있다.
]
#sub([Integral feedback set],[정수 피드백 간선 집합])
#t[
Use a topological order after omitting the fixed feedback set. In the graph before these omissions every suffix has outgoing cost at most $B$. Take the vertex containing the halfway point in cumulative volume, choosing either in case of equality. The volumes strictly before and strictly after it are each at most half, and sum to at least $m$. The two suffix cuts, including or excluding this vertex, therefore offer smaller volume at least $m/2>=T/4$ for one choice.
][
고정한 피드백 간선 집합을 빼고 위상 순서를 구한다. 빼기 전 그래프에서 이 순서의 끝부분은 어디부터 잡아도 나가는 비용이 $B$ 이하다. 누적 부피가 절반을 지나는 정점을 고른다. 경계에 걸리면 둘 중 하나를 쓴다. 그 정점 앞과 뒤의 부피는 각각 절반 이하이고 합은 $m$ 이상이다. 그 정점을 끝부분에 넣거나 빼는 두 절단 중 하나에서는 작은 쪽 부피가 $m/2>=T/4$ 이상이다.
]
#sub([Lengths on cycles],[순환 제약을 만족하는 길이])
#t[
Measure distances inside the current component using the feasible lengths. For distinct vertices the two opposing distances sum to at least one, as the concatenated paths contain a cycle. Thus the closed incoming and outgoing balls of radius $1/4$ about a vertex intersect only at their center.
][
현재 성분 안에서 분수 해의 길이로 거리를 잰다. 서로 다른 정점 사이의 두 방향 거리를 더하면 1 이상이다. 두 경로를 이어 붙이면 순환이 생기기 때문이다. 따라서 중심으로 들어오는 거리와 중심에서 나가는 거리로 만든 반지름 $1/4$의 두 닫힌 공은 중심에서만 만난다.
]
#t[
Suppose the largest vertex has volume at least $V/4$. Use this vertex as center. Choose a direction whose ball excludes at least $m/2$ volume at radius $1/4$. Choose a uniform radius on $[1/8,1/4]$. The smaller side has volume at least $T/4$. Use exits of an outgoing ball or entrances to an incoming ball, the latter by taking its complement. Each arc is cut with probability at most $8ell_e$ by the directed triangle inequality, giving expected cost at most $8B$.
][
가장 큰 정점의 부피가 $V/4$ 이상이면 이 정점을 중심으로 삼는다. 반지름 $1/4$에서 공 밖의 부피가 $m/2$ 이상인 방향을 택한다. 반지름을 $[1/8,1/4]$에서 균등하게 뽑는다. 작은 쪽의 부피는 $T/4$ 이상이다. 나가는 거리로 만든 공에서는 밖으로 향하는 간선을, 들어오는 거리로 만든 공에서는 여집합을 써서 안으로 향하는 간선을 지운다. 유향 삼각부등식에 따라 각 간선이 잘릴 확률은 $8ell_e$ 이하라서 기대 비용은 $8B$ 이하다.
]
#t[
Otherwise every vertex in $A$ has a direction with ball volume at most $(5V)/8$ at radius $1/4$. Choose centers in $A$ with a common such direction and total vertex volume at least $T/4$. Reverse the graph for this calculation if needed, keeping the original volumes fixed. We can now use outgoing balls.
][
그 밖에는 $A$의 각 정점에 대해 반지름 $1/4$인 공의 부피가 $(5V)/8$ 이하인 방향이 있다. 이 방향이 같고 부피의 합이 $T/4$ 이상인 중심들을 $A$에서 고른다. 필요하면 이 계산에서만 부피를 그대로 두고 모든 간선을 뒤집는다. 이제 나가는 거리만 쓰면 된다.
]
#t[
Use a common uniform radius as before, and independently permute these centers uniformly. Stop at the shortest prefix for which the union of the balls has volume at least $T/8$. It exists since the centers alone suffice. The union has volume at most $T/8+(5V)/8<=(3V)/4$. This gives the desired balance for both sides. If arcs were reversed take the complement as source side in the original orientation.
][
앞과 같이 공통 반지름을 균등하게 뽑고 독립적으로 중심들의 순서를 고르게 섞는다. 앞에서부터 공을 합쳐 부피가 처음 $T/8$ 이상일 때 멈춘다. 중심들만으로도 충분하므로 이때가 온다. 합집합의 부피는 $T/8+(5V)/8<=(3V)/4$ 이하다. 따라서 양쪽 부피가 조건을 만족한다. 간선을 뒤집었다면 원래 방향에서 여집합을 출발 쪽으로 삼는다.
]

#sub([The first center covering a tail],[출발점을 처음 덮는 중심])
#t[
For an arc $x arrow.r y$ in the chosen orientation list the centers in order of increasing distance to $x$, breaking ties in advance. Suppose the arc leaves the union. Let the earliest center covering $x$ in the permutation have rank $j$ in this distance list. It belongs to the prefix. It must come first among ranks $1,...,j$ in the permutation, since they all cover $x$. Also the radius is at least its distance to $x$ and strictly less than its distance to $y$.
][
선택한 방향의 간선 $x arrow.r y$에 대해 $x$까지의 거리가 짧은 순서로 중심들을 나열한다. 동률은 미리 처리한다. 이 간선이 합집합에서 나간다고 하자. 무작위 순서에서 $x$를 처음 덮는 중심의 거리 순위가 $j$라면 이 중심은 멈추기 전에 나왔다. 거리 순위 $1,...,j$는 모두 $x$를 덮으므로 그중 이 중심이 가장 먼저 나와야 한다. 또 반지름은 이 중심에서 $x$까지의 거리 이상이고 $y$까지의 거리보다 작다.
]
#t[
These necessary events are independent for each fixed $j$. The interval has length at most $ell_e$. Summing $8ell_e/j$ over ranks gives at most $8ell_e ln(e abs(A))$. This is the random order estimate used by Li #link(<li>)[[4]]. Summing against costs proves the claimed existence.
][
$j$를 고정하면 두 필요조건은 독립이다. 반지름 구간의 길이는 $ell_e$ 이하다. 따라서 순위별로 $8ell_e/j$를 더하면 $8ell_e ln(e abs(A))$ 이하가 된다. Li #link(<li>)[[4]]가 쓴 무작위 순서 추정이다. 각 비용을 곱해 합하면 원하는 절단의 존재를 얻는다.
]
#pagebreak()
#sec(5,[The total charged to one arc],[한 간선에 배분되는 총비용])
#t[
Put $b=0$ for the integral benchmark and $b=1$ for the fractional one. At chain step $i$ in group $h$ write $B_i$ for $B$ and $C_i$ for the paid cost. Set $x_i=t_i/T_i$ and $w_h=l_h+l_(h-1)$. Comparison with the cut in Section 4 and the bound $g_V (T/8)>=(g_V (T))/8$ give an absolute constant $K$ with
][
정수 해와 비교할 때 $b=0$, 분수 해와 비교할 때 $b=1$을 쓴다. 구간 $h$의 단계 $i$에서 가중치의 합을 $B_i$, 지불한 비용을 $C_i$라 쓰고 $x_i=t_i/T_i$, $w_h=l_h+l_(h-1)$로 둔다. 4절의 절단과 비교하고 $g_V (T/8)>=(g_V (T))/8$을 쓰면 어떤 절대상수 $K$에 대해
]
$ C_i/B_i &<= K kappa ln^b (e w_h) (g_(V_i) (t_i))/(g_(V_i) (T_i)) \
 &<= K kappa ln^b (e w_h) x_i ln^alpha (e/x_i). $
#t[
Indeed the logarithm quotient is $1+(ln(1/x_i))/(ln((e V_i)/T_i))<=ln(e/x_i)$. An arc of weight $z_e$ is charged $z_e C_i/B_i$ at this step.
][
실제로 두 로그의 비는 $1+(ln(1/x_i))/(ln((e V_i)/T_i))<=ln(e/x_i)$다. 이 단계에서 가중치 $z_e$인 간선이 분담하는 비용은 $z_e C_i/B_i$다.
]
#sub([Within a range],[한 구간 안의 합])
#t[
In a nonempty group there are at most $l_h$ steps and $sum x_i<=2$, since $T_i>=2^h$ and the sum of all remaining $t_i$ starts below $2^(h+1)$. Pad with zeros to $l_h$ terms. Concavity of $g_1$ gives
][
비어 있지 않은 구간의 단계 수는 $l_h$ 이하고 $sum x_i<=2$다. $T_i>=2^h$이고 구간 시작에서 남은 $t_i$의 합이 $2^(h+1)$보다 작기 때문이다. 0을 넣어 $l_h$개 항으로 맞추고 $g_1$의 오목성을 쓰면
]
$ sum_(i " in " h) x_i ln^alpha (e/x_i) <= 2 ln^alpha (e l_h). $
#t[
Use $x_i<=1$ if there is just one term. Thus group $h$ contributes $O(kappa ln^(alpha+b) (e w_h))$ to the multiplier of $z_e$.
][
항이 하나면 $x_i<=1$을 쓰면 된다. 따라서 $z_e$에 곱하는 인자 중 구간 $h$의 몫은 $O(kappa ln^(alpha+b) (e w_h))$이다.
]
#sub([Across ranges],[전체 구간의 합])
#t[
The number $r$ of nonempty groups is at most $min(n,1+log_2 (n^2 R))=O(d)$ since the initial cost after scaling is at most $n^2 R$. Also $sum_h w_h<=2n$. Write $s=alpha+b$ so $0<=s<=2$. The function $ln^s (e x)$ is concave on $x>=1$, as is seen by differentiating twice. The chain multiplier is therefore at most
][
비어 있지 않은 구간의 수 $r$는 $min(n,1+log_2 (n^2 R))=O(d)$ 이하다. 비용 조정 후 처음 총비용이 $n^2 R$ 이하이기 때문이다. 또 $sum_h w_h<=2n$이다. $s=alpha+b$이면 $0<=s<=2$다. 두 번 미분하면 $ln^s (e x)$가 $x>=1$에서 오목함을 알 수 있다. 따라서 한 간선에 곱하는 전체 인자는
]
$ O(kappa r ln^s ((2e n)/r))=O(kappa d U^s). $
#t[
For $r<d$ use boundedness of $y ln^s (1/y)$ on $0<y<1$ with $y=r/d$. Multiplying by the weights and summing over arcs proves both upper bounds. The sets of centers used to prove these bounds depend on the chain being charged. The rule itself need not know them.
][
$r<d$이면 $0<y<1$에서 $y ln^s (1/y)$가 유계라는 사실을 $y=r/d$에 쓴다. 가중치를 곱해 모든 간선에 걸쳐 더하면 두 상한이 나온다. 증명에 쓴 중심 집합은 어느 간선에 비용을 배분하는지에 따라 달라진다. 절단을 고를 때는 이를 알 필요가 없다.
]

#sub([The role of future volume],[앞으로 빠질 부피의 역할])
#t[
Using a comparison cut on all vertices at each step could replace $ln(e w_h)$ by $ln(e n)$. When $d$ is close to $n$, this would miss the dependence on the cost range. The future sum $T_i$ provides two controls at once. It bounds the mass to be separated using the two groups of centers, and it limits $sum x_i$ within each group.
][
매 단계에서 모든 정점을 써서 비교 절단을 구하면 $ln(e w_h)$ 자리에 $ln(e n)$이 들어갈 수 있다. $d$가 $n$에 가까워지면 이 추정으로는 비용 범위에 따른 차이를 잡아내기 어렵다. 앞으로 빠질 부피의 합 $T_i$를 쓰면 두 구간에서 고른 중심들로 분리할 부피를 보장하면서 구간마다 $sum x_i$도 제한할 수 있다.
]

#pagebreak()
#sec(6,[A graph with prescribed terminal cuts],[단말을 가르는 비용의 설계])
#t[
The examples will use a graph $J$ in which it is expensive to separate terminals at every scale. We give a stronger form that also shows what such bounds imply for routing. Only the special case with all $b_i=0$ is needed later.
][
하한을 보일 때는 한쪽의 단말 수가 얼마든 단말을 가르는 비용이 큰 그래프 $J$를 쓴다. 경로에 흐름을 배정하는 문제에도 적용할 수 있도록 더 일반적인 형태로 제시한다. 뒤에서는 모든 $b_i=0$인 경우만 쓴다.
]
#thm(t[Lemma 3][보조정리 3],t[
For each sufficiently large integer $N$ take $h=ceil(log_2 N)$. For every $b_1>=dots.h.c>=b_h>=0$ with $sum b_i<=1$ there is a strongly connected simple loopless digraph $J$ on $O(N)$ vertices, with $N$ terminals and unit costs, satisfying
][
충분히 큰 정수 $N$에 대해 $h=ceil(log_2 N)$으로 둔다. $b_1>=dots.h.c>=b_h>=0$, $sum b_i<=1$인 각 수열에 대해 정점 수가 $O(N)$이고 단말이 $N$개인 강연결 단순 유향 그래프 $J$가 있다. 모든 비용이 1이고
] + [
$ OPT(J)=O(N), quad LP(J)=O(N/(ln N)). $
] + t[
If the smaller terminal count in a cut is $s>=1$, put $q=s/N$, $i=ceil(log_2 (1/q))$. The cost in each direction is at least $N(b_i+1/i^2)$. All constants are absolute.
][
을 만족한다. 절단 양쪽의 단말 수 중 작은 값이 $s>=1$이면 $q=s/N$, $i=ceil(log_2 (1/q))$로 두자. 각 방향의 비용은 $N(b_i+1/i^2)$ 이상이다. 모든 상수는 절대상수다.
])
#t[
In particular this cost is $Omega(N H(q))$. Indeed $q<=2^(1-i)$ gives $q ln(e/q)<=C/i^2$ for an absolute $C$. We can also take a fixed multiple of $1/i^(1+epsilon)$ as $b_i$ for any fixed $epsilon>0$ by normalizing the convergent series. Even this stronger small-set condition permits logarithmic congestion as shown in Section 7.
][
특히 이 비용은 $Omega(N H(q))$다. $q<=2^(1-i)$에서 어떤 절대상수 $C$에 대해 $q ln(e/q)<=C/i^2$이기 때문이다. 고정된 $epsilon>0$에 대해 수렴급수의 합으로 나누어 $b_i$를 $1/i^(1+epsilon)$의 상수배로 잡을 수도 있다. 작은 집합에 이처럼 더 강한 조건을 부과해도 7절에서 보듯 혼잡도가 로그 차수까지 커질 수 있다.
]
#sub([Random input and output lists],[무작위 입출력 목록])
#t[
Write $u_j=b_j+1/j^2$ for $1<=j<=h$, $u_(h+1)=0$. Thus $sum u_j<3$. Fix an absolute $K>=128(C+1)$. At type $j$ use $m_j=ceil(K N(u_j-u_(j+1)))$ independent switches. Each samples $2^j$ input and $2^j$ output terminals, independently and uniformly with replacement. All lists are independent. With two fresh vertices $x,y$, put one arc from each distinct input to $x$, one from $x$ to $y$, and one from $y$ to each distinct output. This uses the incidence construction of Chan and Sun #link(<cs>)[[5]], Fact 1.1, with all costs one.
][
$1<=j<=h$에서 $u_j=b_j+1/j^2$, $u_(h+1)=0$으로 두면 $sum u_j<3$이다. 절대상수 $K>=128(C+1)$을 고정한다. 유형 $j$마다 연결 장치를 $m_j=ceil(K N(u_j-u_(j+1)))$개 독립적으로 만든다. 각 장치의 입력 단말 $2^j$개와 출력 단말 $2^j$개를 모두 독립으로 균등 복원추출한다. 새 정점 $x,y$를 만들고 서로 다른 각 입력에서 $x$로, $x$에서 $y$로, $y$에서 서로 다른 각 출력으로 간선을 하나씩 둔다. Chan과 Sun #link(<cs>)[[5]]의 Fact 1.1에 나온 유향 하이퍼간선의 표현에 단위 비용을 쓴 것이다.
]
#t[
Give $x arrow.r y$ provisional length $j$ and all other arcs length zero. There are $O(N)$ switches. Their central arcs meet every cycle and have total provisional length
][
$x arrow.r y$에 임시 길이 $j$를 주고 나머지 간선에는 길이 0을 준다. 장치 수는 $O(N)$이다. 모든 순환은 중앙 간선을 지나며 중앙 간선의 임시 길이 합은
]
$ sum_(j=1)^h j m_j <= K N sum_(j=1)^h u_j + (h(h+1))/2 = O(N). $

#import "diagram.typ": network
#align(center,network())
#block(inset:(x:13pt))[
  #set text(font:sans,size:9.4pt,fill:muted)
  #t[One type-2 switch with distinct entries in each list. All paths through it pay length 2 at the same arc.][입력과 출력 목록 안에 각각 중복이 없는 유형 2 장치. 이 장치를 지나는 경로는 모두 같은 간선에서 길이 2를 쓴다.]
]
#pagebreak()
#sec(7,[Terminal expansion after removing short cycles],[짧은 순환을 없앤 뒤의 단말 팽창])
#t[
Fix a subset of $s$ terminals with $1<=s<=N/2$. Count switches with an input in this subset and an output outside. For $j>=i$ the probability at each switch is at least $(1-exp(-1))/2>=1/4$ since $q 2^j>=1$. The reversed count has the same bound. The expectation is at least $K N u_i/4$ in either direction. By the Chernoff bound, the probability of fewer than $K N u_i/8$ in a given direction is at most $exp(-K N u_i/32)$.
][
단말 $s$개를 고정한다. $1<=s<=N/2$라 하자. 이 집합 안에 입력이 있고 밖에 출력이 있는 장치를 센다. $j>=i$에서는 $q 2^j>=1$이므로 각 장치가 이 조건을 만족할 확률은 $(1-exp(-1))/2>=1/4$ 이상이다. 방향을 뒤집어도 같다. 어느 방향이든 기댓값은 $K N u_i/4$ 이상이다. 체르노프 부등식에 따라 한 방향의 개수가 $K N u_i/8$ 미만일 확률은 $exp(-K N u_i/32)$ 이하다.
]
#t[
There are at most $exp(N q ln(e/q))$ choices of this size. Since $u_i>=1/i^2>=1/h^2$, the union bound on failure for any size or direction is at most $2 N exp(-(K/32-C)N/h^2)=o(1)$.
][
이 크기의 집합은 $exp(N q ln(e/q))$개 이하다. $u_i>=1/i^2>=1/h^2$이므로 크기와 방향을 모두 고려해도 실패 확률은 $2 N exp(-(K/32-C)N/h^2)=o(1)$ 이하다.
]
#sub([Counting cycles by total length],[길이의 합으로 순환 세기])
#t[
Fix a list of types $j_1,...,j_r$. Count simple cycles rooted at a terminal that use switches of these types in order. There are at most $N^r$ lists of terminals and at most $(2K+1)N$ switches of any one type. A simple cycle uses distinct switches. Their incidences are independent, including between the input and output lists of one switch. The expected count is at most
][
유형의 순서 $j_1,...,j_r$를 고정한다. 단말에서 출발해 이 순서로 장치를 지나는 단순 순환을 센다. 단말 목록은 $N^r$개 이하이고 한 유형의 장치는 $(2K+1)N$개 이하다. 단순 순환에서 쓰는 장치들은 서로 다르다. 각 연결 사건은 독립이고 같은 장치의 입력과 출력도 독립이다. 따라서 개수의 기댓값은 다음 값 이하다.
]
$ N^r product_(a=1)^r ((2K+1) N ((2^(j_a))/N)^2) = (2K+1)^r 4^t, quad t=sum_a j_a. $
#t[
At fixed $t$ there are at most $2^t$ compositions, for an expected count at most $(8(2K+1))^t$. Fix $delta>0$ with $delta ln(8(2K+1))<1/8$. By Markov's inequality, with probability tending to one fewer than $N^(1/4)$ cycles have provisional length below $delta ln N$.
][
$t$를 양의 정수들의 순서 있는 합으로 쓰는 방법은 $2^t$개 이하이므로 전체 기댓값은 $(8(2K+1))^t$ 이하다. $delta ln(8(2K+1))<1/8$인 $delta>0$을 고정한다. 마르코프 부등식을 쓰면 임시 길이가 $delta ln N$보다 짧은 순환이 $N^(1/4)$개 미만일 확률이 1로 간다.
]
#t[
Fix both successes and delete one whole switch per short cycle. Disregard duplicates. Each count still exceeds $N u_i$ for large $N$. Each counted switch supplies an arc-disjoint path across the terminal cut regardless of the placement of its internal vertices. This gives the cut bound and forces mutual reachability of all terminals, by considering the set reachable from one. Every switch has inputs and outputs, so the graph is strongly connected. Divide lengths by $delta ln N$ to finish the proof.
][
두 조건을 다 만족하는 경우를 택해 짧은 순환마다 장치 하나를 통째로 지운다. 겹치면 한 번만 지운다. 큰 $N$에서는 각 개수가 여전히 $N u_i$보다 크다. 장치 안의 두 정점을 어디에 두든 센 장치마다 절단을 가로지르는 경로가 있고 서로 간선이 겹치지 않는다. 이로써 절단 하한을 얻는다. 단말 하나에서 도달할 수 있는 집합을 생각하면 모든 단말이 서로 도달한다. 남은 모든 장치에 입출력이 있어 강연결이다. 길이를 $delta ln N$으로 나누면 증명이 끝난다.
]

#sub([A consequence for product demands],[단말 간 흐름의 혼잡도])
#t[
Give each arc capacity one and request flow $1/N$ for each ordered pair of distinct terminals. For every cut outgoing demand is at most a constant times capacity, since $N q(1-q)<=C N/i^2$ when the cut separates terminals. Yet any fractional path routing needs congestion $Omega(ln N)$, where congestion is maximum load divided by capacity. Indeed opposing distances sum to at least one. The total flow length is thus at least
][
각 간선의 용량을 1로 두고 서로 다른 단말의 각 순서쌍에 $1/N$씩 흐름을 보내자. 단말을 가르는 절단에서 $N q(1-q)<=C N/i^2$이므로 모든 절단의 유출 수요는 용량의 일정 상수배 이하다. 그러나 수요를 여러 경로로 나눠도 혼잡도는 $Omega(ln N)$ 이상이다. 혼잡도는 간선별로 용량 대비 실제 흐름을 구한 최댓값이다. 각 쌍의 양방향 거리 합이 1 이상이므로 흐름에 길이를 곱해 더한 값은 다음 수 이상이다.
]
$ (1/N) binom(N,2)=(N-1)/2. $
#t[
It is at most congestion times the length budget $O(N/(ln N))$. This exhibits logarithmic loss under stronger small-cut requirements in the directed product-demand setting of #link(<lr>)[[3]], Sections 2.3-2.4. The demands are on terminals only.
][
이 값은 혼잡도와 길이 합 $O(N/(ln N))$의 곱 이하다. 따라서 #link(<lr>)[[3]]의 2.3절과 2.4절에서 다룬 유향 곱 수요 문제에서 작은 절단에 더 강한 조건을 주어도 로그 손실이 나타난다. 수요는 단말 사이에만 두었다.
]

#pagebreak()
#sec(8,[Expensive branches on the terminal graph],[단말 그래프에 붙이는 병렬 경로])
#t[
We now prove the lower bounds. Use $J$ from Lemma 3 with $b_i=0$. Call the subgraph coming from $J$ the core. Each terminal will have a link and many parallel paths that we call branches. Removing just one arc can disable a branch, even if the branch accounts for a large volume. We will show that the core stays together until the rule has paid for at least half as many deletions as there are branches.
][
이제 하한을 증명한다. 보조정리 3에서 모든 $b_i=0$인 그래프 $J$를 쓴다. $J$에서 얻는 부분 그래프를 중심부라 부른다. 각 단말에 연결 간선 하나와 여러 병렬 경로를 둔다. 이 병렬 경로를 가지라 부르자. 부피가 큰 가지도 간선 하나만 지워서 끊을 수 있다. 가지 수의 절반만큼 비용을 지불할 때까지 중심부가 갈라지지 않음을 보인다.
]
#sub([Choice of scales],[크기 선택])
#t[
For $alpha>0$ fix a real $a>0$ with $(1+a)^alpha>kappa$. If using unit costs choose $a<1$, which is possible for $kappa<2^alpha$. For $alpha=0$ take $kappa=1$, $a=1/2$. Choose a large constant $K$ depending only on these fixed parameters, and then let $N$ be sufficiently large. Use
][
$alpha>0$이면 $(1+a)^alpha>kappa$인 실수 $a>0$을 고정한다. 단위 비용을 쓸 때는 $a<1$로 고른다. $kappa<2^alpha$이면 가능하다. $alpha=0$일 때는 $kappa=1$, $a=1/2$로 둔다. 고정한 매개변수에만 의존하는 큰 상수 $K$를 정하고 그 뒤 $N$을 충분히 크게 잡는다. 다음 값을 쓴다.
]
$ M=ceil(N^a), quad Q=ceil((K M)/(ln^alpha N)), quad p_0=ceil(12+3a), quad D=N^(p_0). $
#t[
Let $L>=1$ be an integer. We allow arbitrary $L$ with weighted arcs. For the unit version set $L=floor(log_2 N)$. Estimates as $N$ grows will be uniform over the allowed $L$.
][
$L>=1$은 정수다. 가중치가 있으면 임의의 $L$을 허용한다. 단위 비용에서는 $L=floor(log_2 N)$으로 정한다. $N$이 커질 때의 추정은 허용한 모든 $L$에 공통이다.
]
#sub([Weighted graph],[가중치가 있는 그래프])
#t[
Split terminal $x$ into $x^-,x^+$, attaching the old incoming arcs to $x^-$ and the old outgoing arcs to $x^+$. Give old arcs cost $Q$ and add a link $x^- arrow.r x^+$ of cost $N Q$. This completes the weighted core. At each link and each $i=1,...,L$ add $M$ branches
][
단말 $x$를 $x^-,x^+$로 나눈다. 원래 들어오는 간선은 $x^-$에, 나가는 간선은 $x^+$에 붙인다. 원래 간선에는 비용 $Q$를 주고 비용 $N Q$인 연결 간선 $x^- arrow.r x^+$를 더한다. 이것이 가중치가 있는 중심부다. 연결 간선마다 각 $i=1,...,L$에 대해 다음 가지를 $M$개씩 붙인다.
]
$ x^- arrow.r u arrow.r v arrow.r x^+, quad (1,D 2^i,1). $
#t[
Every branch uses fresh $u,v$. The three entries give the arc costs in order.
][
가지마다 새 정점 $u,v$를 쓴다. 괄호 안은 순서대로 각 간선의 비용이다.
]
#align(center,network(branches:true))
#block(inset:(x:13pt))[
  #set text(font:sans,size:9.4pt,fill:muted)
  #t[The direct link and two of its $M L$ branches. All branch entrances and exits cost one.][연결 간선과 가지 $M L$개 중 두 개. 가지의 첫 간선과 마지막 간선은 비용이 모두 1이다.]
]

#t[
Two quantities at a terminal have different roles. There are $M$ branches at each exponent, so the volume at the largest surviving scale can be of order $M$ times that of a single candidate. But each occurrence of a terminal on the smaller side of a core cut costs on the scale of $Q$ or more, by terminal expansion. The ratio $M/Q$ accounts for a power of the logarithm.
][
한 단말에서 $M$과 $Q$는 역할이 다르다. 지수마다 가지가 $M$개이므로 가장 큰 지수에 해당하는 부피 합은 후보 하나의 부피에 비해 $M$배까지 커질 수 있다. 한편 중심부를 자를 때 단말 팽창 하한에 따라 작은 쪽의 단말 하나당 비용이 $Q$의 상수배 이상 든다. 두 수의 비 $M/Q$에서 로그의 거듭제곱이 나온다.
]
#pagebreak()
#sec(9,[Unit costs and the two benchmarks],[단위 비용 구성과 두 최적값])
#t[
To obtain the unit version replace every arc of cost $k$ by $k$ paths of two unit arcs, each with a private intermediate vertex. Do this even for $k=1$. Intermediate vertices on the paths replacing core arcs are part of the core. Intermediate vertices in branches belong to their own branches.
][
단위 비용 예를 만들 때는 비용 $k$인 간선마다 길이가 두 간선인 경로 $k$개를 두고 모든 비용을 1로 둔다. 중간 정점은 각 경로에 따로 둔다. $k=1$에도 이 작업을 한다. 중심부 간선을 대체하는 경로의 중간 정점은 중심부에, 가지에 둔 중간 정점은 해당 가지에 속한다.
]
#sub([Protection of intermediate vertices],[중간 정점의 분리 비용])
#t[
Add two disjoint sets $U_1,U_2$ of $Q$ new vertices each to this core. Put all arcs in both directions inside each new set except loops. Include all arcs of each indicated type, writing $P_0$ for the vertex set of the core before these additions.
][
이 중심부에 서로 겹치지 않는 새 정점 집합 $U_1,U_2$를 각각 $Q$개씩 더한다. 두 집합 각각의 안에는 자기 고리를 제외한 양방향 간선을 모두 넣는다. 추가 이전의 중심부 정점 집합을 $P_0$라 쓰고 다음 세 방향으로 가능한 모든 간선을 더한다.
]
$ U_1 arrow.r P_0, quad P_0 arrow.r U_2, quad U_2 arrow.r U_1. $
#t[
No added arc touches a branch interior. Every nontrivial outgoing cut of this enlarged core costs at least $Q-1$. Splitting a new set already costs this much. If $U_2$ lies on the source side and $U_1$ opposite, the cost includes $Q^2$ arcs. In the reverse case each vertex of $P_0$ forces $Q$ cut arcs. When the new sets are together any vertex of $P_0$ opposite them forces $Q$ arcs as well. For the weighted version the original core alone has minimum outgoing cut at least $Q$ by strong connectivity.
][
추가한 간선은 가지 내부에 닿지 않는다. 이렇게 확장한 중심부의 비자명한 절단은 나가는 비용이 적어도 $Q-1$이다. 새 집합 하나만 쪼개도 그만큼 든다. $U_2$가 출발 쪽이고 $U_1$이 반대쪽이면 $Q^2$개가 잘린다. 거꾸로 놓으면 $P_0$의 정점 하나마다 $Q$개가 잘린다. 두 집합을 같은 쪽에 두어도 반대쪽에 놓인 $P_0$의 정점마다 $Q$개가 잘린다. 가중치가 있는 예의 중심부에서는 강연결성에 의해 최소 유출 비용이 $Q$ 이상이다.
]
#sub([Upper bounds on the optima],[최적값의 상한])
#t[
Both versions are simple and strongly connected. Both satisfy
][
두 예는 모두 단순하고 강연결이며 다음 부등식을 만족한다.
]
$ OPT=O(Q N), quad LP=O((Q N)/(ln N)). $
#t[
For the unit version first delete all arcs internal to $U_1$ or $U_2$ and all from $U_2$ to $U_1$, or give those arcs length one. These $O(Q^2)$ arcs fit both bounds since $a<1$ gives $Q ln N=o(N)$. No cycle meeting either set needs further action.
][
단위 비용에서는 먼저 $U_1$과 $U_2$ 각각의 내부 간선과 $U_2$에서 $U_1$로 가는 간선을 모두 지우거나 여기에 길이 1을 준다. $a<1$에서 $Q ln N=o(N)$이므로 이 $O(Q^2)$개는 두 상한에 모두 들어간다. 두 집합 중 하나라도 지나는 순환에는 더 손쓸 필요가 없다.
]
#t[
Every other cycle in either version projects to a nonempty closed walk in $J$. Indeed the links and branches merely allow passage through a terminal, and some old arc must be used. Lift the feedback arc set or lengths from Lemma 3 on the old arcs. On each two-arc path use just one of its arcs for the deletion or length. The cost multiplier is $Q$ as required.
][
두 예의 나머지 순환은 모두 $J$에서 간선을 하나 이상 쓰는 닫힌 보행이 된다. 연결 간선과 가지는 단말을 통과하는 역할만 하므로 원래 간선을 반드시 지난다. 보조정리 3에서 고른 피드백 간선이나 길이를 원래 간선에 적용한다. 두 간선으로 된 각 경로에서는 하나만 골라 지우거나 길이를 부여한다. 이때 비용은 $Q$배가 된다.
]

#sub([Why add two sets],[두 집합을 추가한 이유])
#t[
The replacement by two-arc paths preserves the two budget estimates even without the extra sets. But it creates cuts isolating an intermediate vertex at cost one. When a cut need only approximate the minimum ratio, it might combine such a deletion with an inexpensive branch cut. The additional arcs guarantee a cost of order $Q$ for every change to the core, including the loss of a single intermediate vertex.
][
두 간선으로 된 경로로 바꾸기만 해도 두 최적값의 상한은 유지된다. 다만 중간 정점 하나를 비용 1로 떼어 낼 수 있게 된다. 최소 비율을 근사해도 된다면 값싼 가지 절단을 하면서 이 정점까지 떼어 낼 수 있다. 간선을 추가하면 중간 정점 하나만 분리하려 해도 중심부에서 $Q$의 상수배 이상을 내야 한다.
]
#pagebreak()
#sec(10,[The largest branch still present],[남은 가지 중 가장 큰 가지])
#t[
Consider the step that splits the core for the first time. Such a step is necessary since the core is strongly connected and has a cycle. Suppose the total cost paid before this step is less than $N M L/2$. We will contradict the choice of cut.
][
중심부가 처음 갈라지는 단계를 보자. 중심부는 강연결이고 순환이 있으므로 이 단계가 반드시 온다. 그 전에 지불한 비용이 $N M L/2$ 미만이라고 가정하고 절단 선택 규칙에 모순됨을 보인다.
]
#sub([Surviving paths],[남은 경로])
#t[
Until now the unique nonsingleton component has consisted of the intact core and the surviving complete traversals of branches from $x^-$ to $x^+$. Their union is strongly connected. No other vertex can lie on a cycle since any cycle through a branch interior must traverse the branch. At any earlier step that moves some of a surviving branch away from the core, a traversal begins and ends on the core side and visits the other side, so the step costs at least one on this branch. Different branches use disjoint arcs.
][
지금까지 정점이 둘 이상인 강연결 성분은 하나뿐이다. 온전한 중심부와 $x^-$에서 $x^+$까지 살아 있는 가지의 모든 통과 경로가 그 성분을 이룬다. 이 합집합은 강연결이다. 가지 내부를 지나는 순환은 반드시 그 가지를 통과하므로 나머지 정점에는 순환이 없다. 앞선 단계에서 살아 있는 가지의 일부가 중심부 반대쪽으로 가면 한 통과 경로가 중심부 쪽에서 출발해 반대쪽을 거쳐 돌아온다. 그 가지에서 비용이 적어도 1 든다. 서로 다른 가지는 간선이 겹치지 않는다.
]
#t[
Consequently more than half the branches are intact. Call a branch surviving if some traversal remains. In the weighted case it must be intact. In the unit case its two end paths remain, and at most $N M L/2=o(D)$ of its middle paths are missing. Each missing path required a deletion since both ends of the middle paths are still in the component.
][
따라서 절반이 넘는 가지가 온전하다. 통과 경로가 하나라도 남으면 살아 있는 가지라고 부른다. 가중치가 있는 경우 이 가지는 온전하다. 단위 비용의 경우 양 끝의 경로는 남아 있고 가운데 경로 중 없어지는 수는 $N M L/2=o(D)$ 이하다. 가운데 경로들의 양 끝점이 성분 안에 남아 있으므로 없어진 경로마다 간선을 하나 이상 지워야 했다.
]
#sub([Volumes and a candidate cut],[부피와 절단 후보])
#t[
Let $j$ be the largest surviving exponent. Put $w=D 2^j$ and let $g=1$ in the weighted case, $g=2$ in the unit case. The surviving internal vertices of one branch of exponent $j$ have volume at least $(1-o(1))g w$. Every branch has internal volume at most $g w+3$. For example in the unit case with $k$ middle paths left, the internal volume is $2 k+3$.
][
살아 있는 가지의 최대 지수를 $j$라 하자. $w=D 2^j$로 두고 가중치가 있으면 $g=1$, 단위 비용이면 $g=2$로 쓴다. 지수가 $j$인 한 가지의 남은 내부 정점 부피는 $(1-o(1))g w$ 이상이다. 어느 가지의 내부 부피도 $g w+3$을 넘지 않는다. 예를 들어 단위 비용에서 가운데 경로가 $k$개 남으면 내부 부피는 $2 k+3$이다.
]
#t[
The branches at any one terminal contribute at most $C M w$ total volume, including their initial arcs, by $sum_(i=1)^j 2^i<2^(j+1)$ and $j<=2^j$. Core arcs have total cost $P=O(Q N^2)$ or $O(Q^2 N^2)$ with the added sets. Thus $Z=V/w<=C' N M$ for absolute constants once $N$ is large. By the choice of $D$,
][
$sum_(i=1)^j 2^i<2^(j+1)$과 $j<=2^j$에 따라 한 단말에 딸린 가지들의 부피는 첫 간선을 포함해도 $C M w$ 이하다. 중심부 간선 비용 합은 $P=O(Q N^2)$이고 새 집합을 더한 경우에는 $O(Q^2 N^2)$이다. 따라서 $N$이 크면 절대상수에 대해 $Z=V/w<=C' N M$이다. $D$를 고른 방식에 따라
]
$ (P ln(e C' N M w))/w=o(1) quad (w>=D). $
#t[
In the unit case $V>=N M L D$, hence $Z>=N M L/N>=M$. In either case the surviving interior of one largest branch gives an outgoing cut of cost one.
][
단위 비용에서는 $V>=N M L D$이므로 $Z>=N M L/N>=M$이다. 두 경우 모두 최대 지수인 한 가지의 남은 내부 정점을 택하면 유출 비용이 1이다.
]

#sub([A single dominant branch],[가지 하나의 부피가 클 때])
#t[
Write $lambda$ for the current minimum ratio. First suppose $Z<M$, possible only in the weighted graph. If $w<=V/2$, the candidate smaller side has volume at least $w/2$ since the branch interior has volume $w+1$. By Section 3 and monotonicity,
][
현재 최소 비율을 $lambda$라 하자. 가중치가 있어야 가능한 $Z<M$인 경우부터 본다. $w<=V/2$이면 가지 내부의 부피가 $w+1$이므로 후보의 작은 쪽 부피는 $w/2$ 이상이다. 3절의 부등식과 단조성에 따라
]
$ kappa lambda V <= (6 kappa Z)/(ln^alpha (e Z)) <= (6 kappa M)/(ln^alpha (e M)) < Q $
#t[
for large $K$. If $w>V/2$, no smaller side can exceed $V-w$ as one vertex has volume $w$. The candidate gives $V-w-1>=(V-w)/2$. Thus every denominator is at most six times its denominator. A permissible cut then costs at most $6kappa<Q$. Neither case can split the core.
][
가 큰 $K$에서 성립한다. $w>V/2$이면 한 정점의 부피가 $w$이므로 작은 쪽은 커도 $V-w$다. 후보는 $V-w-1>=(V-w)/2$를 준다. 따라서 어떤 분모도 후보 분모의 6배를 넘지 않는다. 허용한 절단의 비용은 $6kappa<Q$ 이하다. 두 경우 모두 중심부를 가를 수 없다.
]

#pagebreak()
#sec(11,[How much a core split must pay],[중심부 절단의 비용 하한])
#t[
Now $Z>=M$. The candidate has smaller volume between $(1-o(1)) g w$ and $3w$. In particular its fraction is at most $3/Z=o(1)$. Every allowed $F$ is at least $(1-o(1))q ln^alpha (1/q)$ as $q$ tends to zero, so
][
이제 $Z>=M$이다. 후보의 작은 쪽 부피는 $(1-o(1)) g w$ 이상 $3w$ 이하다. 특히 그 비율은 $3/Z=o(1)$ 이하다. 허용한 모든 $F$는 $q$가 0에 가까워질 때 $(1-o(1))q ln^alpha (1/q)$ 이상이므로
]
$ lambda <= (1+o(1))/(g w ln^alpha (Z/3)). #h(1.8em) (1) $
#t[
Let $S$ be a proposed source side splitting the core. Write $B_0$ for its outgoing cost on core arcs alone and $B$ for the full outgoing cost. Here $B>=B_0>=Q/2$. If some $x^-$ is in $S$ but $x^+$ is outside, its link costs at least $N Q$ even after replacement by paths. Yet by (1)
][
중심부를 가르는 절단의 출발 쪽을 $S$라 하자. 중심부에서만 나가는 비용을 $B_0$, 전체 유출 비용을 $B$라 하면 $B>=B_0>=Q/2$다. 어떤 $x^-$가 $S$ 안에 있고 $x^+$가 밖에 있다면 연결 간선을 경로로 바꾼 뒤에도 $N Q$ 이상 든다. 반면 식 (1)에 따라
]
$ kappa lambda V <= C_3 (kappa N M)/(ln^alpha M) < N Q $
#t[
for $K$ large. This excludes the split because $F<=1$.
][
가 큰 $K$에서 성립한다. $F<=1$이므로 이런 절단은 허용되지 않는다.
]
#sub([Terminals split in reverse],[거꾸로 갈린 단말])
#t[
Let $A$ count terminals with $x^+$ inside and $E$ those with $x^-$ outside. Put $r=min(A,E)$. A terminal split in reverse, with $x^-$ outside and $x^+$ inside, may be assigned to either side of a cut of $J$. Otherwise use the common side. Each old arc leaving the assigned side forces cost at least $Q$ on its own arc or paths in the actual cut. Hence
][
$x^+$가 안에 있는 단말 수를 $A$, $x^-$가 밖에 있는 단말 수를 $E$라 하고 $r=min(A,E)$로 두자. $x^-$가 밖에 있고 $x^+$가 안에 있는 단말은 $J$의 절단에서 어느 쪽에 놓아도 된다. 그 밖의 단말은 두 끝점이 속한 쪽에 둔다. 이렇게 놓은 출발 쪽에서 나가는 원래 간선마다 실제 절단에서 해당 간선이나 경로들이 비용 $Q$ 이상을 강제한다. 따라서
]
$ B_0 >= c_0 Q N H(s/N) quad (N-E<=s<=A, quad s in ZZ) $
#t[
by Lemma 3, since every integer in the interval is attainable. For $r>=1$ choose $s$ nearest $N/2$. If the interval contains the midpoint, the smaller count is at least $N/3$ and $r ln((e N)/r)<=N$. Otherwise the chosen smaller count equals $r$. This gives
][
가 보조정리 3에서 나온다. 구간 안의 모든 정수가 가능하기 때문이다. $r>=1$이면 $N/2$에 가장 가까운 $s$를 쓴다. 구간에 중점이 들어 있으면 작은 쪽 단말 수가 $N/3$ 이상이고 $r ln((e N)/r)<=N$이다. 그렇지 않으면 고른 절단의 작은 쪽 단말 수가 $r$이다. 따라서
]
$ B_0 >= c_1 Q r ln((e N)/r) quad (r>=1). $
#t[
Here $c_0,c_1>0$ are absolute. The estimate concerns actual core arcs and disregards every cut arc inside a branch.
][
여기서 $c_0,c_1>0$은 절대상수다. 이 하한은 실제 중심부의 간선만 세므로 가지에서 잘린 간선은 하나도 포함하지 않는다.
]

#sub([Possible terminal assignments],[단말을 놓을 수 있는 쪽])
#align(center,table(
 columns:(.9fr,.9fr,1.7fr),align:center,inset:(x:8pt,y:4pt),stroke:none,
 fill:(x,y)=>if y==0 {rgb("#e5efef")} else if calc.even(y) {rgb("#f1f5f9")},
 table.header([$x^-$],[$x^+$],t[Terminal in $J$][$J$에서의 단말]),
 [$in S$],[$in S$],t[Inside][안],
 [$in.not S$],[$in.not S$],t[Outside][밖],
 [$in.not S$],[$in S$],t[Either side][어느 쪽이든 가능],
 [$in S$],[$in.not S$],t[Excluded by the link][연결 간선 때문에 불가능]
))
#pagebreak()
#sec(12,[The contribution of the branches],[가지가 만드는 분모의 변화])
#t[
Form $S_0$ by moving the interiors of all surviving branches with both endpoints on the same side to that side. Leave other vertices unchanged. The two sides receive branch volume only from their respective $A$ or $E$ terminals, including the cost of initial arcs. At least one side of this auxiliary cut has volume at most $P+C M w r$.
][
양 끝점이 같은 쪽인 살아 있는 가지는 그 내부 정점도 모두 같은 쪽으로 옮겨 $S_0$를 만든다. 다른 정점은 그대로 둔다. 양쪽이 받는 가지 부피는 첫 간선의 비용까지 포함해 각각 $A$개 또는 $E$개로 센 단말에서만 온다. 따라서 이 보조 절단의 한쪽 부피가 $P+C M w r$ 이하다.
]
#t[
Write $W(X)=V F((v(X))/V)$. For $r>=1$, use $ln^alpha x<=ln x$ when $x>=e$. Section 3 gives
][
$W(X)=V F((v(X))/V)$라 쓰자. $x>=e$이면 $ln^alpha x<=ln x$이다. $r>=1$일 때 이 부등식과 3절의 추정으로
]
$ W(S_0)<=C_2 M w r ln((e N)/r). $
#t[
Use $P<=M w$, $V<=C' N M w$, and the bound $t ln((e V)/t)$ with the upper estimate for $t$ clipped at $V$. For $r=0$ use $P ln((e V)/P)$ instead. With (1) and the core estimates this gives, for any fixed $eta>0$,
][
를 얻는다. $P<=M w$, $V<=C' N M w$를 쓰고 $t$의 상한이 $V$보다 크면 $V$로 낮춰 $t ln((e V)/t)$에 넣으면 된다. $r=0$일 때는 $P ln((e V)/P)$를 쓴다. 식 (1)과 중심부 하한을 적용하면 고정된 $eta>0$에 대해
]
$ kappa lambda W(S_0) <= eta B_0. #h(1.8em) (2) $
#t[
Choose $K$ large enough depending also on $eta$, then $N$ large. Indeed $Q ln^alpha M>= K M a^alpha$, and for $r=0$ the left side is $o(1)$ by Section 10.
][
이때 $eta$도 고려해 $K$를 충분히 키운 뒤 $N$을 크게 잡는다. 실제로 $Q ln^alpha M>= K M a^alpha$이고 $r=0$이면 10절에 따라 좌변은 $o(1)$이다.
]
#sub([Exact cuts for $alpha=0$],[$alpha=0$인 정확한 절단])
#t[
For $alpha=0$ both functions are symmetric and subadditive on fractions with sum at most one. For $q$ use its piecewise linear formula or distance to the nearest integer. For $p(1-p)$ expand the product. By symmetry the increase on subtracting a fraction $u$ is also at most $F(u)$.
][
$alpha=0$이면 두 함수가 모두 대칭이고 합이 1 이하인 비율들에 대해 준가법적이다. 즉 $F(x+y)<=F(x)+F(y)$다. $q$에는 가장 가까운 정수까지의 거리를 쓰고 $p(1-p)$는 곱을 전개하면 된다. 대칭성에 따라 비율 $u$를 뺄 때도 증가량은 $F(u)$ 이하다.
]
#t[
For each branch changed in making $S_0$, let $z$ be the volume moved. Its actual cut arcs cost at least $lambda V F(z/V)$. To see this, put just those moved vertices on their original side with everything else on the common side of the endpoints. This gives the same cut arcs on the branch and no others. Summing over these disjoint contributions and using subadditivity to undo the moves gives
][
$S_0$를 만들 때 바꾼 가지마다 옮긴 부피를 $z$라 하자. 그 가지에서 실제로 잘린 간선의 비용은 $lambda V F(z/V)$ 이상이다. 옮긴 정점들만 원래 쪽에 놓고 나머지 전체를 양 끝점이 있던 쪽에 놓으면 그 가지에서는 똑같이 잘리고 다른 간선은 잘리지 않기 때문이다. 서로 겹치지 않는 이 비용을 더하고 이동을 되돌릴 때 준가법성을 쓰면
]
$ lambda W(S) <= lambda W(S_0)+B-B_0 < B, $
#t[
by (2) with $eta<1$ and $kappa=1$. This excludes every minimizing split of the core for $alpha=0$.
][
가 $eta<1$, $kappa=1$인 식 (2)에서 나온다. 따라서 $alpha=0$에서 최소 비율 절단은 중심부를 가를 수 없다.
]

#sub([A change in volume],[부피 변동 부등식])
#t[
For $alpha>0$, changing a fraction by $u$ in either direction increases $F$ by at most $g_1 (u)=u ln^alpha (e/u)$. For the displayed function in Section 1 use concavity, monotonicity and $abs(q(p')-q(p))<=abs(p'-p)$, writing $q$ as a function here. For $H$ use subadditivity on disjoint events and symmetry. For $phi$ a rise in the smaller fraction by $z<=u$ gives increase at most $z ln(1/z)$ by subadditivity of $z ln(1/z)$. A fall by $z$ gives increase at most $(1-ln 2)z$ by the derivative. In both cases use monotonicity of $g_1$.
][
$alpha>0$에서 비율이 어느 쪽으로든 $u$만큼 달라지면 $F$의 증가량은 $g_1 (u)=u ln^alpha (e/u)$ 이하다. 1절 함수에는 오목성과 단조성, 작은 쪽 비율의 변동도 $u$ 이하라는 사실을 쓴다. $H$에는 배반사건의 지시변수에 대한 엔트로피의 준가법성과 대칭성을 쓴다. $phi$의 경우 작은 쪽 비율이 $z<=u$만큼 오르면 $z ln(1/z)$의 준가법성으로 증가량이 $z ln(1/z)$ 이하다. $z$만큼 내리면 도함수로부터 증가량이 $(1-ln 2)z$ 이하다. 어느 경우든 $g_1$의 단조성을 적용하면 된다.
]
#pagebreak()
#sec(13,[Cuts allowed a fixed approximation factor],[고정 배수까지 허용하는 절단])
#t[
Suppose $alpha>0$. In forming $S_0$ the total volume moved is at most $(g w+3) B$. In fact each affected branch has both endpoints on the same side, and some traversal visits a vertex on the opposite side. Thus it contributes at least one unit of cost. This argument counts branches even if a deletion disables just one middle path.
][
$alpha>0$이라 하자. $S_0$를 만들 때 이동한 총부피는 $(g w+3) B$ 이하다. 바꾼 가지마다 양 끝점이 같은 쪽에 있고 한 통과 경로가 반대쪽 정점을 지난다. 따라서 비용이 적어도 1 든다. 가운데 경로를 하나만 끊었을 때도 그 가지를 셀 수 있다.
]
#t[
If $(g w+3) B>=V$, (1) gives $kappa lambda W(S)<=kappa lambda V=o(B)$ since $Z>=M$ and $alpha>0$. Otherwise the inequality for a change in volume applied to (2) gives
][
$(g w+3) B>=V$이면 $Z>=M$과 $alpha>0$에 의해 식 (1)에서 $kappa lambda W(S)<=kappa lambda V=o(B)$를 얻는다. 그 밖에는 식 (2)에 부피 변동 부등식을 적용한다.
]
$ kappa lambda W(S) &<= eta B_0 + kappa lambda (g w+3) B ln^alpha ((e V)/((g w+3) B)) \
 &<= eta B_0 + (1+o(1)) kappa B ((ln((2e Z)/Q))/(ln(Z/3)))^alpha. $
#t[
The latter estimate uses $B>=Q/2$ and (1). To bound the quotient use $M<=Z<=C' N M$ and $ln Q=a ln N+O(ln ln N)$. In particular
][
두 번째 부등식에 $B>=Q/2$와 식 (1)을 썼다. $M<=Z<=C' N M$과 $ln Q=a ln N+O(ln ln N)$을 쓰면
]
$ (ln((2e Z)/Q))/(ln(Z/3)) = 1-(ln(Q/(6e)))/(ln(Z/3)) <= 1/(1+a)+o(1). $
#t[
Thus $kappa lambda W(S)<B$ for large $N$. Indeed, before choosing $K$ take $0<eta<(1-kappa/(1+a)^alpha)/2$ and use $B_0<=B$. A permissible cut would require the opposite weak inequality. This contradicts every premature split of the core.
][
따라서 큰 $N$에서는 $kappa lambda W(S)<B$다. $K$를 정하기 전에 $0<eta<(1-kappa/(1+a)^alpha)/2$로 잡고 $B_0<=B$를 쓰면 된다. 허용한 절단에는 반대 부등식이 필요하다. 이로써 중심부가 일찍 갈라진다는 가정은 모순이다.
]
#sub([The cost before separation],[중심부가 갈라지기 전의 비용])
#t[
Combining the two cases of $alpha$ and using the benchmarks of Section 9 gives
][
두 경우를 합치고 9절에서 구한 최적값의 상한을 쓰면
]
$ ALG >= (N M L)/2 = Omega(Q N L ln^alpha N), \
 ALG/OPT = Omega(L ln^alpha N), quad ALG/LP = Omega(L ln^(1+alpha) N). $
#t[
The constants are independent of $L$ in the weighted construction. The estimates are uniform once $N$ is above a fixed threshold, even when $L$ grows and $N$ stays fixed.
][
가중치가 있는 예에서 상수는 $L$에 무관하다. $N$이 고정된 기준 이상이면 추정이 한꺼번에 성립한다. $L$이 커질 때 $N$까지 무한히 키울 필요는 없다.
]

#sub([Two effects of the exponent $a$],[지수 $a$의 두 역할])
#t[
Increasing $a$ permits a larger approximation factor because each cut that changes the core must pay a cost of at least $Q/2$. The logarithm of this quantity is $a ln N+O(ln ln N)$, the subtracted term in the quotient estimate. For the unit graph, on the other hand, $a<1$ keeps the cost of the extra arcs in Section 9 within the fractional budget. Together these two estimates give the range $kappa<2^alpha$.
][
중심부를 바꾸는 절단은 비용을 $Q/2$ 이상 내야 한다. 그 로그는 $a ln N+O(ln ln N)$이다. 위의 로그 비율을 구할 때 이만큼을 분자에서 빼므로 $a$를 키우면 더 큰 근사 배수도 허용할 수 있다. 단위 비용에서는 $a<1$로 잡으면 9절의 추가 비용이 분수 해에 허용한 범위에 들어간다. 두 추정에서 $kappa<2^alpha$라는 범위를 얻는다.
]
#pagebreak()
#sec(14,[Fitting the order and the cost range],[정점 수와 비용 범위 맞추기])
#t[
For $L=floor(log_2 N)$ the orders of both graphs and their maximum costs are polynomial in $N$ with exponents depending only on $a$. Indeed the core has order $O(N)$ before replacement and $O(N+Q N^2+Q)$ after it. There are $N M L$ branches with internal size at most $O(D N)$ each. Take $N=floor(n^delta)$ for a small enough fixed $delta>0$ depending only on $a$ and pad with isolated vertices.
][
$L=floor(log_2 N)$이면 두 그래프의 정점 수와 최대 비용은 $N$의 다항식으로 제한되며 차수는 $a$에만 의존한다. 중심부 정점 수는 경로로 교체하기 전 $O(N)$, 교체한 뒤 $O(N+Q N^2+Q)$이다. 가지는 $N M L$개이고 가지마다 내부 정점 수는 $O(D N)$ 이하다. $a$에 따라 충분히 작은 $delta>0$을 고정하고 $N=floor(n^delta)$로 잡아 고립 정점을 보탠다.
]
#t[
This proves the polynomial claim. In the unit case it covers all $R<=n^100$, since $d,U$ both have order $ln n$ with absolute comparisons there. For $R>n^100$ take the weighted graph. Using $p_0$ from Section 8, choose a fixed $N_0$ above all the thresholds and set
][
이로써 다항식 비용에 대한 결론이 나온다. 단위 비용 예는 $R<=n^100$인 범위 전체를 다룬다. 이 범위에서 $d,U$는 모두 절대상수 범위에서 $ln n$ 차수다. $R>n^100$일 때는 가중치가 있는 예를 쓴다. 8절의 $p_0$를 쓰고 앞의 모든 기준을 넘는 $N_0$를 고정해 다음과 같이 둔다.
]
$ beta=1/(2p_0), quad N=max(N_0,floor((n/d)^beta)), quad L=floor(d/(32N_0^(1+a))). $
#t[
Now $L=Theta(d)$ and $ln N=Theta(U)$. The order $O(N)+2N M L$ is at most $n$ for large $n$, since $M<=2 N^a$, $N<=N_0(n/d)^beta$ and $beta(1+a)<1$. Pad by isolates. All costs are positive integers and the largest is at most
][
이제 $L=Theta(d)$이고 $ln N=Theta(U)$다. $M<=2N^a$, $N<=N_0(n/d)^beta$, $beta(1+a)<1$이므로 큰 $n$에서 정점 수 $O(N)+2N M L$은 $n$ 이하다. 고립 정점을 채운다. 모든 비용은 양의 정수이며 최대 비용은 다음 값 이하다.
]
$ N^(p_0) 2^L <= N_0^(p_0) sqrt(n) sqrt(n R)<=R. $
#t[
This proves Theorems 1 and 2. The number 100 merely separates two parameter choices. Neither theorem identifies it as a threshold.
][
따라서 정리 1과 정리 2가 성립한다. 지수 100은 매개변수를 고르는 두 경우를 나누려고 쓴 값이다. 이 지수가 실제 경계라는 뜻은 없다.
]

#sub([An example with equal cycle lengths],[모든 순환의 길이가 같은 예])
#thm(t[Proposition 4][명제 4],t[
Fix $0<eta<1$ and $0<=alpha<=1$. For all large $n$ and integers $2<=h<=n^(1-eta)$, simple unit-cost examples on $n$ vertices have every cycle of length $4h$, $LP=OPT$, and $ALG/OPT=Omega_(eta,alpha)(ln^(1+alpha) n)$ for every exact run.
][
$0<eta<1$, $0<=alpha<=1$을 고정하자. 큰 $n$과 정수 $2<=h<=n^(1-eta)$에 대해 정점 $n$개인 단위 비용 단순 그래프 중 모든 순환의 길이가 $4h$이고 $LP=OPT$이며 모든 정확한 실행에서 $ALG/OPT=Omega_(eta,alpha)(ln^(1+alpha) n)$인 예가 있다.
])
#t[
Take $M=floor((sqrt(n/h))/5)$ and vertices $r,s$. For $1<=i<=M$ create two new vertices $a_i,b_i$ and form the forward branch
][
$M=floor((sqrt(n/h))/5)$로 두고 정점 $r,s$를 잡는다. $1<=i<=M$마다 새 정점 $a_i,b_i$를 두고 다음과 같은 순방향 가지를 만든다.
]
$ r arrow.r a_i arrow.r b_i arrow.r s, quad
 c_i=max(1,floor((M ln^alpha (i+1))/(100i))). $
#t[
Replace the three steps by $c_i,M,c_i$ paths respectively, each with $h$ arcs. Add $M$ such paths back from $s$ to $r$. All paths use private interiors. The graph fits since its order is at most $2+2M+(h-1)(3 M^2+M)$. Pad by isolates.
][
세 구간에 각각 경로 $c_i,M,c_i$개를 두고 모든 경로는 간선 $h$개로 잇는다. $s$에서 $r$로 돌아가는 경로도 같은 길이로 $M$개 둔다. 경로마다 내부 정점은 따로 둔다. 정점 수는 $2+2M+(h-1)(3 M^2+M)$ 이하이므로 고립 정점을 더해 맞출 수 있다.
]
#t[
In this example a minimum feedback set is visible at the returns. The local rule keeps these returns intact while disabling the more numerous forward paths. The argument must also exclude cuts through only private interiors, since a path may be much longer than the number of branches.
][
이 예에서는 복귀 경로를 보면 최소 피드백 간선 집합을 바로 찾을 수 있다. 절단 규칙은 복귀 경로를 그대로 둔 채 더 많은 순방향 경로를 끊는다. 한 경로의 길이가 가지 수보다 훨씬 클 수도 있어 경로 내부 정점만 잘라 내는 경우까지 배제해야 한다.
]
#pagebreak()
#sec(15,[Proof for equal cycle lengths],[순환 길이가 같은 경우의 증명])
#t[
Each cycle follows one branch and one return. The $c_i$ decrease weakly by the derivative of $(ln^alpha (x+1))/x$. Since $1<=c_i<=M$, there are $M$ arc-disjoint cycles. Breaking all returns gives $OPT=LP=M$ by summing the constraints for these cycles.
][
각 순환은 가지 하나와 복귀 경로 하나를 따른다. $(ln^alpha (x+1))/x$의 도함수를 보면 $c_i$는 증가하지 않는다. $1<=c_i<=M$이므로 서로 간선이 겹치지 않는 순환이 $M$개 있다. 이들의 제약을 더하고 모든 복귀 경로를 끊는 해와 비교하면 $OPT=LP=M$이다.
]
#t[
Suppose the only nonsingleton component consists of $t>=sqrt(M)$ intact branches and all returns. Let $j$ be the largest remaining index. The branch excluding $r,s$ has volume $w=h M+(2h-1)c_j$ and outgoing cost $c_j$. Since $sum_i c_i=O(M ln^2 M)$, we have $V=(1+o(1))h M t$ and $w/V<=3/t$. Its ratio bounds the minimum $lambda$, uniformly in the indicated range,
][
유일한 비자명 강연결 성분에 온전한 가지 $t>=sqrt(M)$개와 모든 복귀 경로가 남았다고 하자. 남은 최대 첨자를 $j$라 하자. $r,s$를 뺀 해당 가지의 부피는 $w=h M+(2h-1)c_j$이고 유출 비용은 $c_j$다. $sum_i c_i=O(M ln^2 M)$이므로 $V=(1+o(1))h M t$이고 $w/V<=3/t$다. 따라서 이 범위에서 최소 비율 $lambda$는
]
$ lambda V <= (1+o(1)) (t c_j)/(ln^alpha t), quad lambda < 1/(h ln((e V)/h)). $
#t[
Indeed $j>=t$ gives $c_j<=max(1,(M ln^alpha (t+1))/(100 t))$, and the second bound follows since $ln((e V)/h)=O(ln M)$. For $alpha>0$ the first bound is strictly below both $M$ and $t c_j$ for large $M$. For $alpha=0$ use $t c_j<=M$ and $F<=1/2$. No minimizing cut separates $r,s$. It would cost at least $M$ in the return direction or $sum c_i>=t c_j$ over remaining branches in the other, by disjoint paths.
][
를 만족한다. $j>=t$에서 $c_j<=max(1,(M ln^alpha (t+1))/(100 t))$이고 $ln((e V)/h)=O(ln M)$이므로 두 번째 부등식도 나온다. $alpha>0$이면 큰 $M$에서 첫 상한은 $M$과 $t c_j$보다 모두 작다. $alpha=0$이면 $t c_j<=M$과 $F<=1/2$을 쓴다. 따라서 최소 절단은 $r,s$를 가르지 못한다. 갈라놓으려면 간선이 겹치지 않는 경로 때문에 복귀 방향에서는 $M$ 이상, 반대 방향에서는 남은 가지에 걸쳐 $sum c_i>=t c_j$ 이상 든다.
]
#sub([Which vertices can be removed],[떨어져 나갈 수 있는 정점])
#t[
All functions are subadditive on fractions of disjoint parts. For $g_1 (q)$ use concavity and symmetry of this function of $p$. For $H$ and $p(1-p)$ see Section 12. For $phi$, take $a>=b>0$, $a+b<=1$. Up to $1/2$ use subadditivity of $x ln(1/x)$. If $a+b>1/2$, the derivative from $a$ to $a+b$ wherever it exists is at most $ln(1/b)$.
][
허용한 함수는 모두 서로 겹치지 않는 부분들의 비율에 대해 준가법적이다. $g_1 (q)$는 $p$의 함수로 오목하고 대칭이다. $H$와 $p(1-p)$에는 12절을 쓴다. $phi$는 $a>=b>0$, $a+b<=1$을 잡자. 합이 $1/2$ 이하이면 $x ln(1/x)$의 준가법성을 쓰면 된다. 합이 더 크면 $a$에서 $a+b$까지 도함수가 존재하는 두 구간 모두에서 그 값이 $ln(1/b)$ 이하다.
]
#t[
Split the side avoiding $r,s$ into parts by branch or individual return. Costs add. Each nonempty part alone has ratio at least $lambda$ in the chosen direction, hence exactly $lambda$ by subadditivity. A part avoiding all $a_i,b_i$ meets some $l$ private path interiors. Its cost is at least $l$, its volume at most $h l<=V$, giving ratio at least $1/(h ln((e V)/h))$, impossible.
][
$r,s$가 없는 쪽을 가지별로, 복귀 경로별로 나눈다. 비용은 합해진다. 빈 부분을 제외하면 각 부분만 따로 잘라도 같은 방향의 비율이 $lambda$ 이상이므로 준가법성에 의해 정확히 $lambda$다. $a_i,b_i$가 하나도 없는 부분이 경로 내부 $l$곳과 만나면 비용은 $l$ 이상이고 부피는 $h l<=V$ 이하다. 따라서 비율이 $1/(h ln((e V)/h))$ 이상이어서 모순이다.
]
#t[
An affected branch costs at least $c_i$ since $c_i$ arc-disjoint paths pass through the separated vertex. All traversals use that vertex, so the branch cannot remain on a cycle. At least one branch survives because otherwise the cost would be at least $t c_j$, excluded above. Only intact branches and returns remain in the component. Induction gives cost at least
][
따라서 각 해당 가지의 모든 통과 경로가 끊긴다. 분리된 정점을 지나는 경로 $c_i$개가 간선을 공유하지 않으므로 비용은 $c_i$ 이상이다. 앞의 추정상 가지 하나는 반드시 남는다. 성분에는 온전한 가지와 복귀 경로만 남으므로 귀납하면 총비용은
]
$ sum_(i=ceil(sqrt(M))+1)^M c_i = Omega(M ln^(1+alpha) M). $
#t[
Indeed the sum is over the smallest costs that could have been paid. Use $floor(x)>=x-1$, $ln(i+1)>= (ln M)/2$ throughout this tail, and the harmonic sum of order $ln M$. Finally $ln M=Omega_eta (ln n)$.
][
이상이다. 지불할 수 있는 가장 작은 비용들만 합했다. $floor(x)>=x-1$을 쓰면 이 범위에서 $ln(i+1)>=(ln M)/2$이고 조화합이 $ln M$ 차수이므로 위 추정을 얻는다. 마지막으로 $ln M=Omega_eta (ln n)$이다.
]

#pagebreak()
#sec(16,[Scope and references],[적용 범위와 참고문헌])
#sub([A weak diameter stopping test],[약한 지름에 따른 종료 조건])
#t[
Consider the unit-cost examples for $alpha=1$, $1<=kappa<2$. Take optimal lengths in the cycle relaxation. They exist since lengths can be capped at one. Add $LP$ divided by the arc count to each length, giving positive lengths $ell$ of sum $2 LP$. Every two distinct mutually reachable vertices have original distances summing to at least one across the two directions. Thus every surviving nonsingleton strongly connected component has weak diameter at least $1/2$, where weak diameter uses the maximum original distance over ordered pairs.
][
$alpha=1$, $1<=kappa<2$일 때 단위 비용 예를 보자. 순환 제약에서 길이는 1로 제한해도 되므로 최적해가 존재한다. 최적 길이마다 $LP$를 간선 수로 나눈 값을 더하면 양의 길이 $ell$의 합은 $2 LP$다. 서로 도달할 수 있는 두 다른 정점 사이에서 원래 그래프의 양방향 거리 합은 1 이상이다. 따라서 정점이 둘 이상 남은 강연결 성분의 약한 지름은 $1/2$ 이상이다. 약한 지름은 성분 안의 모든 순서쌍에 대해 원래 그래프에서 잰 거리의 최댓값이다.
]
#t[
Keep the cut ratios unchanged, using lengths only to stop at weak diameter $D=1/3$. The rule still continues to acyclicity. Every run has
][
절단 비율은 그대로 쓰고 길이는 약한 지름 $D=1/3$에서 멈추는 데만 쓰자. 여전히 순환이 없어질 때까지 진행하므로 모든 실행에서
]
$ (D ALG)/(sum_e ell_e) = ALG/(6 LP) = Omega_kappa (ln^3 n). $
#t[
A marginal deletion bound $L ell_e/D$ would upper bound the expected left side by $L$ by summation. This limitation applies to the stated rules. The optimal loss for unrestricted directed low-diameter decomposition remains open here. The literature search did not establish priority.
][
간선별 삭제 확률이 $L ell_e/D$ 이하라면 합을 취해 좌변의 기댓값이 $L$ 이하임을 얻는다. 이 한계는 여기서 분석한 규칙에 적용된다. 일반 유향 저지름 분해의 최적 손실은 풀지 못했다. 문헌 조사로 결과의 선후 관계를 확정하지 않았다.
]
#sub([Checks and limits],[검사와 한계])
#t[
The finite checks illustrate comparisons and counting on smaller inputs. None of the proofs depends on them. The cost of finding a qualifying cut is outside our analysis. The lower bounds apply even with unlimited computation for the prescribed local choice.
][
작은 입력에서 절단을 비교하고 순환의 개수를 세어 확인했다. 증명은 이 계산에 의존하지 않는다. 조건을 만족하는 절단을 찾는 데 드는 계산량은 다루지 않았다. 정해진 규칙에 따라 절단을 고를 때는 계산량에 제한을 두지 않아도 하한이 성립한다.
]
#sub([References],[참고문헌])
#block[
  #set par(justify:false,leading:.61em,spacing:.84em,hanging-indent:1.65em)
  #set text(font:("Libertinus Serif","New Computer Modern"),size:11.1pt,lang:"en")
  \[1\] #h(.26em) Karl Bringmann, Nick Fischer, Bernhard Haeupler and Rustam Latypov.
  _Near-Optimal Directed Low-Diameter Decompositions._ ICALP 2025, Article 35.
  #link("https://doi.org/10.4230/LIPIcs.ICALP.2025.35")[DOI 10.4230/LIPIcs.ICALP.2025.35].
  #link("https://arxiv.org/pdf/2502.05687v1")[arXiv version], Section 2. <bfhl>

  \[2\] #h(.26em) Guy Even, Joseph Naor, Baruch Schieber and Madhu Sudan.
  _Approximating Minimum Feedback Sets and Multicuts in Directed Graphs._ Algorithmica 20 (1998), 151-174.
  #link("https://doi.org/10.1007/PL00009191")[DOI 10.1007/PL00009191].
  #link("https://people.csail.mit.edu/madhu/papers/1995/fes-journ.pdf")[Full text]. <enss>

  \[3\] #h(.26em) Tom Leighton and Satish Rao.
  _Multicommodity Max-Flow Min-Cut Theorems and Their Use in Designing Approximation Algorithms._ Journal of the ACM 46 (1999), 787-832.
  #link("https://doi.org/10.1145/331524.331526")[DOI 10.1145/331524.331526].
  #link("https://www.cs.cornell.edu/~abrahao/tdg/papers/p787-leighton.pdf")[Full text], Sections 2.3, 2.4 and 3.9. <lr>

  \[4\] #h(.26em) Jason Li.
  _Simpler and Faster Directed Low-Diameter Decompositions._
  #link("https://arxiv.org/abs/2505.10244v3")[arXiv 2505.10244v3] (2025).
  #link("https://arxiv.org/pdf/2505.10244v3")[Full text], analysis of Algorithm 2. <li>

  \[5\] #h(.26em) T-H. Hubert Chan and Bintao Sun.
  _An SDP Primal-Dual Approximation Algorithm for Directed Hypergraph Expansion and Sparsest Cut with Product Demands._
  #link("https://arxiv.org/abs/1805.02042")[arXiv 1805.02042] (2018).
  #link("https://arxiv.org/pdf/1805.02042")[Full text], Fact 1.1. <cs>

  \[6\] #h(.26em) Ravi Kannan, Santosh Vempala and Adrian Vetta.
  _On Clusterings: Good, Bad and Spectral._ Journal of the ACM 51 (2004), 497-515.
  #link("https://faculty.cc.gatech.edu/~vempala/papers/jacm-spectral.pdf")[Full text], Theorem 3.1. <kvv>

  \[7\] #h(.26em) Moses Charikar and Vaggos Chatziafratis.
  _Approximate Hierarchical Clustering via Sparsest Cut and Spreading Metrics._
  #link("https://arxiv.org/pdf/1609.09548")[arXiv 1609.09548] (2016), Section 2. <cc>
]
  ]
}

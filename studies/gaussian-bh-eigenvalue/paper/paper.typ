#let ko = sys.inputs.at("lang", default: "en") == "ko"
#let tr(en, kr) = if ko { kr } else { en }
#let title = tr("Sharp false discovery rates for Gaussian BH with a lower eigenvalue bound", "상관행렬의 최소 고윳값과 가우시안 BH 검정의 최대 거짓 발견률")
#let running = tr("Gaussian BH with a lower eigenvalue bound", "가우시안 BH 검정의 최대 거짓 발견률")
#let author = "HyeongJun Yeo"
#set document(title: title, author: author, date: datetime(year: 2026, month: 12, day: 26))
#let ink = rgb("#15202a")
#let accent = rgb("#125450")
#let subtle = rgb("#4c6167")
#let pale = rgb("#edf5f3")
#let bodyfont = tr(("New Computer Modern",), ("Pretendard", "New Computer Modern"))
#let headfont = tr("New Computer Modern", "Pretendard")
#set page(paper: "a4", margin: (x: 24mm, top: 25mm, bottom: 24mm),
  header-ascent: 7mm, footer-descent: 8mm,
  header: context if counter(page).get().first() > 1 [
    #set text(font: headfont, size: 8.7pt, fill: subtle, weight: tr(400, 500))
    #tr[H. J. Yeo][여형준] #h(1fr) #running
    #v(-4pt)#line(length: 100%, stroke: .38pt + subtle)
  ],
  footer: context [
    #set text(font: headfont, size: 8.5pt, fill: subtle)
    #tr[26 December 2026][2026년 12월 26일] #h(1fr) #counter(page).display()
  ])
#set text(font: bodyfont, lang: tr("en","ko"), size: tr(11pt,10.3pt), fill: ink, hyphenate: not ko)
#set par(leading: tr(.66em,.88em), spacing: tr(.90em,1em), justify: true, linebreaks: "optimized")
#show math.equation: set text(font: "New Computer Modern Math", size: tr(1em,1.045em))
#show math.equation.where(block: true): set block(above: .9em, below: .9em, breakable: false)
#show math.equation.where(block: false): it => if repr(it.body).len() < 340 { box(it) } else { it }
#show link: set text(fill: accent)
#show heading: set text(font: headfont, weight: 700, fill: accent)
#show heading.where(level: 1): set text(size: tr(15pt,14.3pt))
#show heading.where(level: 2): set text(size: tr(12pt,11.7pt), fill: ink, weight: tr(700,600))
#show heading.where(level: 1): set block(above: 1.5em, below: .9em, sticky: true)
#show heading.where(level: 2): set block(above: 1.15em, below: .65em, sticky: true)
#let sec(n,en,kr) = heading(level: 1)[#n#h(.65em)#tr(en,kr)]
#let sub(en,kr) = heading(level: 2)[#tr(en,kr)]
#let lead(en,kr) = text(weight: tr(700,650), tr(en,kr))
#let panel(body) = block(width: 100%, above: .9em, below: .9em, inset: (x: 11pt, y: 9pt),
   fill: pale, stroke: (left: 1.7pt + accent), breakable: false, body)
#let num(n, body) = {
  set math.equation(numbering: (..args) => text(font: bodyfont, size: .91em, fill: subtle)[(#n)])
  body
}
#let ind = math.bb("1")
#let Rn = math.bb("R")
#let FDP = math.op("FDP")
#let FDR = math.op("FDR")
#let trm = math.op("tr")
#let dist = math.op("dist")
#let displaytitle = tr[Sharp false discovery rates for Gaussian \ BH with a lower eigenvalue bound][상관행렬의 최소 고윳값과 \ 가우시안 BH 검정의 최대 거짓 발견률]
#let start() = {
  set par(justify: false, leading: .45em)
  text(font: headfont, weight: tr(700,600), fill: accent, size: 9.6pt,
       tr[Multiple testing][다중 검정])
  v(.6em)
  block(width: 100%, text(font: headfont, size: tr(21pt,20pt), weight: tr(700,800), fill: ink, displaytitle))
  v(.35em)
  text(size: tr(11pt,10pt), weight: tr(400,500))[HyeongJun Yeo, College of Pharmacy, Yonsei University]
  v(.3em)
  line(length: 100%, stroke: .65pt + accent)
  v(.4em)
}
#let reference(n,who,name,info,url) = block(above: .84em, breakable: false)[
  #set par(justify: false, leading: .5em, hanging-indent: 1.8em)
  #box(width:1.8em)[#n.]#who #link(url)[#name] #info
]
#start()

#tr[
At level $q$, what is the largest false discovery rate of the Benjamini–Hochberg procedure (BH) if each Gaussian observation retains an independent noise component? We determine the leading constant without a bound on the dimension, the number of common factors or the number of signals.
][
각 관측값에 독립적인 가우시안 잡음이 남아 있을 때, 벤자미니와 호크버그의 다중 검정 절차(BH)를 명목 수준 $q$로 적용하면 거짓 발견률은 어디까지 올라갈까? 검정 수, 공통 요인 수, 신호 수를 제한하지 않고 최댓값의 선도상수를 구했다.
]
#panel[
#lead[Theorem 1][정리 1]
#parbreak()
#tr[
Let $D=log(1/q)$ and let $0<lambda=lambda(q)<1$. Let $F_c (q,lambda)$ be the supremum of the false discovery rate over all finite Gaussian mean vectors and correlation matrices $Sigma ≽ lambda I$. Put $c=1$ for right-sided tests and $c=2$ for two-sided tests. If $(lambda D)/(log D)^2 -> infinity$, then as $q arrow.b 0$,
][
$D=log(1/q)$, $0<lambda=lambda(q)<1$로 둔다. 유한 차원의 모든 가우시안 평균 벡터와 $Sigma ≽ lambda I$를 만족하는 모든 상관행렬에서 거짓 발견률의 상한값을 $F_c (q,lambda)$로 쓴다. 오른쪽 단측 검정은 $c=1$, 양측 검정은 $c=2$다. $(lambda D)/(log D)^2 -> infinity$이면 $q arrow.b 0$일 때 다음 식이 성립한다.
]
#num(1)[$ F_c (q,lambda) ∼ (q sqrt(D))/(c sqrt(pi)). $]
#tr[
In particular, every fixed lower bound in $(0,1)$ gives the same equivalent. The result also allows the lower bound to tend to one.
][
따라서 $(0,1)$ 안의 어느 값으로 최소 고윳값의 하한을 고정해도 점근식은 같다. 하한이 1에 가까워져도 성립한다.
]
]
#sec(1,[Scope and prior bounds],[결과의 범위와 선행 연구])
#tr[
Here $Sigma ≽ lambda I$ means that $Sigma-lambda I$ is positive semidefinite. One may split off noise of variance $lambda$ independently in every score. The condition permits the remaining dependence to have arbitrarily high rank. At the endpoint $lambda=1$, independence gives $F_c=q$ exactly. Taking the supremum over dimension at each level matters.
][
$Sigma ≽ lambda I$는 $Sigma-lambda I$가 양의 준정부호라는 뜻이다. 각 검정통계량에서 분산이 $lambda$인 잡음을 서로 독립적으로 분리할 수 있다. 이 잡음을 뺀 뒤에도 공통 요인이 얼마든지 남아 있을 수 있다. $lambda=1$이면 독립이므로 $F_c=q$다. 이 차이는 $q$마다 검정 수를 다시 고를 수 있기 때문에 생긴다.
]

#tr[
Lei \[1\] obtained the lower constants in (1). Wei \[2, Theorem 4.1\] proved the equivalents for a fixed number of factors. Wei's Theorem 5.1 bounds the rate with a fixed eigenvalue bound in terms of the number of signals and Section 7 asks about unrestricted signal counts. Theorem 1 covers that case. Wei's Proposition 4.5 already attains the lower constants with small pairwise correlations and a common signal mean. Our lower construction also allows an arbitrary prescribed lower cutoff on the selected score.
][
Lei \[1\]는 식 (1)의 상수를 하한으로 얻었다. Wei \[2, 정리 4.1\]는 공통 요인 수가 고정돼 있을 때 같은 점근식을 증명했다. Wei의 정리 5.1은 최소 고윳값에 양의 하한을 두고 신호 수에 따라 거짓 발견률의 상계를 구했다. 7절에서 남겨 둔 신호 수 제한 없는 경우를 정리 1이 해결한다. Wei의 명제 4.5는 신호 평균이 같고 각 쌍의 상관이 작을 때도 같은 하한을 얻었다. 여기서는 선택한 검정통계량의 문턱에 임의의 하한을 추가해도 이 상수에 도달할 수 있음을 보인다.
]

#tr[
For unrestricted Gaussian dependence, Hoxha \[3\] constructs rates of order $q D$ even with positive definite covariance. A positive eigenvalue at each individual dimension therefore does not suffice for (1). Our result leaves the unrestricted leading constant open.
][
Hoxha \[3\]는 상관행렬이 양의 정부호여도 고윳값의 크기를 제한하지 않으면 $q D$ 차수까지 올라가는 예를 구성했다. 개별 행렬의 고윳값이 모두 양수라는 사실만으로 식 (1)을 보장할 수는 없다. 상관을 제한하지 않은 경우의 선도상수는 미해결이다.
]
#v(1fr)
#text(size: 8.7pt, fill: subtle)[#tr[AI-assisted mathematical research. Human expert review pending.][AI를 활용해 얻은 수학 연구 결과다. 아직 전문가의 검토를 받지 않았다.]]


#pagebreak()
#sec(2,[Tests, ranks and the finite bound],[검정 방식과 순위별 상계])

#tr[
Let $Z ∼ N_m (mu,Sigma)$, $m≥1$, with unit marginal variances and deterministic real means. Denote standard normal density, distribution and upper tail by $phi,Phi,Q$. Use one row of the following table throughout. All indicated nulls are true. All other indices are signals.
][
각 관측값의 분산이 1인 $Z ∼ N_m (mu,Sigma)$를 생각하자. $m≥1$이고 평균은 모두 미리 정한 실수다. 표준정규분포의 밀도, 누적분포함수, 위쪽 꼬리확률을 각각 $phi,Phi,Q$로 쓴다. 한 번에 아래 표의 한 행만 적용한다. 참인 귀무가설 이외의 검정을 신호라 부른다.
]
#align(center)[
#table(columns: (auto, auto, auto, auto), align: (left,center,center,center),
 stroke: (x,y) => (top: if y < 2 { .45pt+subtle } else { none }, bottom: if y == 2 {.45pt+subtle} else {none}),
 inset:(x:11pt,y:5pt),
 [#tr[Convention][검정 방식]],[$c$],[$p_i$],[#tr[True null][참인 귀무가설]],
 [#tr[Right-sided][오른쪽 단측]], [$1$], [$Q(Z_i)$], [$mu_i ≤ 0$],
 [#tr[Two-sided][양측]], [$2$], [$2 Q(abs(Z_i))$], [$mu_i=0$])
]
#tr[
BH sets $R$ to the largest $k in {1,…,m}$ with at least $k$ p-values at most $q k/m$, and to zero if there is no such rank. If $R>0$, reject all p-values at most $q R/m$. There are exactly $R$ rejections by maximality. Otherwise reject none. Let $V$ count rejected true nulls. The false discovery proportion and its expectation are
][
$p$값이 $q k/m$ 이하인 검정이 $k$개 이상인 순위 $k in {1,…,m}$ 중 가장 큰 값을 $R$로 잡는다. 그런 순위가 없으면 $R=0$으로 두고 아무것도 기각하지 않는다. $R>0$이면 $p$값이 $q R/m$ 이하인 가설을 모두 기각한다. $R$의 최대성에 따라 정확히 $R$개를 기각한다. 이 중 참인 귀무가설의 수를 $V$라 한다. 거짓 발견 비율과 그 기댓값인 거짓 발견률은 다음과 같다.
]
$ FDP=V/(R ∨ 1), quad FDR=E FDP. $
#tr[Here $R ∨ 1=max(R,1)$. For positive ranks define the selected score $X$ and the rank function $k$ by][여기서 $R ∨ 1=max(R,1)$이다. $R>0$일 때 선택된 문턱 $X$와 순위 함수 $k$를 다음처럼 정의한다.]
#num(2)[$ u=Q^(-1) (q/c), quad x_m = Q^(-1) (q/(c m)), quad
 X=Q^(-1) ((q R)/(c m)), quad k(x)=(c m Q(x))/q. $]
#tr[
Write $N(x)$ for the number of scores at least $x$ in the right-sided case or at least $x$ in absolute value in the two-sided case. Then $u≤X≤x_m$, $N(X)=k(X)=R$ and $N(y)<k(y)$ for $0<y<X$. Otherwise $N(y)$ itself would be a larger successful rank. This also handles ties.
][
$N(x)$는 단측에서 $Z_i≥x$, 양측에서 $abs(Z_i)≥x$인 검정의 수다. $u≤X≤x_m$이고 $N(X)=k(X)=R$이다. $0<y<X$이면 $N(y)<k(y)$다. 이를 어기면 $N(y)$ 자체가 $R$보다 큰 기각 가능 순위가 된다. 동점이 있어도 같은 논리가 성립한다.
]
#sub[Quantitative form of Theorem 1][정리 1의 유한 표본 상계]
#tr[For the upper bound assume $D≥10^100$, $sigma sqrt(D)≥10^12 log D$ with the following notation.][상계를 구할 때는 $D≥10^100$, $sigma sqrt(D)≥10^12 log D$로 가정한다. 기호는 다음과 같다.]
$
 sigma^2=min(1/4,lambda), quad r=sqrt(1-sigma^2), quad eta=(100 log D)/D, quad U_0=sqrt(2 D),\
 H=(1+eta) U_0, quad T_0=(1+4 eta) U_0, quad w_0=sqrt(40 log D),\
 ell=(10^6 log D)/sqrt(D), quad rho=ell/sigma ≤10^(-6), quad tau=sigma(1+rho).
$
#tr[We prove the following uniform estimate.][차원과 평균에 관계없이 다음 상계가 성립함을 보인다.]
#num(3)[$ FDR ≤ q [ 100+ log(q/(c Q(T_0))) + (1+10 rho)/c (10+(H+w_0)/sqrt(2 pi)) ]. $]
#tr[
The large numerical cutoffs give slack in the proof. Formula (3) is for an asymptotic result. It does not estimate the worst FDR at ordinary testing levels.
][
상수를 넉넉히 잡아 부등식을 단순화했다. 식 (3)은 점근식을 증명하기 위한 식이다. 일상적인 유의수준에서 최악의 거짓 발견률을 추정하는 용도로 쓸 수 없다.
]

#pagebreak()
#sec(3,[Reduction to a Gaussian probability],[가우시안 확률로의 변환])

#tr[
We use the following tail inequalities. Integration by parts gives the first pair. Integrating the hazard $h(x)=phi(x)/Q(x)≥x$ gives the ratio bound.
][
아래에서 첫 두 부등식은 부분적분으로 얻는다. 꼬리확률의 비는 $h(x)=phi(x)/Q(x)≥x$를 적분해 구한다.
]
#num(4)[$ phi(x)/(x+1/x) ≤ Q(x) ≤ phi(x)/x, quad (Q(x+t))/(Q(x)) ≤ exp(-x t-t^2/2) quad (x>0,t≥0). $]
#tr[
Factor $Sigma-sigma^2 I$ as a Gram matrix. With independent standard normal $E_i$ independent of a standard Gaussian vector $W$, write
][
$Sigma-sigma^2 I$를 벡터들의 내적 행렬로 나타낸다. $W$는 표준 가우시안 벡터다. $E_i$는 서로 독립이고 $W$와도 독립인 표준정규 변수다. 다음과 같이 쓸 수 있다.
]
$ Z_i=mu_i + b_i^⊤ W+sigma E_i, quad norm(b_i)=r, quad e_i=b_i/r. $
#tr[
Use one signed row per observation for right-sided tests and both signs for two-sided tests. Negate the mean, loading and noise together. Sums over signed rows have $c m$ terms. Write $cal(N)$ for signed true rows. Each has nonpositive signed mean. At a positive score at most one sign per original test can pass.
][
단측 검정에서는 관측값 하나를 한 행으로 쓴다. 양측에서는 평균, 계수 벡터, 잡음의 부호를 모두 뒤집은 행을 하나씩 더한다. 부호를 반영한 행은 $c m$개다. 이 중 참인 귀무가설의 행 집합을 $cal(N)$이라 쓰면 각 행의 평균은 0 이하다. 양의 문턱에서는 한 검정의 두 행이 동시에 문턱을 넘을 수 없다.
]
#sub[Forcing a rank][한 검정의 p값을 0으로 바꾸는 방법]
#tr[
Suppose an event under study implies that, when a given true test is rejected, $X$ is in a set $cal(A)$ of possible rank scores determined by $W$ and the other private noises. With zero for an empty supremum, the test's expected contribution on the event is at most
][
어떤 사건에서 특정한 참 귀무가설을 기각했다면 반드시 $X in cal(A)$라고 하자. $cal(A)$는 $W$와 다른 검정의 잡음만으로 정해지는 순위별 문턱의 집합이다. 빈 집합 위의 상한을 0으로 놓으면 이 검정이 해당 사건에서 거짓 발견률에 더하는 값은 다음 식 이하이다.
]
#num(5)[$ q/(c m) sum_("signs") E sup_(x in cal(A)) L_x (e_i^⊤ W), quad L_x (z)=(Q((x-r z)/sigma))/(Q(x)). $]
#tr[
Condition on $W$ and all other private noises. Replace the test's p-value by zero. If it was rejected, it already counted toward every larger rank, so the new rank is unchanged. That rank is independent of its private noise given the conditioning. At its score $x$ each possible signed rejection has probability at most $Q((x-r e_i^⊤ W)/sigma)$. Dividing by $k(x)$ proves (5). No conditioning on the event itself is needed. At $lambda=1$ one can force the rank directly under independence, obtaining $q/m$ per true test as an upper bound. A single zero-mean test attains $q$.
][
$W$와 다른 검정의 잡음을 고정하고 해당 검정의 $p$값을 0으로 바꾼다. 원래 기각된 검정이라면 더 큰 순위에서도 이미 개수에 들어가므로 순위가 바뀌지 않는다. 이렇게 구한 순위는 해당 검정의 잡음과 조건부로 독립이다. 이 순위의 문턱이 $x$라면 부호별 기각 확률은 $Q((x-r e_i^⊤ W)/sigma)$ 이하다. 이를 $k(x)$로 나누면 식 (5)를 얻는다. 분석할 사건 자체에 조건을 걸 필요는 없다. $lambda=1$일 때는 독립이므로 같은 방법으로 참인 검정 하나당 $q/m$의 상계를 얻는다. 평균이 0인 검정 하나로 $q$에 도달한다.
]
#sub[What remains to be bounded][남은 과제]
#tr[
For $X<T_0$ the contribution from a true p-value $p$ is at most $q ind_(p≤q)/(m max(p,c Q(T_0)))$. The function is decreasing in $p$ and $P(p≤t)≤t$ for $0≤t≤1$. Integrating against the uniform law and summing gives $q(1+log(q/(c Q(T_0))))$. For larger scores we locate $X$ by the first exit of $W$ from a chain of convex sets. The next two lemmas control respectively the cost of all exits and the probability that a crossing barely touches the required level.
][
$X<T_0$일 때 참인 검정의 $p$값 하나가 더하는 비율은 $q ind_(p≤q)/(m max(p,c Q(T_0)))$ 이하다. 이 식은 $p$가 커지면 감소하고 $0≤t≤1$에서 $P(p≤t)≤t$다. 균등분포로 적분해 더하면 $q(1+log(q/(c Q(T_0))))$ 이하가 된다. 더 높은 문턱은 $W$가 중첩된 볼록집합에서 처음 벗어나는 위치로 찾는다. 다음 두 보조정리로 이탈 확률의 합과 기각 조건에 겨우 닿는 사건의 확률을 제어한다.
]


#align(center)[#image("figure.svg",width:91%,alt:"Two translations acting on one exit layer.")]
#text(size: 9pt, fill: subtle)[#tr[
Figure 1. A point exits at layer $B_j=K_(j-1) ∖ K_j$. The two translations use the same layer and the same time. Dashed lines show an example of the common restriction $C_0$.
][
그림 1. $K_(j-1)$에는 속하고 $K_j$에는 속하지 않는 점은 $B_j$에서 처음 벗어난다. 양방향 이동에 같은 집합과 같은 시각을 쓴다. 왼쪽의 두 점선은 공통 제약 $C_0$의 예다.
]]


#pagebreak()
#set text(size: tr(11.55pt,11.2pt))
#set par(leading: tr(.70em,.94em), spacing: tr(1em,1.05em))
#sec(4,[A common bound for exits from convex sets],[중첩된 볼록집합에서 이탈할 확률])

#tr[
Write $gamma$ for standard Gaussian measure in arbitrary finite dimension $d$. We use the Ehrhard inequality in Borell \[4, Theorem 1.1\]. Under Minkowski interpolation of sets, $Phi^(-1) ∘ gamma$ is concave. In particular the Gaussian quantile of a convex set translated along a line is concave. We also need the implication
][
임의의 유한 차원 $d$에서 표준 가우시안 측도를 $gamma$로 쓴다. Borell \[4, 정리 1.1\]의 에르하르트 부등식에 따르면 두 집합을 민코프스키 합으로 보간할 때 $Phi^(-1) ∘ gamma$는 오목하다. 특히 볼록집합을 직선 방향으로 옮길 때 그 집합의 가우시안 확률에 $Phi^(-1)$을 적용한 값은 오목하다. 다음 성질도 사용한다.
]
#num(6)[$ gamma(A)≥1/2 quad ==> quad P(dist(G,A)>t)≤Q(t) quad (t>0, G∼gamma). $]
#tr[
To see this, take a compact subset of the Borel set $A$ with mass approaching $gamma(A)$. Interpolate it with weight $1-epsilon$ and a centered ball of radius $t'/epsilon$ with weight $epsilon$, $0<t'<t$. For small $epsilon$ the interpolated set is within distance $t$ of the compact subset. In fixed dimension the Gaussian quantile of the ball of radius $b$ divided by $b$ tends to one. This follows from a one-coordinate tail lower bound and the finite moment $E exp(a norm(G)^2)$ for each $a<1/2$, using (4). Let $epsilon$ decrease to zero, take the compact approximation limit, then $t' arrow.t t$.
][
보렐집합 $A$ 안에서 확률이 $gamma(A)$에 가까운 콤팩트 집합을 택한다. 이 집합에 가중치 $1-epsilon$을, 원점 중심이고 반지름이 $t'/epsilon$인 공에 가중치 $epsilon$을 준다. $0<t'<t$라 두면 $epsilon$이 작을 때 보간한 집합은 콤팩트 집합에서 거리 $t$ 안에 있다. 차원이 고정돼 있으면 반지름이 $b$인 공의 확률에 $Phi^(-1)$을 적용한 뒤 $b$로 나눈 값은 1로 수렴한다. 한 좌표의 꼬리확률 하한과 $a<1/2$에서 $E exp(a norm(G)^2)$이 유한하다는 사실을 식 (4)와 함께 쓰면 된다. 먼저 $epsilon$을 0으로 보낸 뒤 콤팩트 집합으로 근사한 오차를 없애고 $t' arrow.t t$로 보낸다.
]

#lead[Lemma 2][보조정리 2] #tr[
Let $K_0=Rn^d ⊇ K_1 ⊇ … ⊇ K_J$ be closed convex sets and $B_j=K_(j-1) ∖ K_j$. There is a Borel set $C$ with $gamma(C^c)≤3q$, determined only by the sets and $q$. Take any unit $v$, $0<nu≤1$ and $T_0≤t_1≤…≤t_J<infinity$. Let $G_perp$ be standard normal on the orthogonal complement of $v$ and $Z$ an independent standard normal scalar. For $cal(S)={1}$ or $ {-1,1}$, 
][
$K_0=Rn^d ⊇ K_1 ⊇ … ⊇ K_J$를 중첩된 닫힌 볼록집합이라 하고 $B_j=K_(j-1) ∖ K_j$라 하자. 이 집합들과 $q$만으로 정해지며 $gamma(C^c)≤3q$인 보렐집합 $C$가 존재한다. 임의의 단위벡터 $v$, $0<nu≤1$, $T_0≤t_1≤…≤t_J<infinity$를 택한다. $G_perp$는 $v$에 수직인 부분공간의 표준 가우시안 벡터이고 $Z$는 독립인 표준정규 변수다. $cal(S)={1}$ 또는 $ {-1,1}$이면 다음 부등식이 성립한다.
]
#num(7)[$ sum_(xi in cal(S)) sum_(j=1)^J P(G_perp + (xi t_j + nu Z)v in B_j ∩ C)
 ≤10+(H+w_0)/sqrt(2 pi). $]
#sub[One restriction for all directions][모든 방향에 공통인 제약]
#tr[
Retain indices with $p_j=gamma(K_j) in [q,1-q]$. Define
][
$p_j=gamma(K_j) in [q,1-q]$인 지수를 남긴다. 다음과 같이 정한다.
]
$ I(p)=phi(Phi^(-1) (p)), quad u_j=(integral_(K_j) w dif gamma(w))/(I(p_j)), quad
 C_0={w: abs(u_j^⊤ w)≤H  quad ∀ j, p_j in [q,1-q]}. $
#tr[
If none are retained take $C_0=Rn^d$. A set of mass $a$ has first moment of norm at most $I(a)$ by comparison in its moment direction with an upper halfspace of that mass. Thus $norm(u_j)≤1$. Also $I(p)≥min(p,1-p)/2$ by concavity and $abs(I'(p))=abs(Phi^(-1) (p))≤U_0$ on the retained range. For $0<z≤1/2$, $I(z)≤4 z sqrt(log(e/z))$ by (4) if $Q^(-1) (z)≥1$, and by $z≥Q(1)>0.1$ otherwise.
][
해당 지수가 없으면 $C_0=Rn^d$다. 확률이 $a$인 집합에서 벡터를 적분하면 그 길이는 $I(a)$ 이하다. 적분한 벡터 방향으로 확률이 같은 위쪽 반공간을 택해 비교하면 된다. 따라서 $norm(u_j)≤1$이다. 오목성으로 $I(p)≥min(p,1-p)/2$이고, 남긴 범위에서 $abs(I'(p))=abs(Phi^(-1) (p))≤U_0$이다. $0<z≤1/2$이면 $I(z)≤4 z sqrt(log(e/z))$이다. $Q^(-1) (z)≥1$이면 식 (4)를 쓰고 나머지는 $z≥Q(1)>0.1$을 쓴다.
]

#pagebreak()
#sub[Bounding the probability removed][제외하는 확률의 상계]
#tr[
We show $gamma(C_0^c)≤q/2$. Split the masses at $1/2$. On either side group $a_j=min(p_j,1-p_j)$ in dyadic ranges $[a,2a)$ with $a≥q/2$, assigning endpoints consistently and including $1/2$ once. At level $l≥0$ subdivide each range into $N_l=2^(ceil(6 log_2 D)+2l)$ equal cells. Take one representative per occupied cell. There are at most $10 D^7 4^l$. For two retained indices in the same cell the mass difference is $z≤a/N_l$. By nesting, the difference of the moment vectors before normalization has norm at most $I(z)$. Hence
][
$gamma(C_0^c)≤q/2$임을 보이자. 확률을 $1/2$에서 양쪽으로 나눈다. 각 측에서 $a_j=min(p_j,1-p_j)$를 $a≥q/2$인 이진 구간 $[a,2a)$로 묶는다. 끝점은 한 번만 배정하며 $1/2$도 포함한다. 단계 $l≥0$에서 각 구간을 $N_l=2^(ceil(6 log_2 D)+2l)$등분한다. 값이 있는 칸마다 대표 지수를 하나씩 잡으면 총 $10 D^7 4^l$개 이하다. 같은 칸의 두 지수 사이 확률 차이는 $z≤a/N_l$이다. 집합이 중첩되므로 정규화하기 전 두 적분 벡터의 차이는 길이가 $I(z)$ 이하다. 따라서 다음을 얻는다.
]
$ norm(u_j-u_k)≤2/a (I(z)+U_0 z)
 ≤2/(N_l) (4 sqrt(log((e N_l)/a))+U_0)≤D^(-4) 2^(-l). $
#tr[
Use zero when $z=0$, monotonicity of $z sqrt(log(e/z))$ otherwise, and $log((e N_l)/a)≤2 D+2l$. The initial projections of all representatives are bounded in magnitude by $(1+eta/2)U_0$ except with probability at most $20 D^7 exp(-(1+eta/2)^2 D)$. Compare every representative at level $l≥1$ to its parent. The projection of the difference has magnitude at most $5 D^(-4) 2^(1-l) sqrt(D+l)$ except on a union of probability at most $20 D^7 4^l exp(-25(D+l)/2)$. The total failure probability is below $q/2$, and the extra projection allowances sum to less than $eta U_0/2$. Following each finite list down the refinements proves the claim. Equal masses have equal moment vectors.
][
$z=0$이면 차이가 없다. 그 밖에는 $z sqrt(log(e/z))$가 증가한다는 사실과 $log((e N_l)/a)≤2 D+2l$을 쓴다. 첫 단계에 고른 대표 벡터의 사영이 절댓값으로 $(1+eta/2)U_0$을 넘을 확률은 모두 합쳐 $20 D^7 exp(-(1+eta/2)^2 D)$ 이하다. 단계 $l≥1$에서는 각 대표 벡터와 바로 앞 단계의 대표 벡터를 비교한다. 차이의 사영이 절댓값으로 $5 D^(-4) 2^(1-l) sqrt(D+l)$을 넘을 확률은 모두 합쳐 $20 D^7 4^l exp(-25(D+l)/2)$ 이하다. 실패 확률의 합은 $q/2$보다 작다. 사영에 추가로 허용한 크기의 합은 $eta U_0/2$보다 작다. 각 지수가 속한 칸을 따라가면 된다. 확률이 같으면 적분 벡터도 같다.
]

#tr[
Delete from $C_0$ all layers with $p_j>1-q$ or $p_(j-1)<q$. Their union costs at most $2q$ by nesting. This gives $C$. At most two further layers have an unretained endpoint. Charge one per sign for each. The layers with both endpoints retained form a consecutive interval. If there are none the proof is complete.
][
$p_j>1-q$이거나 $p_(j-1)<q$인 층을 $C_0$에서 뺀다. 중첩 관계에 따라 빠지는 확률은 $2q$ 이하다. 이렇게 얻은 집합이 $C$다. 양 끝 지수 중 하나라도 남지 않은 층은 이제 최대 두 개다. 각 층에서 부호마다 1을 상계로 쓴다. 두 지수가 모두 남은 층은 연속한 구간을 이룬다. 이 구간이 비면 증명이 끝난다.
]
#sub[A slope estimate][이동 방향의 기울기]
#tr[
For a retained set $K_j$ orient $v$ in the direction being tested. Define
][
남은 $K_j$에 대해 살펴볼 부호에 맞춰 $v$의 방향을 정한다.
]
$ f(t)=P(G_perp+(t+nu Z)v in K_j), quad h=Phi^(-1) ∘ f, quad
 m=u_j^⊤ v, quad a=sqrt(1-nu^2). $
#tr[
The function $h$ is concave by Ehrhard applied to translates of the linearly rescaled convex set. It is smooth since the Gaussian covariance is nondegenerate and both the set and its complement have positive measure. For an independent standard normal $Y$, Gaussian convolution and differentiation of a translation give
][
선형변환으로 크기를 조정한 볼록집합의 평행이동에 에르하르트 부등식을 적용하면 $h$는 오목하다. 공분산이 비퇴화이고 집합과 여집합의 확률이 모두 양수라서 매끄럽다. 독립인 표준정규 변수 $Y$를 써서 가우시안 합성곱을 구하고 평행이동에 대해 미분하면 다음을 얻는다.
]
$ E f(a Y)=p_j, quad E f'(a Y)=I(p_j)m. $
#tr[For $t≥T_0$ with $f'(t)>0$, set $beta=h'(t)>0$. We claim][이제 $t≥T_0$, $f'(t)>0$인 곳에서 $beta=h'(t)>0$이라 두면 다음 식이 성립한다.]
#num(8)[$ beta/sqrt(1+a^2 beta^2) ≤ m+(4 phi(t))/(I(p_j)). $]

#pagebreak()
#tr[
If $a=0$ then $beta≤h'(0)=m$. Otherwise take $g(s)=Phi(b+beta s)$ with $b=sqrt(1+a^2 beta^2) Phi^(-1) (p_j)$ so that $E g(a Y)=p_j$. Since $h(s)-beta s-b$ is nondecreasing up to $t$, some $c_* in [-t,t]$ has $(s-c_*)(f(s)-g(s))≥0$ throughout this interval. Use an endpoint if there is no sign change. Outside the interval use the lower bound $-(abs(s)+t)$. For $s=a Y$ the tail cost is at most $4 a phi(t/a)$ by (4). Equal means and Gaussian integration by parts give
][
$a=0$이면 $beta≤h'(0)=m$이다. 아니면 $b=sqrt(1+a^2 beta^2) Phi^(-1) (p_j)$, $g(s)=Phi(b+beta s)$로 두면 $E g(a Y)=p_j$다. $h(s)-beta s-b$는 $t$까지 감소하지 않는다. 따라서 어떤 $c_* in [-t,t]$에 대해 구간 전체에서 $(s-c_*)(f(s)-g(s))≥0$이다. 부호가 바뀌지 않으면 끝점을 택한다. 구간 밖에서는 $-(abs(s)+t)$를 하한으로 쓴다. $s=a Y$를 대입하면 식 (4)에 따라 꼬리에서 생기는 손실은 $4 a phi(t/a)$ 이하다. 두 기댓값이 같다는 점과 가우시안 부분적분을 쓰면 다음 식을 얻는다.
]
$ E(f'(a Y)-g'(a Y))≥- (4 phi(t/a))/a ≥-4 phi(t). $
#tr[The last step uses $t≥1$. Since $E g'(a Y)=I(p_j) beta/sqrt(1+a^2 beta^2)$, this proves (8).][마지막 부등식에는 $t≥1$을 썼다. $E g'(a Y)=I(p_j) beta/sqrt(1+a^2 beta^2)$이므로 식 (8)이 성립한다.]

#sub[Summing the two directions once][두 방향을 한 번에 더하는 방법]
#tr[
Over retained indices put $b_*=max abs(u_j^⊤ v)$, $omega=sqrt(1-a^2 b_*^2)>0$. Up to $t_*=(H+w_0 omega)/b_*$, interpreted as infinity at $b_*=0$, drop the restriction to $C$. For a consecutive range $l≤j≤k$, use
][
남은 지수에서 $b_*=max abs(u_j^⊤ v)$, $omega=sqrt(1-a^2 b_*^2)>0$으로 둔다. $t_*=(H+w_0 omega)/b_*$까지는 $C$에 속한다는 조건을 뺀다. $b_*=0$이면 $t_*=infinity$다. 연속 구간 $l≤j≤k$에서 다음 항등식을 쓴다.
]
#num(9)[$
 sum_(j=l)^k (f_(j-1) (t_j)-f_j (t_j)) =
 f_(l-1) (t_l)-f_k (t_k)+sum_(j=l)^(k-1)(f_j (t_(j+1))-f_j (t_j)).
$]
#tr[
If this range of times is nonempty then $omega≥D^(-2)$, since otherwise $b_*≥sqrt(1-D^(-4))$ and $b_* T_0>H+w_0 omega$. Set $delta(t)=8 exp(D-t^2/2)$. The error in (8) is at most $delta(t)$ with $delta(T_0)≤D^(-100)$. Inverting the left side of (8) shows that a positive derivative of $f_j$ is at most
][
해당 시각이 하나라도 있으면 $omega≥D^(-2)$이다. 그렇지 않으면 $b_*≥sqrt(1-D^(-4))$이므로 $b_* T_0>H+w_0 omega$가 된다. $delta(t)=8 exp(D-t^2/2)$라 두면 식 (8)의 오차는 $delta(t)$ 이하고 $delta(T_0)≤D^(-100)$이다. 식 (8) 왼쪽의 역함수를 취하면 $f_j$의 양의 미분계수는 다음 식 이하다.
]
$ phi(0)(m_+/omega+4D^6 delta(t)), quad m_+=max(m,0). $
#tr[
Indeed the inverse is $y/sqrt(1-a^2 y^2)$. Up to $b_*+delta(T_0)$ on the positive axis the radicand is at least $omega^2/2$ and the derivative at most $4D^6$. The signs change $m$ to $-m$ on the same time intervals. Thus their combined main slope uses $(b_*)/omega$ once. The integral of both errors is less than one since $integral_(T_0)^infinity delta(t) dif t≤delta(T_0)/T_0$. The main term vanishes at $b_*=0$. Otherwise its integral is at most
][
역함수는 $y/sqrt(1-a^2 y^2)$이다. 양의 축에서 $b_*+delta(T_0)$까지 근호 안이 $omega^2/2$ 이상이므로 미분계수는 $4D^6$ 이하다. 같은 시간 구간에서 부호를 바꾸면 $m$이 $-m$이 된다. 따라서 두 방향을 합쳐 주항에 $(b_*)/omega$를 한 번만 쓴다. $integral_(T_0)^infinity delta(t) dif t≤delta(T_0)/T_0$이므로 두 오차의 적분은 합쳐서 1보다 작다. $b_*=0$이면 주항이 사라진다. 나머지 경우 주항의 적분은 다음과 같다.
]
$ phi(0)((H-b_* T_0)/omega+w_0)≤phi(0)(H+w_0). $
#tr[Here $T_0≥H$ and $1-b_*≤omega$. The initial terms in (9) cost at most two.][여기서는 $T_0≥H$와 $1-b_*≤omega$를 썼다. 식 (9)의 처음 항은 두 방향에서 합계 2 이하다.]


#sub[The last times][큰 시각에서의 적분]
#tr[
For $t>t_*$ we have $b_*>0$. Use $K_j ∩ C_0$ and call its translated probability $g_j (t)$. This is log-concave by Ehrhard since $log Phi$ is increasing and concave by (4). Its average at $a Y$ is at least $q/2$. Hence for some $abs(s_j)≤(1+eta/2)U_0$ we have $g_j (s_j)≥q/4$, since the probability outside that interval is less than $q/4$. A constraint attaining $b_*$ has projection variance at most $1-a^2 b_*^2=omega^2$. Thus $g_j (t)≤Q((b_* t-H)/omega)$. For $t≥T_0$ we have $t-s_j≥eta t$. Where $g_j' (t)>0$, concavity of $log g_j$ gives
][
$t>t_*$이면 $b_*>0$이다. $K_j ∩ C_0$를 평행이동한 확률을 $g_j (t)$라 하자. 식 (4)에 따라 $log Phi$는 증가하며 오목하므로 에르하르트 부등식으로 $g_j$는 로그 오목하다. $g_j (a Y)$의 기댓값은 $q/2$ 이상이다. $abs(s_j)≤(1+eta/2)U_0$인 구간 밖의 확률은 $q/4$보다 작으므로 이 구간 안에서 $g_j (s_j)≥q/4$인 점이 있다. $b_*$를 달성하는 제약의 사영 분산은 $1-a^2 b_*^2=omega^2$ 이하다. 따라서 $g_j (t)≤Q((b_* t-H)/omega)$다. $t≥T_0$이면 $t-s_j≥eta t$이다. $g_j' (t)>0$인 곳에서 $log g_j$의 오목성으로 다음을 얻는다.
]
$ g_j' (t) ≤ (D+log 4)/(eta t) Q((b_* t-H)/omega). $
#tr[
Integrate from $max(T_0,t_*)$. With $integral_(w_0)^infinity Q(z) dif z≤phi(w_0)$ the integral is at most $(D+log 4)omega phi(w_0)/(eta H)<1/2$. Apply (9) again. The cost here is at most three with initial terms. With four for boundary layers, two earlier initial terms and one for errors, this gives (7).
][
$max(T_0,t_*)$부터 적분한다. $integral_(w_0)^infinity Q(z) dif z≤phi(w_0)$이므로 적분은 $(D+log 4)omega phi(w_0)/(eta H)<1/2$ 이하다. 식 (9)를 다시 쓰면 처음 항까지 합쳐 3 이하다. 경계층에서 4, 앞 구간의 처음 항에서 2, 오차에서 1을 더하면 식 (7)이 된다.
]

#pagebreak()
#sec(5,[A crossing that barely reaches the threshold],[기각 기준에 겨우 닿는 경우])

#tr[
For a finite list of $N$ vectors $b_i$ with $norm(b_i)=r$ and arbitrary real $a_i$, put
][
길이가 $r$인 벡터 $b_i$를 $N$개 택한다. 실수 $a_i$에는 제한을 두지 않는다. 다음과 같이 정의한다.
]
$ z_i=(y-a_i-b_i^⊤ g)/sigma, quad k(y)=(N Q(y))/q, quad S(y,g)=(sum_i Q(z_i))/(k(y)), quad Delta=D^(-10000). $

#lead[Lemma 3][보조정리 3] #tr[
Let $G$ be a standard Gaussian vector. For $J=[v,v+ell]$, $J^+=[v,v+2ell]⊆[sqrt(D),D^7]$, put
][
$G$를 표준 가우시안 벡터라 하자. $J=[v,v+ell]$, $J^+=[v,v+2ell]⊆[sqrt(D),D^7]$일 때 사건 $cal(E)$를 다음처럼 둔다.
]
#num(10)[$ cal(E) = {max_(x in J) S(x,G)≥1-Delta, quad max_(y in J^+) S(y,G)≤1+2 Delta}. $]
#tr[
Then $P(cal(E))≤D^(-600)$. The bound holds under an arbitrary deterministic shift of $G$, which merely changes the means $a_i$. We use only $ell≥D^(-1)$ here.
][
그러면 $P(cal(E))≤D^(-600)$이다. $G$에 임의의 고정 벡터를 더해도 $a_i$만 달라지므로 같은 상계가 성립한다. 여기서는 $ell≥D^(-1)$만 사용한다.
]
#sub[Rows with small conditional means][평균이 작은 행]
#tr[
Write $theta_y=D/(4y)$. Except on a set of probability at most $e^(-D/2)$, simultaneously for $sqrt(D)≤y≤D^7$,
][
$theta_y=D/(4y)$라 두자. 확률이 $e^(-D/2)$ 이하인 사건을 제외하면 $sqrt(D)≤y≤D^7$인 모든 $y$에서 다음 식이 성립한다.
]
#num(11)[$ sum_i (theta_y - a_i)_+ (phi(z_i))/(sigma k(y)) ≤ 1. $]
#tr[
Cover the range with at most $2 D^32$ cells $[n,n+d]$ starting at $sqrt(D)$ of length $d=D^(-25)$. For $p_i (y)=phi(z_i)/sigma$ we have
][
$sqrt(D)$에서 출발해 길이 $d=D^(-25)$인 구간 $[n,n+d]$를 $2 D^32$개 이하로 잡아 전 범위를 덮는다. $p_i (y)=phi(z_i)/sigma$로 쓰면 다음이 성립한다.
]
$ E p_i (y)=phi(y-a_i), quad E abs(p_i' (y)) ≤phi(y-a_i)(abs(y-a_i)+1/sigma). $
#tr[
For the second bound take $E_i$ independent standard normal conditional on $b_i^⊤ G+sigma E_i=y-a_i$. The conditional mean is $sigma(y-a_i)$ and standard deviation at most one. Use $abs(p_i')=p_i abs(z_i)/sigma$ and the conditional density formula.
][
두 번째 식은 독립인 표준정규 변수 $E_i$에 $b_i^⊤ G+sigma E_i=y-a_i$라는 조건을 걸어 얻는다. 조건부 평균은 $sigma(y-a_i)$이고 표준편차는 1 이하다. $abs(p_i')=p_i abs(z_i)/sigma$와 조건부 밀도 공식을 쓴다.
]

#tr[
Replace $theta_y$ by $theta_n$, the denominator by $k(n+d)$ and $p_i (y)$ by $p_i (n)+integral_n^(n+d) abs(p_i' (v)) dif v$. For $t=theta_n-a_i≥0$, $phi(y-a_i)≤phi(n-theta_n)e^(-t)$ since $n-theta_n≥1$. The expected supremum in a cell is therefore at most
][
$theta_y$를 $theta_n$으로, 분모를 $k(n+d)$로, $p_i (y)$를 $p_i (n)+integral_n^(n+d) abs(p_i' (v)) dif v$로 바꾼다. $t=theta_n-a_i≥0$이면 $n-theta_n≥1$이므로 $phi(y-a_i)≤phi(n-theta_n)e^(-t)$이다. 따라서 한 구간의 상한에 기댓값을 취하면 다음 식 이하다.
]
$ (q phi(n-theta_n))/(Q(n+d)) sup_(t≥0) t e^(-t)(1+d(n+1+t+1/sigma))
 ≤D^10 e^(-3D/4+1). $
#tr[
Use $n theta_n=D/4$, $n d+d^2/2≤1$ and (4). Markov's inequality summed over the cells proves (11).
][
$n theta_n=D/4$, $n d+d^2/2≤1$과 식 (4)를 썼다. 구간별로 마르코프 부등식을 쓰고 합하면 식 (11)을 얻는다.
]

#pagebreak()
#sub[The mean second derivative][회전각에 대한 이계도함수의 기댓값]
#tr[
Use $h(z)=phi(z)/Q(z)$. We have $h(z)≤2+abs(z)$ by monotonicity and (4), and $h(z)(h(z)-z)≤1$ since $1+z h(z)-h(z)^2$ is the variance conditional on exceeding $z$. Let $cal(L)=sum_j partial_(g_j)^2 - g^⊤ nabla_g$. Put $p_i^*=Q(z_i)/k(y)$, $l_i=h(z_i)/sigma$ and $m_*=(sum_i p_i^* l_i)/S$. Direct differentiation gives
][
$h(z)=phi(z)/Q(z)$로 둔다. $h$는 증가하므로 식 (4)에 의해 $h(z)≤2+abs(z)$다. 표준정규 변수가 $z$를 넘는다는 조건에서 분산이 $1+z h(z)-h(z)^2$이므로 $h(z)(h(z)-z)≤1$이다. $cal(L)=sum_j partial_(g_j)^2 - g^⊤ nabla_g$로 두고 $p_i^*=Q(z_i)/k(y)$, $l_i=h(z_i)/sigma$, $m_*=(sum_i p_i^* l_i)/S$로 쓴다. 미분하면 다음과 같다.
]
$ S_y=S(h(y)-m_*), quad cal(L) S=sum_i p_i^* l_i (z_i/sigma + a_i-y). $
#tr[Indeed $r^2 z_i/sigma-b_i^⊤g=z_i/sigma+a_i-y$. On (11), Jensen's inequality and the variance bound give][실제로 $r^2 z_i/sigma-b_i^⊤g=z_i/sigma+a_i-y$다. 식 (11)이 성립할 때 젠센 부등식과 앞의 분산 상계를 쓰면 다음을 얻는다.]
#num(12)[$ cal(L) S≥S(m_*^2 + (theta_y-y)m_*-sigma^(-2))-1. $]
#tr[
On $cal(E)$ take $x$ to be the smallest maximizer on $J$, measurable by continuity and the maxima on closed subintervals. The interval of length $D^(-500)$ to its right lies in $J^+$. There $abs(S_(y y))≤D^151$. To check this, $k(y)/N≥e^(-D^15)$ by (4). For $abs(z_i)≤D^10$ the first two derivatives of $Q(z_i)$ in $y$ are bounded in magnitude by $D^40 Q(z_i)$, using the hazard bound and $1/sigma≤sqrt(D)$. For larger $abs(z_i)$ both derivatives have magnitude at most $e^(-D^20/4)$. The two derivatives of $1/Q(y)$ are at most $D^30/Q(y)$ in magnitude. Use $S≤1+2 Delta$.
][
$cal(E)$에서 $J$ 위의 최댓값을 주는 가장 작은 점을 $x$로 택한다. 연속성과 닫힌 부분구간에서의 최댓값으로 이 선택이 가측임을 알 수 있다. $x$에서 오른쪽으로 길이 $D^(-500)$인 구간은 $J^+$ 안에 있다. 이 구간에서는 $abs(S_(y y))≤D^151$이다. 실제로 식 (4)에 의해 $k(y)/N≥e^(-D^15)$다. $abs(z_i)≤D^10$이면 $h$의 상계와 $1/sigma≤sqrt(D)$를 써서 $Q(z_i)$의 $y$에 대한 1차와 2차 도함수의 절댓값을 $D^40 Q(z_i)$로 제한할 수 있다. $abs(z_i)$가 더 크면 두 도함수의 절댓값은 $e^(-D^20/4)$ 이하다. $1/Q(y)$의 두 도함수는 절댓값이 $D^30/Q(y)$ 이하다. 여기에 $S≤1+2 Delta$를 쓴다.
]
#tr[
By Taylor's inequality $S_y (x,G)≤3Delta D^500+D^151 D^(-500)≤D^(-300)$. Thus $m_*≥x-2D^(-300)$. As $sigma^(-2)≤D/(10^12 log D)^2$, $x theta_x=D/4$ and $S≥1-Delta$, (12) yields
][
테일러 부등식에 따르면 $S_y (x,G)≤3Delta D^500+D^151 D^(-500)≤D^(-300)$이다. 따라서 $m_*≥x-2D^(-300)$이다. $sigma^(-2)≤D/(10^12 log D)^2$, $x theta_x=D/4$, $S≥1-Delta$를 식 (12)에 넣으면 다음을 얻는다.
]
#num(13)[$ cal(L) S(x,G) ≥ D/16. $]
#tr[
Take $H'$ an independent standard Gaussian vector. Keep $x=x(G)$ fixed and put $f(t)=S(x,G cos t+H' sin t)$. Given $G$, $E_(H') f''(0)=cal(L) S(x,G)$ and
][
독립인 표준 가우시안 벡터 $H'$를 택한다. $x=x(G)$는 고정하고 $f(t)=S(x,G cos t+H' sin t)$로 둔다. $G$가 주어지면 $E_(H') f''(0)=cal(L) S(x,G)$이고 다음이 성립한다.
]
$ f''(0)-E_(H') f''(0)=sum_i (z_i phi(z_i))/(sigma^2 k(x)) ((b_i^⊤ H')^2-r^2). $
#tr[
Each centered square has conditional second norm at most two. The same split at $D^10$ gives $sum_i abs(z_i)phi(z_i)/(sigma^2 k(x))≤D^30$. The conditional variance is at most $4D^60$. For $mu=E_(H') f''(0)≥D/16$ and $p=P_(H') (f''(0)≥D/32)$, Cauchy-Schwarz gives $mu-D/32≤sqrt(4D^60+mu^2)sqrt(p)$. Hence $p≥D^(-70)$.
][
기댓값을 뺀 제곱항의 조건부 $L^2$ 노름은 2 이하다. 위와 같이 $D^10$에서 나누면 $sum_i abs(z_i)phi(z_i)/(sigma^2 k(x))≤D^30$이다. 따라서 조건부 분산은 $4D^60$ 이하다. $mu=E_(H') f''(0)≥D/16$, $p=P_(H') (f''(0)≥D/32)$라 두면 코시와 슈바르츠의 부등식으로 $mu-D/32≤sqrt(4D^60+mu^2)sqrt(p)$이다. 따라서 $p≥D^(-70)$이다.
]


#sub[Uniform derivatives along a circle][모든 회전각에 공통인 미분 상계]
#tr[Use centered $G$, absorbing any shift into the $a_i$. Put $P_i=sqrt((b_i^⊤ G)^2+(b_i^⊤ H')^2)$. Impose the rotation-invariant event][이동분은 $a_i$에 넣고 $G$의 평균을 0으로 둔다. $P_i=sqrt((b_i^⊤ G)^2+(b_i^⊤ H')^2)$라 하고 회전해도 바뀌지 않는 다음 조건을 둔다.]
#num(14)[$ 1/N sum_i (1+P_i)^6 ind_(P_i>D^10)≤e^(-D^19). $]
#tr[
Failure has probability at most $e^(-D^2)$. The expected left side is at most $e^(-D^20/4)$ by the radial density $s e^(-s^2/2)$ in two dimensions and $r≤1$. On (14), $abs(f^((j))(t))≤D^150(1+f(t))$ for $j=1,2,3$, simultaneously in $t$. In fact derivatives of $z_i (t)$ through order three have magnitude at most $P_i/sigma$. For $P_i,abs(z_i (t))≤D^10$, the first three derivatives of $Q(z_i (t))$ are bounded by $D^90 Q(z_i (t))$ by the chain rule, the hazard bound and $Q'''(z)=(1-z^2)phi(z)$. For $P_i≤D^10$ and larger $abs(z_i (t))$, the absolute derivatives are at most $e^(-D^20/4)$. For larger $P_i$ they are at most $D^5(1+P_i)^3$ since the first three derivatives of $Q$ have magnitude at most two. Divide by $k(x)$ and use (14).
][
이 조건이 깨질 확률은 $e^(-D^2)$ 이하다. 실제로 2차원 반지름의 밀도 $s e^(-s^2/2)$와 $r≤1$을 쓰면 왼쪽의 기댓값은 $e^(-D^20/4)$ 이하다. 식 (14) 아래에서 모든 $t$와 $j=1,2,3$에 대해 $abs(f^((j))(t))≤D^150(1+f(t))$다. $z_i (t)$의 3차까지 도함수는 절댓값이 $P_i/sigma$ 이하다. $P_i,abs(z_i (t))≤D^10$이면 연쇄법칙과 $h$의 상계, $Q'''(z)=(1-z^2)phi(z)$로 $Q(z_i (t))$의 1차부터 3차까지 도함수의 절댓값을 $D^90 Q(z_i (t))$로 제한할 수 있다. $P_i≤D^10$이고 $abs(z_i (t))$가 더 크면 각 도함수의 절댓값은 $e^(-D^20/4)$ 이하다. $P_i$가 더 크면 $Q$의 3차까지 도함수의 절댓값이 2 이하이므로 $D^5(1+P_i)^3$을 상계로 쓴다. 이제 $k(x)$로 나누고 식 (14)를 쓴다.
]

#pagebreak()
#sub[How many angles can give a near contact?][기각 기준에 닿을 수 있는 각도]
#tr[
For $abs(t)≤D^(-300)$, integration of $abs((log(1+f))')≤D^150$ gives $f(t)≤3$ and so $abs(f'''(t))≤D^151$. Under (14), when $G in cal(E)$ and $f''(0)≥D/32$, choose the sign $xi$ with $xi f'(0)≥0$, choosing positive at equality. Taylor's inequality gives
][
$abs(t)≤D^(-300)$이면 $abs((log(1+f))')≤D^150$을 적분해 $f(t)≤3$과 $abs(f'''(t))≤D^151$을 얻는다. 식 (14)가 성립하고 $G in cal(E)$, $f''(0)≥D/32$일 때 $xi f'(0)≥0$인 부호 $xi$를 고른다. 같으면 양의 부호를 쓴다. 테일러 부등식에 의해 다음이 성립한다.
]
$ f(xi t) ≥1-Delta+D t^2/100 > 1+2 Delta quad (D^(-1000)≤t≤D^(-300)). $
#tr[
Thus the rotated first vector is outside $cal(E)$ throughout this interval, witnessed by the same $x in J⊆J^+$. The law of the pair $(G,H')$ is invariant under
][
따라서 이 구간 내내 회전한 첫 번째 벡터는 $cal(E)$ 밖에 있다. 처음 택한 $x in J⊆J^+$에서 이미 조건을 어기기 때문이다. $(G,H')$의 분포는 다음 회전에서 변하지 않는다.
]
$ (G,H') ↦ (G cos s+H' sin s,-G sin s+H' cos s). $
#tr[
Fix a pair satisfying (14) and partition the circle into at most $1+2 pi D^300$ arcs of length at most $D^(-300)$. In each arc the set of starting angles satisfying the event and the second derivative condition with a given sign has diameter at most $D^(-1000)$. Otherwise the smaller angle for a positive sign or the larger angle for a negative sign rules out the other. Each angle is allowed its own maximizing $x$. Summing lengths for both signs gives normalized measure at most $4D^(-700)$. By rotation invariance and the conditional probability lower bound,
][
식 (14)를 만족하는 벡터 쌍을 고정하고 원을 길이 $D^(-300)$ 이하인 호로 나눈다. 호는 $1+2 pi D^300$개 이하다. 한 호에서 같은 부호로 사건 $cal(E)$와 이계도함수 조건을 만족하는 시작 각도 사이의 거리는 $D^(-1000)$ 이하다. 이보다 멀면 양의 방향에서는 작은 각이, 음의 방향에서는 큰 각이 상대를 배제한다. 최댓값을 주는 $x$가 각도마다 달라도 된다. 두 부호에서 길이를 합쳐 원주로 나누면 $4D^(-700)$ 이하다. 회전 불변성과 앞서 구한 조건부 확률의 하한을 적용한다.
]
$ D^(-70)(P(cal(E))-e^(-D/2))≤4 D^(-700)+e^(-D^2). $
#tr[This proves Lemma 3.][이로써 보조정리 3을 증명했다.]

#sec(6,[Uniform bounds for the counts],[모든 문턱에서의 개수 추정])
#tr[
Return to the signed rows of Section 3 with $N=c m$, $g=W$, $a_i=mu_i$. Write $z_i=(x-mu_i-b_i^⊤ W)/sigma$. In addition to $S$, define
][
3절에서 부호를 반영한 행으로 돌아와 $N=c m$, $g=W$, $a_i=mu_i$로 놓는다. $z_i=(x-mu_i-b_i^⊤ W)/sigma$로 쓴다. $S$와 함께 다음 기호를 쓴다.
]
$ omega_i=(Q(z_i))/(c m Q(x)), quad T(x,W)=sum_(i in cal(N)) omega_i. $
#tr[
The conditional means of the total and true counts at $x$ are $k(x) S(x,W)$ and $q k(x) T(x,W)$. We distinguish two score ranges so that the rotation estimate only has to work over polynomially many intervals. Set
][
$x$에서 전체 개수의 조건부 기댓값은 $k(x) S(x,W)$, 참인 검정 수의 조건부 기댓값은 $q k(x) T(x,W)$다. 회전 추정이 필요한 구간 수가 $D$의 다항식 이내가 되도록 문턱의 범위를 둘로 나눈다. 기호를 다음과 같이 둔다.
]
#num(15)[$
 B=10^12 sigma^(-4) D^3≤D^6, quad s(x)=D+log x, quad epsilon(x)=e^(-64s(x)),\
 K=D^100000, quad nu_0=D^(-12000), quad Delta=D^(-10000).
$]

#pagebreak()
#sub[The interval used for counting][개수를 추정할 문턱 구간]
#tr[
Call $x in [T_0,x_m]$ usable if $k(x)≥K$ at $x≤B$, and $k(x)≥K e^(1024 s(x))$ at $x>B$. This set is empty or a closed interval $[T_0,b]$. If $x_m<T_0$ we are done. Otherwise, in the empty case put $b=T_0$ for this estimate. Then $x_m-b≤ell$. Indeed if $b<x_m$, using the limit from the right even at $B$,
][
$x in [T_0,x_m]$ 중 $x≤B$에서는 $k(x)≥K$, $x>B$에서는 $k(x)≥K e^(1024 s(x))$인 점을 사용한다. 이 집합은 비어 있거나 닫힌 구간 $[T_0,b]$다. $x_m<T_0$이면 이미 상계를 얻었다. 나머지 중 공집합이면 이번 추정에서 $b=T_0$로 둔다. 그러면 $x_m-b≤ell$이다. 실제로 $b<x_m$일 때 $B$에서도 오른쪽 극한을 사용하면 다음과 같다.
]
$ b(x_m-b)≤log k(b)≤cases(
  100000 log D & b<B,
  100000 log D+1024 s(b) & b≥B).
$
#tr[
Use $b≥sqrt(D)$ and, in the second case, $B≥D^3$ and the decrease of $s(x)/x$. We will charge the last interval of length at most $3ell$ separately.
][
$b≥sqrt(D)$를 쓴다. 두 번째 경우에는 $B≥D^3$이고 $s(x)/x$가 감소한다는 점도 쓴다. 길이가 $3ell$ 이하인 마지막 구간의 기여는 따로 계산한다.
]
#sub[Uniform concentration][조건부 기댓값에서 벗어나는 정도]
#tr[
At usable scores set $e(x)=nu_0$ for $x≤B$ and $e(x)=epsilon(x)$ otherwise. Outside an event of probability at most $2q$, for every usable score on $R>0$ we have
][
사용하는 구간에서 $x≤B$이면 $e(x)=nu_0$, 아니면 $e(x)=epsilon(x)$로 둔다. 확률이 $2q$ 이하인 사건을 제외하면 $R>0$일 때 이 구간 전체에서 다음이 성립한다.
]
#num(16)[$
 x<X &==> S(x,W) ≤ 1+e(x),\
 x=X &==> abs(S(x,W)-1)≤e(x),\
 x=X>B &==> FDP≤q T(x,W)+epsilon(x).
$]
#tr[
Condition on $W$. At a fixed score either count $N'$ is a sum of independent Bernoulli variables, one per original test in the relevant set, since two signs cannot both pass. Write $M$ for its conditional mean. An identically zero count needs no estimate. Otherwise impose the next bounds at every integer mean level attained, also at score zero and at infinity, where the count vanishes. The mean is continuous and monotone. Between consecutive levels the means differ by at most one and the observed counts lie between their endpoint values.
][
$W$를 고정한다. 한 검정의 두 부호는 동시에 문턱을 넘지 못하므로 고정된 문턱에서 전체 개수와 참인 검정 수는 각각 독립인 베르누이 변수의 합이다. 이 합을 $N'$, 조건부 기댓값을 $M$이라 쓰자. 항상 0인 합은 따로 볼 필요가 없다. 그 외에는 기댓값이 정수가 되는 모든 점, 문턱이 0인 점과 개수가 0으로 가는 무한대에서 아래 부등식을 요구한다. 기댓값은 연속이고 단조롭다. 이웃한 두 점에서 기댓값 차이는 1 이하고, 사이의 관측 개수도 양 끝의 값 사이에 있다.
]

#tr[
For the total count take $a=D^(-13000)$. The probability of $abs(N'-M)>a max(M,K)$ is at most $2 exp(-a^2 max(M,K)/4)$. The centered log moment generating function at $±t$, $0≤t≤1$, is at most $M t^2$ by $log(1+s)≤s$ and $e^(±t)-1∓t≤t^2$. Use $t=a/2$. The union bound is
][
전체 개수에는 $a=D^(-13000)$을 쓴다. $abs(N'-M)>a max(M,K)$일 확률은 $2 exp(-a^2 max(M,K)/4)$ 이하다. $log(1+s)≤s$와 $e^(±t)-1∓t≤t^2$에 따라 $0≤t≤1$에서 $log E exp(±t(N'-M))≤M t^2$이다. $t=a/2$를 넣고 확률을 합하면 다음 식 이하다.
]
$ 2(K+2+1/(1-e^(-a^2/4)))e^(-a^2 K/4)<q. $
#tr[
Each integer mean level from $K$ onward increases the exponent in absolute value by $a^2/4$. Thus $1/(1-e^(-a^2/4))≤8 D^26000$, while $a^2 K/4=D^74000/4$. Interpolation gives $abs(N'-M)≤3a max(M,K)$ everywhere. At $x≤X$ with $k(x)≥K$, $N'≤k(x)$ forces $M≤2k(x)$, then $abs(N'-M)≤6a k(x)$. This proves the first two lines of (16) below and at $B$.
][
$K$부터 기댓값이 정수 한 칸씩 늘 때 지수의 절댓값은 $a^2/4$씩 늘어난다. 따라서 $1/(1-e^(-a^2/4))≤8 D^26000$이고 $a^2 K/4=D^74000/4$이다. 사잇값까지 고려하면 항상 $abs(N'-M)≤3a max(M,K)$이다. $x≤X$, $k(x)≥K$일 때 $N'≤k(x)$이므로 $M≤2k(x)$이고 $abs(N'-M)≤6a k(x)$이다. 이로써 $x≤B$인 경우 식 (16)의 첫 두 줄을 얻는다.
]


#pagebreak()
#sub[Both counts above the cutoff][경계보다 높은 문턱에서의 두 개수]
#tr[
Above $B$ use both counts. Expanding the fourth centered moment gives at most $M+3M^2$. Impose error at most $q^(-1)(1∨M)^(7/8)$ at the same mean levels. The union bound for the two counts is
][
$B$ 위에서는 두 개수를 모두 쓴다. 평균을 뺀 합의 4차 모멘트를 전개하면 $M+3M^2$ 이하다. 앞에서 쓴 기댓값별 지점에서 오차가 $q^(-1)(1∨M)^(7/8)$ 이하라고 요구한다. 두 개수에 대해 실패 확률을 합하면 다음 식 이하다.
]
$ 2 q^4(4+4 sum_(j≥1) j^(-3/2))≤q. $
#tr[
Everywhere the error is at most $4q^(-1)(1+M^(7/8))$ by interpolation. If $N'≤k(x)$ and $k(x)≥e^(1024 s(x))$, this forces $M≤2k(x)$ since otherwise the error is less than $M/2$. The error divided by $k(x)$ is then at most $12 q^(-1) k(x)^(-1/8)≤epsilon(x)$. At the selected score both counts are at most $k(x)$. This proves (16).
][
사잇값을 포함해 오차는 $4q^(-1)(1+M^(7/8))$ 이하다. $N'≤k(x)$이고 $k(x)≥e^(1024 s(x))$이면 $M≤2k(x)$이다. 그렇지 않으면 오차가 $M/2$보다 작아 모순이다. 따라서 오차를 $k(x)$로 나눈 값은 $12 q^(-1) k(x)^(-1/8)≤epsilon(x)$이다. 선택된 문턱에서 두 개수는 모두 $k(x)$ 이하다. 이로써 식 (16)을 얻는다.
]

#sub[Convex approximation of the total count][전체 개수를 볼록함수로 근사하는 방법]
#tr[
Extend $Q$ from the positive axis by its tangent at zero. The result $f$ is convex since its derivative is nondecreasing. Define
][
양의 축에서 정의한 $Q$를 0에서의 접선으로 연장해 $f$를 만든다. 도함수가 감소하지 않으므로 $f$는 볼록하다.
]
#num(17)[$
 f(t)=cases(Q(t) quad & t≥0, 1/2-phi(0)t quad & t<0), quad
 U(x,w)=1/(k(x)) sum_i f((x-min(mu_i,10x)-b_i^⊤ w)/sigma).
$]
#tr[
The function $U$ is continuous and convex in $w$. Capping large means prevents unbounded contributions from a few near-certain rejections. Call a signed row saturated if $mu_i+b_i^⊤ W≥x$ and write $A_x$ for their number. For all $x≥T_0$, outside an event of probability at most $2q$,
][
$U$는 $w$에 대해 연속이고 볼록하다. 평균에 상한을 두면 거의 확실히 기각되는 소수의 행이 지나치게 큰 값을 더하는 일을 막을 수 있다. $mu_i+b_i^⊤ W≥x$인 행을 포화된 행이라 하고 그 개수를 $A_x$로 쓴다. 확률이 $2q$ 이하인 사건을 제외하면 모든 $x≥T_0$에서 다음이 성립한다.
]
#num(18)[$ S(x,W)-e(x) ≤ U(x,W) ≤ S(x,W)+e(x)+(20x)/(sigma k(x)) A_x. $]
#tr[
Extend $e(x)$ to all these scores by the same two cases. At $x>B$ also set $J(x)= {i in cal(N):1≤z_i≤4x/sigma}$. On the same event,
][
$e(x)$는 앞서 나눈 두 범위에 따라 모든 문턱에 정의한다. $x>B$이면 $J(x)= {i in cal(N):1≤z_i≤4x/sigma}$로 둔다. 같은 사건에서 다음 부등식도 성립한다.
]
#num(19)[$ sum_(i in cal(N) ∖ J(x)) omega_i ≤ epsilon(x). $]
#tr[
For each integer $n≥floor(T_0)$ put $u_i=b_i^⊤ W$ and
][
정수 $n≥floor(T_0)$마다 $u_i=b_i^⊤ W$로 두고 다음 두 양을 쓴다.
]
$ A_n'= (sum_i (1+abs(u_i)) ind_(abs(u_i)>6n))/(c m Q(n+1)), quad
 B_n'= (sum_i ind_(u_i≥n-sigma))/(c m Q(n+1)). $
#tr[
We have $E A_n'≤5 e^(-18n^2)/Q(n+1)≤e^(-15n^2)$. Requiring $A_n'≤e^(-2n^2)$ for all $n$ costs less than $q$ by Markov's inequality. For $n≥floor(B)$ the stronger requirement $A_n'+B_n'≤e^(-100s(n+1))$ costs at most another $q$. Indeed (4) gives
][
$E A_n'≤5 e^(-18n^2)/Q(n+1)≤e^(-15n^2)$이다. 마르코프 부등식으로 모든 $n$에서 $A_n'≤e^(-2n^2)$라는 조건이 깨질 확률은 $q$보다 작다. $n≥floor(B)$에서 더 강한 조건 $A_n'+B_n'≤e^(-100s(n+1))$을 요구해도 추가로 제외하는 확률은 $q$ 이하다. 실제로 식 (4)에 의해 다음이 성립한다.
]
$ E(A_n'+B_n')≤ 10(n+2) e^((n+1)^2/2) (5 e^(-18 n^2)+e^(-(n-sigma)^2/(2 r^2)))≤e^(-sigma^2 n^2/4). $
#tr[
Use $1+sigma^2≤1/r^2≤4/3$ and $n≥B/2$. Also $100s(n+1)≤sigma^2 n^2/8$, and $sum_(n≥floor(B)) exp(-sigma^2 n^2/8)≤2exp(-sigma^2 B^2/32)<q$. These last estimates only need $B=10^12 sigma^(-4) D^3$ and $0<sigma≤1/2$.
][
$1+sigma^2≤1/r^2≤4/3$과 $n≥B/2$를 썼다. 또 $100s(n+1)≤sigma^2 n^2/8$이고 $sum_(n≥floor(B)) exp(-sigma^2 n^2/8)≤2exp(-sigma^2 B^2/32)<q$이다. 여기에는 $B=10^12 sigma^(-4) D^3$과 $0<sigma≤1/2$만 필요하다.
]
#tr[
For $n≤x<n+1$, when $abs(u_i)≤6x$ the cap costs at most $Q(3x/sigma)$ on that row. Linear extension can add at most $20x/sigma$ and only on saturated rows. Otherwise the absolute change is at most $20x(1+abs(u_i))/sigma$. Hence the remaining error in (18) is at most $Q(3x/sigma)/Q(x)+(20x/sigma) A_n'≤e(x)$. For a true row, $z_i<1$ implies $u_i≥n-sigma$. Those with $z_i>4x/sigma$ have total weight at most $Q(4x/sigma)/Q(x)$. Adding $B_n'$ proves (19).
][
$n≤x<n+1$에서 $abs(u_i)≤6x$이면 평균을 잘라 생긴 손실은 행마다 $Q(3x/sigma)$ 이하다. 접선으로 연장해 늘어나는 값은 포화된 행에서만 나타나며 $20x/sigma$ 이하다. 나머지 행의 절대 변화량은 $20x(1+abs(u_i))/sigma$ 이하다. 따라서 식 (18)에 남은 오차는 $Q(3x/sigma)/Q(x)+(20x/sigma) A_n'≤e(x)$이다. 참인 행에서 $z_i<1$이면 $u_i≥n-sigma$다. $z_i>4x/sigma$인 행들의 가중치 합은 $Q(4x/sigma)/Q(x)$ 이하다. 여기에 $B_n'$을 더하면 식 (19)를 얻는다.
]

#pagebreak()
#sec(7,[Curvature at the highest scores],[매우 높은 문턱에서의 곡률])
#tr[
For $x>B$ and $i in J=J(x)$ put $B_i=sum_(j in J) omega_j (e_i^⊤ e_j)^2$. Call a row weak at $x$ if $B_i<e^(-8s(x))$, and strong otherwise. We claim that with failure probability at most $q$, for all $x>B$,
][
$x>B$이고 $i in J=J(x)$일 때 $B_i=sum_(j in J) omega_j (e_i^⊤ e_j)^2$로 둔다. $B_i<e^(-8s(x))$인 행은 다른 행과 약하게 연결된 행, 나머지는 강하게 연결된 행이라 하자. 확률이 $q$ 이하인 사건을 제외하면 모든 $x>B$에서 다음이 성립한다.
]
#num(20)[$ sum_(i in J, B_i < e^(-8s(x))) omega_i ≤10. $]
#tr[
For every $y=sqrt(k)$, integer $k≥1$, $E T(y,W)≤1$ by the true marginal tails. Thus the closed set where $T(y,w')≤2$ has probability at least $1/2$. By (6), for all these $y$ there is such a $w'$ within $10sqrt(s(y))$ of $W$ except with probability at most $sum_(k≥1) e^(-50 s(sqrt(k)))≤q$. Use $k=floor(x^2)$. Monotonicity of the numerator and $Q(y)/Q(x)≤e$ by the first pair of bounds in (4) give $T(x,w')≤2e$.
][
정수 $k≥1$과 $y=sqrt(k)$에 대해 참인 검정의 주변 꼬리확률을 쓰면 $E T(y,W)≤1$이다. 따라서 $T(y,w')≤2$인 닫힌 집합의 확률은 $1/2$ 이상이다. 식 (6)에 따라 모든 $y$에서 $W$로부터 거리 $10sqrt(s(y))$ 이내에 이런 $w'$가 있다. 예외 확률의 합은 $sum_(k≥1) e^(-50 s(sqrt(k)))≤q$이다. $k=floor(x^2)$을 쓴다. 분자의 단조성과 식 (4)의 첫 두 부등식으로 얻는 $Q(y)/Q(x)≤e$에 의해 $T(x,w')≤2e$다.
]
#tr[
Suppose the weak rows in $J$ have mass $M>10$ in (20). Each $B_i$ still sums over all of $J$. Normalize the weak weights to a probability $nu$. The matrix $A=sum_i nu_i e_i e_i^⊤$ has squared Frobenius norm $trm(A^2)≤e^(-8s(x))/M$, by summing the defining inequalities. Its operator norm is at most the Frobenius norm. With $delta_i=-b_i^⊤ (w'-W)/sigma$, this gives
][
식 (20)에서 $J$ 안의 약한 행들의 가중치 합이 $M>10$이라고 하자. 각 $B_i$의 합은 여전히 $J$ 전체에 걸친다. 약한 행의 가중치를 합이 1인 확률 $nu$로 정규화한다. 행렬 $A=sum_i nu_i e_i e_i^⊤$의 프로베니우스 노름 제곱은 정의에 쓴 부등식을 합쳐 $trm(A^2)≤e^(-8s(x))/M$이다. 작용소 노름은 프로베니우스 노름 이하다. $delta_i=-b_i^⊤ (w'-W)/sigma$라 두면 다음을 얻는다.
]
$ E_nu abs(delta_i)^2 ≤(100 s(x)e^(-4s(x)))/sigma^2, quad
 log((Q(z_i+delta_i))/(Q(z_i))) ≥-(z_i+1)abs(delta_i)-delta_i^2/2. $
#tr[
The second inequality follows by (4) and $z_i≥1$, and is immediate for negative shifts. Its $nu$-average is at least $-1/4$ because
][
두 번째 부등식은 $z_i≥1$과 식 (4)에서 나온다. 이동량이 음수이면 왼쪽이 음이 아니어서 바로 성립한다. 다음 부등식에 따라 $nu$로 평균한 값은 $-1/4$ 이상이다.
]
$ (4x/sigma+1)(10 sqrt(s(x)) e^(-2s(x)))/sigma
      +(50 s(x)e^(-4s(x)))/sigma^2<1/4. $
#tr[
Use $e^(-s(x))=q/x$, $s(x)≤x$ at $x>B$ and the definition of $B$. Jensen's inequality would give $T(x,w')≥M e^(-1/4)>2e$, a contradiction.
][
$x>B$에서 $e^(-s(x))=q/x$, $s(x)≤x$와 $B$의 정의를 썼다. 젠센 부등식을 적용하면 $T(x,w')≥M e^(-1/4)>2e$가 되어 모순이다.
]
#sub[Displacement in a strong direction][강하게 연결된 행 방향으로 이동]
#tr[
On the good events, for a usable $x=X>B$, a strong row $i$ and $h=sigma e^(-4s(x))$ we have
][
지금까지의 조건이 성립하고 사용 구간에서 $x=X>B$라고 하자. 강하게 연결된 행 $i$와 $h=sigma e^(-4s(x))$에 대해 다음 부등식이 성립한다.
]
#num(21)[$ max_(±) U(x,W±h e_i)>1+3 epsilon(x). $]
#tr[
Indeed $U(x,W)≥1-2epsilon(x)$. For $j in J$ and $abs(t-z_j)≤e^(-4s(x))$, $t≥1/2$ and $phi(t)≥phi(z_j)/2$ since $z_j≤4x/sigma$. Thus $f''(t)=t phi(t)≥Q(z_j)/4$. Integrating twice and using convexity on all other rows, the sum of the two shifted values minus twice the center is at least $q r^2 e^(-8s(x)) B_i/4≥3 q e^(-16s(x))/16>10epsilon(x)$, proving (21).
][
$U(x,W)≥1-2epsilon(x)$이다. $j in J$, $abs(t-z_j)≤e^(-4s(x))$이면 $z_j≤4x/sigma$이므로 $t≥1/2$이고 $phi(t)≥phi(z_j)/2$다. 따라서 $f''(t)=t phi(t)≥Q(z_j)/4$이다. 두 번 적분하고 다른 행에는 볼록성을 쓰면, 양쪽으로 옮긴 두 값의 합에서 중앙값의 두 배를 뺀 차이가 $q r^2 e^(-8s(x)) B_i/4≥3 q e^(-16s(x))/16>10epsilon(x)$ 이상이다. 식 (21)이 성립한다.
]


#pagebreak()
#sec(8,[One chain for the two ranges],[두 범위에 쓰는 하나의 볼록집합 열])
#sub[The density for a true row][참인 행의 조건부 밀도]
#tr[
Write $phi_s (v)=phi(v/s)/s$. For $z=e_i^⊤ W$ and $d=abs(z-r x)$, conditioning a bivariate standard normal pair with correlation $r$ gives
][
$phi_s (v)=phi(v/s)/s$로 쓰고 $z=e_i^⊤ W$, $d=abs(z-r x)$로 둔다. 상관이 $r$인 표준정규 변수 쌍의 조건부 분포로 다음을 얻는다.
]
#num(22)[$
 phi(z)L_x (z) &=integral_0^infinity (phi(x+h))/(Q(x)) phi_sigma (z-r x-r h) dif h\
 &≤1/sigma (e^(-d^2/(8sigma^2))+e^(-x d/2-d^2/8)).
$]
#tr[
Split at $h=d/2$ and use (4) on the second part. For $x≥T_0$ discard $d>100sigma sqrt(log x)$ in this estimate. The integral in $z$ of the supremum of the discarded densities over all $x≥T_0$ is at most one. In fact the right side there is at most $2x^(-200) e^(-d^2/16)/sigma$ since $sigma x≥1000sqrt(log x)$. On $[n,n+1]$ replace $d$ in the exponential by distance to $r[n,n+1]$, integrate and sum $20 n^(-200)/sigma$ from $n=floor(T_0)$.
][
$h=d/2$에서 적분을 나눠 뒷부분에 식 (4)를 쓴다. $x≥T_0$에서 $d>100sigma sqrt(log x)$인 꼬리를 따로 뺀다. 이 꼬리에서 모든 $x≥T_0$에 대한 밀도의 상한을 $z$로 적분하면 1 이하다. 실제로 $sigma x≥1000sqrt(log x)$이므로 오른쪽은 $2x^(-200) e^(-d^2/16)/sigma$ 이하다. $[n,n+1]$마다 지수 안의 $d$를 $r[n,n+1]$까지의 거리로 바꿔 적분한 뒤 $n=floor(T_0)$부터 $20 n^(-200)/sigma$를 합하면 된다.
]
#tr[
Elsewhere $r d/(sigma^2 x)≤100sqrt(log x)/(sigma x)≤rho/20$ by monotonicity. For every $abs(y-x)≤2ell$, (4) and completion of the square show
][
그 밖에서는 단조성으로 $r d/(sigma^2 x)≤100sqrt(log x)/(sigma x)≤rho/20$이다. $abs(y-x)≤2ell$이면 식 (4)를 적용하고 제곱을 완성해 다음을 얻는다.
]
#num(23)[$
 phi(z)L_x (z)&≤(sigma^2 (x+1/x))/(x-r z) phi_sigma (z-r x)≤(1+rho)phi_sigma (z-r x)\
 &≤(1+10rho)phi_tau (z-r y).
$]
#tr[
The last density ratio is at most $(1+rho)exp((2ell^2)/(tau^2-sigma^2))≤(1+rho)e^rho$. Use (5), (22) and (23) at the midpoint of $[max(T_0,b-2ell),x_m]$. Its length is at most $3ell$, so its cost is at most $4q$ including the tail. This also handles the empty usable interval. Assume below that $T_0≤x=X<b-2ell$.
][
마지막 밀도의 비는 $(1+rho)exp((2ell^2)/(tau^2-sigma^2))≤(1+rho)e^rho$ 이하다. $[max(T_0,b-2ell),x_m]$의 중점에서 식 (5), (22), (23)을 쓴다. 길이가 $3ell$ 이하여서 꼬리를 포함한 기여는 $4q$ 이하다. 사용 구간이 빈 경우도 이로써 끝난다. 이제 $T_0≤x=X<b-2ell$로 가정한다.
]
#sub[Earlier scores][먼저 살피는 문턱]
#tr[
Work on the good events of (16), (18), (19) and (20), at total cost at most $5q$. Define $F(y)=1+Delta$ at $y≤B$ and $1+3epsilon(y)$ above $B$. Then
][
식 (16), (18), (19), (20)이 성립하는 사건을 쓴다. 제외한 사건의 기여는 모두 합쳐 $5q$ 이하다. $y≤B$에서 $F(y)=1+Delta$, $y>B$에서 $F(y)=1+3epsilon(y)$로 두면 다음이 성립한다.
]
#num(24)[$ U(y,W)≤F(y) quad (T_0≤y≤x-ell/4). $]
#tr[
A violation forces at least $D^(-10020)k(y)$ saturated rows if $y≤B$, by (16),(18) and $20y/sigma≤D^8$. For $y>B$ it forces at least $e^(-70s(y))k(y)$ by the same estimates and $20y/sigma≤e^(6s(y))$.
][
$y≤B$에서 위 식이 깨지면 식 (16), (18)과 $20y/sigma≤D^8$에 따라 포화된 행이 $D^(-10020)k(y)$개 이상이다. $y>B$에서는 같은 식들과 $20y/sigma≤e^(6s(y))$에 따라 적어도 $e^(-70s(y))k(y)$개다.
]

#pagebreak()
#tr[
At $y'=y+ell/8<x$ every such row has conditional probability at least $Q(ell/(8sigma))>0.1$, and $k(y)/k(y')≥e^(y ell/8)$. In the first case $y ell/8≥125000 log D$ and in the second $y ell/8>100 s(y)$. Hence $S(y',W)>2$, contradicting (16) at the usable score $y'$. This proves (24).
][
$y'=y+ell/8<x$일 때 이 행들은 각각 조건부로 적어도 $Q(ell/(8sigma))>0.1$의 확률로 문턱을 넘는다. 또 $k(y)/k(y')≥e^(y ell/8)$이다. 앞의 경우 $y ell/8≥125000 log D$이고 뒤의 경우 $y ell/8>100 s(y)$이다. 따라서 $S(y',W)>2$가 되어 사용 구간의 점 $y'$에서 식 (16)과 모순된다. 식 (24)를 증명했다.
]
#sub[The first exit][처음 벗어나는 위치]
#tr[
Set $v_j=T_0+(j-1)ell$ and $n=1+floor((b-T_0)/ell)$. Use bins $[v_j,v_(j+1))∩[T_0,b]$ for $1≤j≤n$, including a final singleton if necessary. Define the nested closed convex sets, with $K_0$ the full space,
][
$v_j=T_0+(j-1)ell$, $n=1+floor((b-T_0)/ell)$로 둔다. $1≤j≤n$에서 구간 $[v_j,v_(j+1))∩[T_0,b]$를 쓴다. 필요하면 끝점 하나만 든 구간도 포함한다. $K_0$를 전체 공간이라 하고 다음과 같이 중첩된 닫힌 볼록집합을 정한다.
]
#num(25)[$ K_j=⋂_(T_0≤y≤min(b,v_(j+1))) {w:U(y,w)≤F(y)}. $]
#tr[
If $x$ belongs to bin $j$, $v_(j+2)<b$ and (24) implies $W in K_(max(0,j-2))$. We first bound the cases where the point is still inside one or two steps later.
][
$x$가 $j$번째 구간에 있으면 $v_(j+2)<b$이고 식 (24)에 따라 $W in K_(max(0,j-2))$이다. 한두 단계 뒤에도 점이 안에 남아 있는 경우부터 계산한다.
]
#sub[Scores up to the transition][경계 이하의 문턱]
#tr[
For $x≤B$, if $W in K_(j+1)$, then (10) holds with $v=v_j$, $G=W$, $N=c m$. The first condition follows from (16). The second follows from $U≥S-e$ in (18), even if the bin straddles $B$. We have $v_(j+2)≤B+2ell≤D^7$. By Lemma 3 this event, denoted by $cal(E)_j$, has probability at most $D^(-600)$ under every translation of $W$.
][
$x≤B$이고 $W in K_(j+1)$이면 $v=v_j$, $G=W$, $N=c m$으로 놓은 식 (10)의 사건이 일어난다. 첫 조건은 식 (16)에서 나온다. 두 번째 조건은 구간이 $B$에 걸쳐 있어도 식 (18)의 $U≥S-e$에서 나온다. $v_(j+2)≤B+2ell≤D^7$이다. 이 사건을 $cal(E)_j$로 쓰자. 보조정리 3에 따라 $W$에 어떤 고정 벡터를 더해도 확률은 $D^(-600)$ 이하다.
]

#tr[
Use (5) requiring $cal(E)_j$ for the bin of an admissible score. The actual bin may depend on private noise. Bound the supremum by a sum over bins, dropping this bin indicator before integrating over $W$. The tail in (22) costs at most $q$ over all bins. Otherwise use (23) at $v_j$ and $phi_tau ≤sigma^(-1) phi$. The dominating probability is for $W$ shifted by $r v_j e_i$. After summing rows this costs at most $q(1+10rho)D^(-600)/sigma$ per bin. There are at most $2D^7$ such bins, for a total including tails at most $2q$.
][
식 (5)에서 후보 문턱이 속한 구간에 $cal(E)_j$를 요구한다. 실제 구간은 독립 잡음에 따라 달라질 수 있다. 상한값을 구간별 합으로 제한해 실제 구간의 지시함수를 뺀 뒤 $W$에 대해 적분한다. 식 (22)의 꼬리는 전 구간을 합쳐 $q$ 이하다. 나머지에는 $v_j$에서 식 (23)과 $phi_tau ≤sigma^(-1) phi$를 쓴다. 그러면 $W$를 $r v_j e_i$만큼 옮겼을 때의 확률로 상계를 얻는다. 행에 대해 합하면 한 구간의 기여는 $q(1+10rho)D^(-600)/sigma$ 이하다. 이 구간은 $2D^7$개 이하라서 꼬리까지 합쳐 $2q$ 이하다.
]
#sub[Scores above the transition][경계보다 높은 문턱]
#tr[
For $x>B$ and $W in K_j$ use the final line of (16). The error there costs at most $q$. Equations (19),(20) show that rows outside $J(x)$ and weak rows cost at most $11q$. For every remaining row, (21) puts $W$ within $sigma(q/v_j)^4$ of a finite endpoint of the section of $K_j$ along $e_i$. Indeed $x≤v_(j+1)$ and one displacement violates the constraint at $x$. Each section is an interval, possibly unbounded, a singleton or empty.
][
$x>B$이고 $W in K_j$이면 식 (16)의 마지막 줄을 쓴다. 거기서 오차는 $q$ 이하다. 식 (19), (20)에 따라 $J(x)$ 밖의 행과 약하게 연결된 행의 기여는 $11q$ 이하다. 나머지 행에서는 식 (21)에 따라 $W$가 $e_i$ 방향으로 본 $K_j$ 단면의 유한한 끝점에서 $sigma(q/v_j)^4$ 이내에 있다. 실제로 $x≤v_(j+1)$이고 한쪽으로 이동하면 $x$에서의 제약을 위반한다. 각 단면은 구간이며 무한 구간, 한 점 또는 공집합일 수 있다.
]


#tr[
The weight $omega_i$ is at most $(L_x (e_i^⊤W))/(c m)$. The tail in (22) costs at most $q$. Otherwise bound each bin by (23) at $v_j$, remove the random bin indicator by summing before integration and integrate along the line first. Since its conditional density is at most $1/(tau sqrt(2pi))$, after summing signed rows the endpoint cost divided by $q$ is at most
][
가중치 $omega_i$는 $(L_x (e_i^⊤W))/(c m)$ 이하다. 식 (22)의 꼬리 기여는 $q$ 이하다. 나머지에는 $v_j$에서 식 (23)을 쓴다. 적분 전에 구간별로 합해 실제 구간의 지시함수를 빼고 직선 방향으로 먼저 적분한다. 그 방향의 조건부 밀도는 $1/(tau sqrt(2pi))$ 이하다. 부호별 행에 대해 합한 끝점의 기여를 $q$로 나누면 다음 식 이하다.
]
$ (1+10rho)(2sigma)/(tau sqrt(2pi))
 sum_(j:v_j≥B-ell) (q/v_j)^4
 ≤2q^4 ((B-ell)^(-4)+1/(3ell(B-ell)^3))<1. $

#pagebreak()
#sub[One exit per observation][관측점마다 한 번만 세는 이탈]
#tr[
In all remaining cases $W$ exits the chain at index $l in {j-1,j,j+1}$, $l≥1$, because $W in K_(max(0,j-2))$ while it is outside $K_(j+1)$ for $x≤B$ and outside $K_j$ for $x>B$. Thus $abs(x-v_l)≤2ell$. There is just one such exit for a given $W$, even if several bins are admissible. The argument using the weights above $B$ was restricted to $W in K_j$. On the remaining event we can again work with actual rejections and (5).
][
나머지 모든 경우에 $W$가 처음 벗어나는 지수는 $l in {j-1,j,j+1}$이고 $l≥1$이다. $W in K_(max(0,j-2))$이지만 $x≤B$에서는 $K_(j+1)$ 밖에 있고 $x>B$에서는 $K_j$ 밖에 있기 때문이다. 따라서 $abs(x-v_l)≤2ell$이다. 후보 구간이 여럿이어도 $W$가 정해지면 이탈 지수는 하나다. $B$ 위에서 가중치로 바꿔 계산한 것은 $W in K_j$인 경우뿐이다. 나머지에서는 실제 기각 사건에 식 (5)를 다시 쓸 수 있다.
]

#tr[
Apply Lemma 2 to $K_j times Rn$ in one additional dimension. Its common set $C$ can be taken to depend only on $W$. Indeed all normalized moment vectors have last component zero and all layers are products. Discard $C^c$ before applying (5), at cost at most $3q$ in the actual FDR. In (5) impose membership in $C$ and the unique exit restriction. Discard the tail of (22) at cost at most $q$ over all bins.
][
차원을 하나 늘려 $K_j times Rn$에 보조정리 2를 쓴다. 정규화한 적분 벡터에서 마지막 성분은 0이고 각 층이 곱집합이므로 공통 집합 $C$는 $W$만으로 정할 수 있다. 식 (5)를 쓰기 전에 $C^c$를 빼면 실제 거짓 발견률에서 빠지는 값은 $3q$ 이하다. 식 (5)의 후보에 $C$에 속한다는 조건과 이탈 지수 조건을 건다. 식 (22)의 꼬리는 모든 구간에서 합계 $q$ 이하다.
]

#tr[
For the original positive direction $e$, use in (7)
][
원래 검정의 양의 방향 $e$에 대해 식 (7)에 다음 값을 넣는다.
]
$ v=(r e,sigma), quad nu=sqrt(tau^2-sigma^2)/r in (0,1), quad t_l=v_l≥T_0. $
#tr[
The projection onto the original space at time $t_l$ and sign $xi$ has mean $xi r v_l e$ and covariance
][
시각 $t_l$과 부호 $xi$에서 가우시안 벡터를 원래 공간에 사영하면 평균은 $xi r v_l e$이고 공분산은 다음과 같다.
]
$ I-r^2(1-nu^2)e e^⊤=I-(1-tau^2)e e^⊤. $
#tr[
This is the density of (23) at $v_l$ along the signed direction, times the unchanged perpendicular Gaussian density. Consequently (7) applies once for each original true test, including both signs when needed. Multiplication by $q(1+10rho)/(c m)$ and summation over at most $m$ tests gives the last term in (3).
][
이는 부호에 맞는 방향에서 $v_l$에 식 (23)을 적용한 밀도와, 수직 방향에서 변하지 않은 가우시안 밀도의 곱이다. 따라서 양측의 두 부호까지 포함해 원래의 참인 검정 하나마다 식 (7)을 한 번 쓴다. $q(1+10rho)/(c m)$을 곱해 최대 $m$개 검정에 대해 합하면 식 (3)의 마지막 항이 된다.
]
#sub[Total error][오차의 합]
#tr[
In units of $q$, apart from the logarithm in Section 3, the costs were one there, four for the terminal interval, five for the common exceptional events, two up to $B$, at most fourteen above $B$, and four for the final restriction and tail. Their sum is below 100. This proves (3). Its logarithm is at most
][
$q$를 단위로 하고 3절의 로그항을 따로 빼면 3절에서 1, 마지막 구간에서 4, 공통 예외 사건에서 5, $B$ 이하에서 2, $B$ 위에서 최대 14, 마지막 공통 제약과 꼬리에서 4를 얻었다. 합계는 100보다 작다. 이로써 식 (3)을 얻었다. 그 안의 로그항은 다음 식 이하다.
]
$ T_0^2/2-D+log(sqrt(2 pi)(T_0+1/T_0))=O(log D). $
#tr[
In Theorem 1, $rho -> 0$ and $(H+w_0)/sqrt(2 pi)∼sqrt(D/pi)$. Thus we have the required upper equivalent. A single construction below gives the matching lower bound even above any prescribed finite score.
][
정리 1의 조건에서 $rho -> 0$이고 $(H+w_0)/sqrt(2 pi)∼sqrt(D/pi)$이다. 따라서 필요한 상계를 얻었다. 다음 구성은 임의의 유한한 문턱 위에서도 같은 상수를 하한으로 준다.
]

#pagebreak()
#sec(9,[A matching one-factor example],[공통 요인 하나로 얻는 하한])
#tr[
Fix $q=e^(-D)$ with $D≥4$, $0<lambda<1$, any $B_0≥0$ finite and any $epsilon_0>0$. We show
][
$D≥4$인 $q=e^(-D)$와 $0<lambda<1$을 고정한다. 임의의 유한한 $B_0≥0$과 $epsilon_0>0$에 대해 다음 하한을 보인다.
]
#num(26)[$ sup E[FDP ind_(R>0,X≥B_0)]≥(q sqrt(D))/(c sqrt(pi)). $]
#tr[
This holds even if the signal fraction and every absolute pairwise correlation must be at most $epsilon_0$. The parameters in this section are local. Fix $0<d<U_0/2$. Divide $[d,U_0-d]$ into $J$ intervals of length $h=(U_0-2d)/J<d/4$ with right endpoints $w_j=d+j h$. Pick $0<b≤1/10$ with $b^2≤min(1-lambda,epsilon_0)$. Take $0<a<b$, eventually tending to zero. Define
][
신호 비율과 모든 검정 쌍의 상관 절댓값을 각각 $epsilon_0$ 이하로 제한해도 성립한다. 이 절의 기호는 앞 절과 별개다. $0<d<U_0/2$를 택한다. $[d,U_0-d]$를 오른쪽 끝점이 $w_j=d+j h$이고 길이가 $h=(U_0-2d)/J<d/4$인 $J$개 구간으로 나눈다. $b^2≤min(1-lambda,epsilon_0)$인 $0<b≤1/10$을 고른다. $0<a<b$로 놓고 나중에 $a$를 0으로 보낸다.
]
$
 tau^2=1-b^2, quad nu^2=1-a^2, quad C=1+a b, quad kappa=1-tau^2/C^2,\
 x_j=w_j/a, quad mu_j=C kappa x_j, quad delta_j=10exp(D-kappa x_j^2/2).
$
#tr[
Since $b^2≤kappa≤3 b^2≤0.03$, the sum of the $delta_j$ tends to zero on this fixed grid. Use $floor(m delta_j)$ signals in group $j$, all other rows null. With independent standard normals $W,E_i$ set
][
$b^2≤kappa≤3 b^2≤0.03$이므로 구간을 고정하고 $a$를 줄이면 $delta_j$의 합은 0으로 간다. $j$번째 집단에는 신호를 $floor(m delta_j)$개 두고 나머지는 모두 참인 검정으로 둔다. 독립인 표준정규 변수 $W,E_i$로 관측값을 만든다.
]
$ Z_i=a W+nu E_i quad (mu_i=0), quad Z_i=mu_j-b W+tau E_i quad (mu_i=mu_j>0). $
#tr[
Here $mu_j$ on the right identifies the signal group. Private variances are at least $1-b^2≥lambda$. Pairwise correlations are products of loadings of magnitude at most $b$. At small $a$ the signal fraction is at most $epsilon_0$.
][
오른쪽의 $mu_j$는 신호 집단의 평균이다. 독립 잡음의 분산은 $1-b^2≥lambda$ 이상이다. 검정 쌍의 상관은 절댓값이 $b$ 이하인 두 계수의 곱이다. $a$가 작으면 신호 비율도 $epsilon_0$ 이하다.
]
#sub[Where the population crosses][모집단 비율이 기각 기준을 넘는 위치]
#tr[
Fix $W=w in [w_j-h,w_j]$. In the limiting population as $m -> infinity$ divide the passing proportion at score $x≥u$ by $c Q(x)/q$. Group $k$ contributes in its positive tail
][
$W=w in [w_j-h,w_j]$로 고정한다. $m -> infinity$일 때의 모집단에서 문턱 $x≥u$를 넘는 비율을 $c Q(x)/q$로 나눈다. 집단 $k$가 양의 방향에서 더하는 값은 다음과 같다.
]
$ A_k (x)=(q delta_k Q(v_k (x)))/(c Q(x)), quad v_k (x)=(x-mu_k +b w)/tau. $
#tr[Completing the square gives][제곱을 완성하면 다음 항등식을 얻는다.]
#num(27)[$
 (x^2-v_k (x)^2-kappa x_k^2)/2
 =-(C^2-tau^2)/(2tau^2)(x-x_k)^2
 -(b(w-a x)(C x-mu_k))/(tau^2)
 -(b^2(w-a x)^2)/(2tau^2).
$]
#tr[
At $x=x_j$, $1≤v_j (x_j)≤tau x_j/C≤x_j$ for small $a$. The left side is then nonnegative for $k=j$. Thus (4) gives $A_j (x_j)≥10/(2c)>1$.
][
$x=x_j$에서 $a$가 작으면 $1≤v_j (x_j)≤tau x_j/C≤x_j$이다. 따라서 $k=j$일 때 왼쪽이 음이 아니다. 식 (4)에서 $A_j (x_j)≥10/(2c)>1$을 얻는다.
]


#pagebreak()
#sub[Excluding all earlier crossings][앞선 모든 문턱에서 기각을 막는 조건]
#tr[
For $u≤x≤x_j-2h/a$ we have $w-a x≥h$. Put $B'=d/a$. If $x≤2mu_k$ then $Q(v_k (x))≤1$ and (4) give
][
$u≤x≤x_j-2h/a$에서 $w-a x≥h$이다. $B'=d/a$로 쓴다. $x≤2mu_k$이면 $Q(v_k (x))≤1$과 식 (4)에서 다음을 얻는다.
]
$ A_k (x)≤10sqrt(2pi)(2mu_k+1) exp(-(1-4C^2 kappa) kappa x_k^2/2) -> 0, $
#tr[
since $4 C^2 kappa<1/2$. Otherwise $v_k (x)≥x/2$ and $C x-mu_k≥x/2$. By (4), $A_k (x)$ is at most 40 times the exponential of (27). If $x<B'/2$, its first term is at most $-b^2 B'^2/8$. For $x≥B'/2$, the second term is at most $-b h B'/4$. The other terms are nonpositive. These bounds are uniform over the finite grid. In two-sided testing the opposite signal tails cost at most $q sum_k delta_k -> 0$, since $mu_k-b w≥0$ for small $a$ and $tau≤1$.
][
이는 $4 C^2 kappa<1/2$이기 때문이다. 나머지 경우 $v_k (x)≥x/2$, $C x-mu_k≥x/2$이다. 식 (4)에 따라 $A_k (x)$는 식 (27)의 값을 지수로 한 지수함수의 40배 이하다. $x<B'/2$이면 첫 항은 $-b^2 B'^2/8$ 이하다. $x≥B'/2$이면 둘째 항은 $-b h B'/4$ 이하다. 나머지 항은 양수가 아니다. 구간이 유한 개이므로 이 상계들은 동시에 성립한다. 양측에서 신호의 반대쪽 꼬리 기여는 $q sum_k delta_k -> 0$ 이하다. $a$가 작으면 $mu_k-b w≥0$이고 $tau≤1$이기 때문이다.
]
#tr[The conditional null density at $z$ divided by $phi(z)$ is][참인 검정의 조건부 밀도를 $phi(z)$로 나눈 값은 다음과 같다.]
#num(28)[$ 1/nu exp(w^2/2) exp(-(w-a z)^2/(2nu^2)). $]
#tr[
The normalized null proportion in either convention is therefore at most $q e^((U_0-d)^2/2)/nu$, bounded away from one for small $a$ at fixed $d$. Hence the total is uniformly below one throughout $[u,x_j-2h/a]$. Also $x_j-2h/a≥(d-h)/a>max(u,B_0)$ for small $a$.
][
따라서 두 검정 방식에서 참인 검정의 정규화한 비율은 $q e^((U_0-d)^2/2)/nu$ 이하다. $d$를 고정하고 $a$를 충분히 줄이면 1과 양의 차이를 유지한다. 전체 비율은 $[u,x_j-2h/a]$에서 1보다 작고 차이가 균일하게 남는다. 또 $a$가 작으면 $x_j-2h/a≥(d-h)/a>max(u,B_0)$이다.
]
#sub[Returning to finite populations][유한한 검정 수에서의 하한]
#tr[
At fixed $a,w$ use prefixes of independent noise sequences for each group as $m -> infinity$. The true and total empirical proportions converge uniformly on $[u,x_j]$ almost surely. Apply the strong law on a countable dense set including endpoints, then use monotonicity and finite meshes of arbitrarily small oscillation for the continuous limiting tails. Rounding the group sizes changes no limit. The denominator is at least $c Q(x_j)/q>0$. The rank rule therefore places $X$ in $[x_j-2h/a,x_j]$ eventually almost surely.
][
$a,w$를 고정한다. $m$을 늘릴 때 집단별 독립 잡음 수열을 앞에서부터 필요한 만큼 쓴다. 참인 검정과 전체 검정의 관측 비율은 거의 확실하게 $[u,x_j]$에서 균등수렴한다. 양 끝점을 포함한 가산 조밀집합에서 강한 대수의 법칙을 적용한다. 극한 꼬리함수가 연속이므로 변화폭이 임의로 작은 유한 분할과 단조성을 쓰면 된다. 집단 크기의 반올림은 극한에 영향을 주지 않는다. 분모는 $c Q(x_j)/q>0$ 이상이다. 따라서 거의 확실하게 충분히 큰 $m$에서 $X in [x_j-2h/a,x_j]$다.
]
#tr[
There $abs(w-a z)≤2h+a$ for $x≤z≤x+1$. By (4), $Q(x+1)≤e^(-x) Q(x)$. Thus (28) on the positive side alone gives an almost sure lower limit on the indicated FDP of at least
][
이 구간에서 $x≤z≤x+1$이면 $abs(w-a z)≤2h+a$다. 식 (4)에 따라 $Q(x+1)≤e^(-x) Q(x)$이다. 따라서 식 (28)의 양의 방향만으로도 해당 사건에서 거짓 발견 비율의 하극한은 거의 확실하게 다음 식 이상이다.
]
$ (1-sum_k delta_k) (q e^(w^2/2))/(c nu) exp(-(2h+a)^2/(2 nu^2))(1-e^(-(d-h)/a)). $
#tr[
Apply Fatou's lemma and integrate on $[d,U_0-d]$, counting shared endpoints once. Take $a arrow.b 0$, then $J -> infinity$, then $d arrow.b 0$. This gives $q U_0/(c sqrt(2pi))$ and proves (26) and Theorem 1.
][
파투 보조정리를 적용하고 $[d,U_0-d]$에서 겹치는 끝점은 한 번만 세어 적분한다. 차례로 $a arrow.b 0$, $J -> infinity$, $d arrow.b 0$의 극한을 취하면 $q U_0/(c sqrt(2pi))$를 얻는다. 이로써 식 (26)과 정리 1을 증명했다.
]

#pagebreak()
#sec(10,[Very high thresholds as the eigenvalue falls],[고윳값의 감소 속도와 무관한 높은 문턱의 상계])

#lead[Theorem 4][정리 4] #tr[
Suppose $D≥10^100$ and $0<lambda<1$. Drop the restriction on $sigma sqrt(D)$. For $B=10^12 sigma^(-4) D^3$ as before, possibly now larger than $D^6$, we have
][
$D≥10^100$이고 $0<lambda<1$이면 $sigma sqrt(D)$에 대한 조건을 빼도 된다. 앞과 같이 $B=10^12 sigma^(-4) D^3$으로 두되 이제 $D^6$보다 클 수 있다. 다음 상계가 성립한다.
]
#num(29)[$ E[FDP ind_(R>0,X≥B)]≤q [30+(1+10/D)/c (10+(H+w_0)/sqrt(2 pi))]. $]
#tr[
By (26) with $B_0≥B$, the leading constant is sharp for this contribution even on replacing $B$ on the left by any larger finite cutoff, allowed to depend on $q,lambda$.
][
식 (26)에 $B_0≥B$를 넣으면 이 범위의 선도상수가 최선임을 알 수 있다. 왼쪽의 $B$를 더 큰 유한한 값으로 바꿔도 성립한다. 그 값은 $q,lambda$에 따라 달라도 된다.
]

#tr[
Here are the changes needed in Sections 6-8. Start at $B$ instead of $T_0$, using the high-score estimates throughout, including equality at $B$. Use bins of length $ell'=sigma/D$, let $rho'=1/D$ and use $tau'=sigma(1+rho')$. The usable interval is given just by $k(x)≥e^(1024 s(x))$. For $x≥B$,
][
6절부터 8절의 증명에서 바뀌는 부분을 밝힌다. 시작점을 $B$로 잡고 $B$를 포함한 전 구간에서 높은 문턱에 대한 추정을 쓴다. 구간 길이는 $ell'=sigma/D$, $rho'=1/D$, $tau'=sigma(1+rho')$로 정한다. $k(x)≥e^(1024 s(x))$인 구간을 쓴다. $x≥B$에서는 다음이 성립한다.
]
$ 1024 s(x)/x < ell'/8, quad 100sqrt(log x)/(sigma x) ≤1/(20D), quad sigma x≥1000sqrt(log x). $
#tr[
Use $log x≤2x^(1/4)$ and $1/sigma≤x^(1/4)$ for $x≥B$ by the formula for $B$. Thus (22) and (23) work with the new parameters. For the tail sum $20sum_(n≥floor(B)) n^(-200)/sigma<1$ use $B≥sigma^(-4)D^3$. The terminal interval of unused scores has length at most $ell'/8$ by the left-endpoint estimate in Section 6. Charge it by (5) at cost at most $3q$, handling an empty usable interval as well.
][
$x≥B$이면 $B$의 정의로 $1/sigma≤x^(1/4)$이다. 여기에 $log x≤2x^(1/4)$를 쓴다. 따라서 식 (22), (23)에 새 매개변수를 쓸 수 있다. 꼬리의 합 $20sum_(n≥floor(B)) n^(-200)/sigma<1$에는 $B≥sigma^(-4)D^3$을 쓴다. 6절의 왼쪽 끝점 추정에 따라 사용하지 않는 마지막 구간의 길이는 $ell'/8$ 이하다. 식 (5)로 기여를 $3q$ 이하로 제한한다. 사용 구간이 빈 경우도 포함한다.
]
#tr[
The fourth moment argument, (18)-(21) for high scores and their three exceptional events of total cost $3q$ require no lower bound on $sigma$ other than positivity. Indeed they use $x≥B$, $100s(n+1)≤sigma^2 n^2/8$ for $n≥floor(B)$, and the factors $e^(-s(x))=q/x$. In (24) use $y'=y+ell'/8$ since $y ell'/8>100s(y)$. Make the chain (25) on the usable interval with $v_1=B$, including a singleton final bin when needed.
][
4차 모멘트로 한 추정과 높은 문턱에서의 식 (18)부터 (21)까지는 $sigma>0$만 필요하다. 예외 사건 세 개의 기여는 합쳐서 $3q$ 이하다. 이 계산에는 $x≥B$, $n≥floor(B)$에서 $100s(n+1)≤sigma^2 n^2/8$, 그리고 $e^(-s(x))=q/x$를 쓴다. $y ell'/8>100s(y)$이므로 식 (24)에서는 $y'=y+ell'/8$을 쓴다. 식 (25)의 집합 열을 $v_1=B$에서 시작해 사용 구간 위에 만든다. 필요하면 끝점 하나를 마지막 구간으로 쓴다.
]
#tr[
At $X$ in bin $j$, $W in K_(max(0,j-2))$. If $W in K_j$, the endpoint calculation still works because $1/(ell' B^3)=10^(-36) sigma^11 D^(-8)$. This case costs at most $14q$. Otherwise the exit is at $j-1$ or $j$ and the single application of (7) works with the new density, at additional cost $4q$ for the tail and discarded set. No following bin is required, even at the last score. These charges total at most $24q$, proving (29).
][
$X$가 $j$번째 구간에 있으면 $W in K_(max(0,j-2))$이다. $W in K_j$이면 $1/(ell' B^3)=10^(-36) sigma^11 D^(-8)$이므로 단면의 끝점 계산이 그대로 성립한다. 이 경우의 기여는 $14q$ 이하다. 그 밖에는 이탈 지수가 $j-1$ 또는 $j$다. 새 밀도에 식 (7)을 한 번 쓰고 꼬리와 제외한 집합에 $4q$를 더한다. 마지막 문턱에서도 다음 구간이 필요 없다. 부가 항의 합은 $24q$ 이하여서 식 (29)가 성립한다.
]


#pagebreak()
#sec(11,[Singular score vectors with convex survival sets],[특이한 공분산과 볼록집합 조건])
#tr[
A condition on the threshold itself allows arbitrary singular score vectors. This is a separate statement. Ordinary BH need not have convex survival sets.
][
문턱을 정하는 규칙에 조건을 두면 공분산이 특이한 경우도 다룰 수 있다. 아래는 별도의 결과다. 통상적인 BH 절차가 이 볼록성 조건을 항상 만족하지는 않는다.
]

#lead[Corollary 5][따름정리 5] #tr[
Let $G∼gamma$, take any $n≥1$ unit vectors $v_i$ with repetitions allowed, and use the $c$ signs $cal(S)$ of Lemma 2. Set
][
$G∼gamma$이고 $v_i$는 임의의 단위벡터 $n≥1$개다. 중복되는 벡터도 허용한다. $cal(S)$는 보조정리 2의 부호 $c$개로 이뤄진 집합이다.
]
$ M_x (G)=1/(c n Q(x)) sum_(i=1)^n sum_(xi in cal(S)) ind_(xi v_i^⊤ G≥x), quad M_infinity=0. $
#tr[
Suppose $X$ takes finitely many ordered values $u≤x_1<…<x_J$ or infinity. Assume the events $X>x_j$ have nested closed convex representatives up to null sets. For $D≥10^100$ we have
][
문턱 $X$가 유한 개의 값 $u≤x_1<…<x_J$ 중 하나이거나 무한대라고 하자. 확률이 0인 부분을 제외하면 각 사건 $X>x_j$를 중첩된 닫힌 볼록집합으로 나타낼 수 있다고 하자. $D≥10^100$일 때 다음이 성립한다.
]
#num(30)[$ E min(1,q M_X)≤q [4+log(q/(c Q(T_0)))+1/c (10+(H+w_0)/sqrt(2pi))]. $]
#tr[
For $X<T_0$ use the uniform p-value integral in Section 3. Discard $C^c$ at cost $3q$. On each remaining finite layer $x_j≥T_0$, integrating the signed indicator divided by $Q(x_j)$ over the layer intersected with $C$ gives the average of its Gaussian section probabilities at the times
][
$X<T_0$에서는 3절의 균등한 $p$값 적분을 쓴다. $C^c$를 빼면 기여에서 빠지는 값은 $3q$ 이하다. 남은 유한한 문턱 $x_j≥T_0$에서 부호별 지시함수를 $Q(x_j)$로 나눈다. 이를 해당 층과 $C$의 교집합에서 적분하면 아래 시각에서의 가우시안 단면 확률을 평균한 값이 된다.
]
$ t_j=Q^(-1) (s Q(x_j)), quad 0<s<1. $
#tr[
Use the same uniform $s$ for every layer and both signs. The times increase and each has a density. Repeat the first such time for omitted earlier layers if needed. In (7) take $nu$ down to zero. For fixed perpendicular component, the sections of the $K_j∩C_0$ along $v_i$ are intervals. Away from their finitely many endpoints the indicators converge under Gaussian smoothing. The layers used are differences of such sections or empty. Each $t_j$ almost surely avoids the endpoints, so Fubini's theorem and bounded convergence apply. Sum over coordinates to obtain (30).
][
모든 층과 양쪽 부호에 같은 균등 변수 $s$를 쓴다. 시각은 증가하고 각각 밀도를 갖는다. 앞에서 뺀 층은 필요하면 처음 남은 시각으로 채운다. 식 (7)에서 $nu$를 0으로 보낸다. 수직 성분을 고정하면 $v_i$ 방향의 $K_j∩C_0$ 단면은 구간이다. 유한 개의 끝점을 피하면 가우시안 잡음을 줄일 때 지시함수가 수렴한다. 각 층은 두 단면의 차이이거나 공집합이다. $t_j$가 끝점에 놓일 확률은 0이므로 푸비니 정리와 유계수렴 정리를 쓴 뒤 좌표별로 합하면 식 (30)이 된다.
]

#tr[
For sharpness use $r W+sqrt(1-r^2)E_i$ with independent standard normals and $r=1/D$. Round $W/r$ up on a grid of step $1/D$ from $u$ to the first point at or above $U_0/r$, taking $u$ below it and infinity beyond it. The survival sets are halfspaces. At fixed $D$, use the strong law and bounded convergence as $n→infinity$. For $r u≤w≤U_0-log(D)/U_0$, the selected $x$ satisfies $abs(w-r z)≤r(D^(-1)+log(D)/u)$ for $x≤z≤x+log(D)/x$. This interval carries at least $(1-1/D)Q(x)$ standard mass by (4). By (28) with $a=r$ the positive tail alone gives at least $(1-o(1))q e^(w^2/2)/c$ even after capping, since $q e^(w^2/2)≤1$. Integration gives the lower equivalent in (1).
][
최선임을 보이기 위해 독립인 표준정규 변수로 $r W+sqrt(1-r^2)E_i$를 만들고 $r=1/D$로 둔다. $u$에서 $1/D$ 간격으로 $U_0/r$ 이상인 첫 점까지 격자를 만든다. $W/r$를 올림하되 격자 아래는 $u$, 위는 무한대로 정한다. 각 사건은 반공간이다. 고정된 $D$에서 $n→infinity$로 보내 강한 대수의 법칙과 유계수렴 정리를 쓴다. $r u≤w≤U_0-log(D)/U_0$에서 선택된 $x$에 대해 $x≤z≤x+log(D)/x$이면 $abs(w-r z)≤r(D^(-1)+log(D)/u)$다. 식 (4)에 따라 이 구간의 표준정규 확률은 $(1-1/D)Q(x)$ 이상이다. $q e^(w^2/2)≤1$이므로 식 (28)에 $a=r$를 쓰면 1에서 잘라도 양의 방향만으로 $(1-o(1))q e^(w^2/2)/c$ 이상이다. 적분하면 식 (1)의 하한을 얻는다.
]


#pagebreak()
#sec(12,[Scope of the constants],[선도상수의 적용 범위])
#tr[
The leading constants concern a supremum over all finite populations at each $q$. A fixed population has no such guarantee of attaining them. The proof uses arbitrarily many signals. It does not identify the worst matrix for a prescribed number of tests.
][
$q$를 정할 때마다 유한한 검정 수를 자유롭게 고른 경우의 상한값을 구했다. 검정 수를 하나로 고정해도 이 값에 도달한다는 보장은 없다. 하한을 구성할 때 신호 수를 얼마든지 늘릴 수 있어야 한다. 검정 수가 정해졌을 때 어떤 행렬이 최악인지도 이 증명만으로 알 수 없다.
]
#align(center)[
#table(columns:(1fr,auto,auto),align:(left,center,center),
 stroke:(x,y) => (top: if y < 2 {.45pt+subtle} else {none},bottom: if y == 3 {.45pt+subtle} else {none}),
 inset:(x:7pt,y:7pt),
 [#tr[Limit after division by $q sqrt(D)$][$q sqrt(D)$로 나눈 극한]], [#tr[Right tail][오른쪽 단측]], [#tr[Two tails][양측]],
 [#tr[Full supremum under Theorem 1][정리 1의 전체 상한값]], [$1/sqrt(pi)$], [$1/(2sqrt(pi))$],
 [#tr[High-score supremum in Theorem 4][정리 4에서 높은 문턱의 기여 상한값]], [$1/sqrt(pi)$], [$1/(2sqrt(pi))$],
 [#tr[Supremum of the capped ratio in Corollary 5][따름정리 5에서 1로 제한한 비율의 상한값]], [$1/sqrt(pi)$], [$1/(2sqrt(pi))$])
]
#tr[
Hoxha's examples \[3\] give a larger order for the full supremum when correlations are unrestricted. Theorem 4 locates the missing contribution. For a positive definite sequence with FDR bounded below by a positive constant times $q D$, the contribution on $X≥10^12 min(1/4,lambda)^(-2) D^3$ is negligible on that scale, taking $lambda$ to be the minimum eigenvalue. The transition as this eigenvalue falls and the sharp unrestricted coefficient remain open here.
][
Hoxha의 예 \[3\]에 따르면 상관에 제약이 없을 때 전체 상한값의 차수는 더 커진다. 정리 4는 이 차이가 어느 문턱에서 생기는지 제한한다. 양의 정부호인 행렬의 열에서 거짓 발견률이 $q D$의 양의 상수배 이상이라고 하자. $lambda$를 최소 고윳값으로 두면 $X≥10^12 min(1/4,lambda)^(-2) D^3$인 경우의 기여를 $q D$로 나눈 값은 0으로 간다. 최소 고윳값이 줄어들 때 차수가 바뀌는 지점과 제약 없는 경우의 정확한 선도상수는 여전히 남은 문제다.
]
#sub[References][참고 문헌]
#reference(1,[Lihua Lei.],[How Much Can Gaussian Dependence Inflate the Benjamini-Hochberg Procedure’s FDR?],[arXiv:2607.14812v4 (2026). #tr[Theorems 2.1 and 3.1, Propositions 2.2 and 3.2, Conjecture 1.][정리 2.1과 3.1, 명제 2.2와 3.2, 추측 1.]],"https://arxiv.org/pdf/2607.14812v4")
#reference(2,[Zijian Wei.],[Uniform FDR consistency of the Benjamini–Hochberg procedure under Gaussian dependence.],[arXiv:2611.40273v2 (2026). #tr[Theorems 4.1 and 5.1, Proposition 4.5 and Section 7.][정리 4.1과 5.1, 명제 4.5, 7절.]],"https://arxiv.org/pdf/2611.40273v2")
#reference(3,[Erdit Hoxha.],[The worst-case false discovery rate of the Gaussian Benjamini–Hochberg procedure.],[Hexagon 2612.04743v1 (2026). #tr[Theorem 1.][정리 1.]],"https://hexagonmath.org/pdf/2612.04743v1")
#reference(4,[Christer Borell.],[The Ehrhard inequality.],[C. R. Acad. Sci. Paris, Ser. I 337 (2003), 663–666. #tr[Theorem 1.1.][정리 1.1.]],"https://numdam.org/item/10.1016/j.crma.2003.09.031.pdf")
#v(1fr)
#text(size:9pt,fill:subtle)[#tr[
The proof is analytic. The supplementary calculations check selected identities. No human expert review or formal verification has been completed.
][
증명은 이론 계산만으로 성립한다. 부록 코드는 일부 항등식을 확인하는 용도다. 전문가 검토와 정형 증명 검증은 아직 받지 않았다.
]]

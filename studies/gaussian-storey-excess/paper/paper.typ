#let ko = sys.inputs.at("lang", default: "en") == "ko"
#let tr(en, kr) = if ko {kr} else {en}
#let title = tr("Excess false discovery rates in Gaussian Storey testing", "기각 기준에 상한을 둔 가우스 Storey 검정의 거짓발견률 초과분")
#let short = tr("Gaussian Storey testing", "가우스 검정과 Storey 방식")
#let author = "HyeongJun Yeo"
#set document(title: title, author: author, date: datetime(year: 2026, month: 12, day: 29))
#let ink = rgb("#172735")
#let mark = rgb("#075952")
#let shade = rgb("#506675")
#let body = tr(("New Computer Modern",), ("Pretendard","New Computer Modern"))
#let headingface = tr("New Computer Modern", "Pretendard")
#set page(paper: "a4", margin: (x: 23mm, top: 24mm, bottom: 23mm),
  header-ascent: 7mm, footer-descent: 7mm,
  header: context if counter(page).get().first() > 1 [
    #set text(font: headingface, size: 8.7pt, weight: tr(400,500), fill: shade)
    #tr[H. J. Yeo][여형준] #h(1fr) #short
    #v(-4pt)#line(length: 100%, stroke: 0.4pt + shade)
  ],
  footer: context [
    #set text(font: headingface, size: 8.8pt, fill: shade)
    #tr[29 December 2026][2026년 12월 29일] #h(1fr) #counter(page).display()
  ])
#set text(font: body, size: tr(10.9pt, 10.3pt), lang: tr("en","ko"), fill: ink, hyphenate: not ko)
#set par(justify: true, leading: tr(.62em,.82em), spacing: tr(.87em,.96em), linebreaks: "optimized")
#show math.equation: set text(font: "New Computer Modern Math", size: tr(1em,1.04em))
#show math.equation.where(block: true): set block(above: .86em, below: .86em, breakable: false)
#show math.equation.where(block: false): eq => if repr(eq.body).len() < 250 {box(eq)} else {eq}
#show heading: set text(font: headingface, weight: 700, fill: mark)
#show heading.where(level: 1): set text(size: tr(15pt,14pt))
#show heading.where(level: 2): set text(size: tr(12pt,11.5pt), fill: ink, weight: tr(700,600))
#show heading.where(level: 1): set block(above: 1.4em, below: .93em, sticky: true)
#show heading.where(level: 2): set block(above: 1.15em, below: .64em, sticky: true)
#show link: set text(fill: mark)
#let sec(n,en,kr) = heading(level:1)[#n#h(.62em)#tr(en,kr)]
#let sub(en,kr) = heading(level:2, tr(en,kr))
#let lead(en,kr) = block(above:.9em, below:.4em, sticky:true, text(weight: tr(700,600), tr(en,kr)))
#let panel(content) = block(width: 100%, above: 1em, below: 1em, inset: (x: 11pt, y: 9pt),
  fill: rgb("#eef6f5"), stroke: (left: 1.65pt + mark), breakable: false, content)
#let num(n,content) = {
  set math.equation(numbering: (..args) => text(font: body, size: .92em, fill: shade)[(#n)])
  content
}
#let ind = math.bb("1")
#let Prb = math.op("P")
#let Exp = math.op("E")
#let Var = math.op("Var")
#let dist = math.op("dist")
#let BH = math.op("BH")
#let FDR = math.op("FDR")
#let hdr = tr[Excess false discovery rates \ in Gaussian Storey testing][기각 기준에 상한을 둔 \ 가우스 Storey 검정의 거짓발견률 초과분]
#block[
  #set par(justify: false, leading: .42em)
  #text(size: 9.6pt, weight: tr(700,600), fill: mark)[#tr[Multiple testing][다중 검정]]
  #v(.3em)
  #text(font: headingface, size: tr(23pt,21pt), weight: 700)[#hdr]
  #v(.55em)
  #text(weight: tr(700,600))[#author]#h(.8em)#text(fill: shade, size: 9.6pt)[College of Pharmacy, Yonsei University]
]
#panel[
 #tr[In the capped Storey step-up rule with a plus-one correction, the worst Gaussian false discovery rate tends to the fixed tuning parameter $lambda$ as the nominal level $q$ decreases to zero and the number of tests may vary with $q$. We bound the excess above $lambda$ from both sides. The order changes when false nulls are allowed.][Storey 방식에서 추정할 때 1을 더하고 기각 기준의 상한을 $lambda$로 고정한다. 검정 수를 명목수준 $q$에 따라 달리할 때, $q$를 0으로 보내면 가우스 모형에서 거짓발견률의 상한값은 $lambda$에 가까워진다. 이 값을 넘는 폭의 차수는 거짓 귀무가설을 허용하는지에 따라 달라진다.]
 $ S_lambda (q)-lambda = Theta_lambda (q^2 log(1/q)), quad
    S_lambda^0 (q)-lambda = Theta_lambda (q^2). $
 #tr[Here $S_lambda$ allows all means, while $S_lambda^0$ imposes the global null. The bounds apply to right-sided and two-sided tests. The proof includes matching order bounds for ordinary Benjamini-Hochberg testing and a lower example stable over an interval of nominal levels.][위 식에서 $S_lambda$는 모든 평균을 허용한 상한값이고 $S_lambda^0$는 귀무가설이 모두 참일 때의 상한값이다. 오른쪽 단측 검정과 양측 검정에서 모두 성립한다. 일반 Benjamini-Hochberg 절차의 상한과 하한도 같은 차수로 증명하고, 명목수준이 일정 구간에서 바뀌어도 하한을 유지하는 예를 구성한다.]
]
#sec("1","Model and results","모형과 결과")
#tr[Write $phi$ for the standard normal density and $Q(x)=integral_x^infinity phi(t) dif t$. Use natural logarithms. At each level $0<q<1$ take any finite $m>=1$ jointly Gaussian statistics with means $mu_i$, variances one and arbitrary correlation matrix. Use one convention per family.][표준정규분포의 밀도를 $phi$, 오른쪽 꼬리확률을 $Q(x)=integral_x^infinity phi(t) dif t$로 쓴다. 로그는 자연로그다. 각 $0<q<1$에서 검정통계량 $m>=1$개가 결합정규분포를 따르고, 각각의 평균은 $mu_i$, 분산은 1이라고 하자. 상관행렬에는 제약을 두지 않는다. 한 집단에서는 같은 검정 방식을 쓴다.]
#align(center)[
 #set text(size: .96em)
 #table(columns: (auto,auto,auto), align: (left,center,center), inset: (x: 14pt, y: 4pt), stroke: none,
 table.hline(stroke: .65pt + mark),
 [#tr[Convention][검정 방식]],[$p_i$],[#tr[True null][귀무가설이 참인 조건]],
 table.hline(stroke: .36pt + shade),
 [#tr[Right-sided][오른쪽 단측]],[$Q(Z_i)$],[$mu_i<=0$],
 [#tr[Two-sided][양측]],[$2 Q(abs(Z_i))$],[$mu_i=0$],
 table.hline(stroke: .65pt + mark))
]
#tr[Given nondecreasing critical values $t_k$, let $R$ be the largest $k$ with $p_((k))<=t_k$, or zero if none. If $R>0$, reject exactly the labels with $p_i<=t_R$. Maximality gives exactly $R$ rejections even with ties. Write $V$ for the number of rejected true nulls. The false discovery proportion is $H=V/max(R,1)$ and the false discovery rate is $Exp H$. Set $D=log(1/q)$.][기각 기준 $t_k$는 $k$에 따라 줄지 않는다. $p_((k))<=t_k$를 만족하는 가장 큰 $k$를 $R$로 두고, 없으면 0으로 둔다. $R>0$이면 $p_i<=t_R$인 귀무가설을 기각한다. $R$이 최대이므로 동점이 있어도 기각 수는 정확히 $R$이다. 참인 귀무가설 중 기각한 수를 $V$로 둔다. 거짓발견비율은 $H=V/max(R,1)$이고 거짓발견률은 그 기댓값 $Exp H$이다. $D=log(1/q)$로 쓴다.]

#lead[Theorem 1. Ordinary BH][정리 1. 일반 BH 절차]
#tr[For $t_k=q k/m$ \[1\], in each convention $sup Exp H=Theta(q D)$ as $q arrow.r 0$. More precisely, for every sufficiently small $q$ and every $delta>0$ a finite family has at most $delta m$ false nulls and satisfies][기각 기준이 $t_k=q k/m$이면 \[1\] 두 방식 모두 $q arrow.r 0$에서 $sup Exp H=Theta(q D)$이다. 더 정확히는 충분히 작은 모든 $q$와 모든 $delta>0$에 대해 거짓 귀무가설이 $delta m$개 이하이고 다음 부등식이 성립하는 유한한 집단이 있다.]
#num(1)[$ Exp inf_(q<=v<=q(1+q^(2/5))) H_BH (v) >= c_ast q D. $]
#tr[Here $c_ast>0$ is absolute. All levels use the same realization. The example can have positive definite covariance, zero true means and positive false means.][여기서 $c_ast>0$은 절대상수다. 모든 명목수준에 같은 표본을 쓴다. 공분산행렬은 양의 정부호로, 참인 귀무가설의 평균은 0으로, 거짓 귀무가설의 평균은 양수로 잡을 수 있다.]

#lead[Theorem 2. Storey testing][정리 2. Storey 방식]
#tr[Fix $0<lambda<1$. Use the following capped version of the Storey rule \[2, 3\].][기준값 $0<lambda<1$을 고정하고 기각 기준의 상한을 둔 Storey 방식 \[2, 3\]을 쓴다.]
#num(2)[$ t_k=min{lambda, (q(1-lambda)k)/(1 + sum_(i=1)^m ind_{p_i>lambda})}. $]
#tr[Let $S_lambda (q)$ denote the supremum of $Exp H$, and $S_lambda^0 (q)$ the supremum with all nulls true. For either convention,][거짓발견률의 상한값을 $S_lambda (q)$로 쓰고, 귀무가설이 모두 참인 모형에서의 상한값을 $S_lambda^0 (q)$로 쓴다. 두 검정 방식에서 모두 다음이 성립한다.]
#num(3)[$ S_lambda (q)-lambda=Theta_lambda (q^2 D), quad S_lambda^0 (q)-lambda=Theta_lambda (q^2). $]
#tr[Constants may depend on $lambda$. Restricting to positive definite correlation matrices gives the same orders. The upper bounds allow arbitrary alternative p-values. In particular the global null is strictly suboptimal for sufficiently small $q$. Each supremum permits the dimension and the parameters to vary with $q$ and need not be attained. We do not determine leading constants.][상수는 $lambda$에 따라 달라질 수 있다. 양의 정부호 상관행렬로 제한해도 차수는 같다. 상한에서는 대립가설의 p값에 어떤 분포도 허용한다. 따라서 $q$가 충분히 작으면 모든 귀무가설이 참인 경우보다 더 큰 거짓발견률을 얻을 수 있다. 각 상한값을 구할 때 검정 수와 모수를 $q$에 따라 달리 정할 수 있으며, 그 값을 실제로 갖는 모형이 없을 수도 있다. 선도계수는 구하지 않는다.]

#sub("Relation to earlier results","선행 연구와의 관계")
#tr[For (2), identical uniform p-values under the global null give $min(lambda,q(1-lambda)m)$, since rejection occurs exactly when the common value passes rank $m$ and the cap. See Heesen and Janssen \[6, (6.2), (6.5) and the end of Section 6.2\]. This also equals the value for the BR-1S procedure in \[3, Proposition 17\]. Our question concerns the excess above that limiting value. The upper and lower orders for ordinary BH were reported by Wei \[4\] and Hoxha \[5\]. Our lower bound for ordinary BH follows the construction of \[5, Lemma 2, Proposition 3 and Sections 3–5\]. The localization for the Storey rule in Sections 3 and 4 and the reduction to two groups in Section 8 are the parts specific to this paper. We prove all ingredients needed here, including the stable version (1) that allows the level in a small subfamily to depend on the observations.][모든 귀무가설이 참이고 p값이 하나의 균등확률변수로 같으면, 식 (2)에서 기각 여부는 마지막 순위의 기준과 상한으로 결정된다. 따라서 거짓발견률은 $min(lambda,q(1-lambda)m)$이다. Heesen과 Janssen \[6\]의 식 (6.2), (6.5)와 6.2절 끝부분을 참고하라. 이 값은 \[3\]의 명제 17에서 BR-1S 방식으로 구한 값과 같다. 여기서는 이 예의 극한값을 얼마나 넘어설 수 있는지 구한다. 일반 BH의 상한과 하한의 차수는 Wei \[4\]와 Hoxha \[5\]가 보고했다. 여기서 쓰는 일반 BH의 하한 구성은 \[5\]의 보조정리 2, 명제 3과 3절부터 5절까지의 방법을 따른다. 3절과 4절에서 Storey 방식의 작은 p값을 제어하는 논증과 8절에서 두 집단으로 줄이는 방법이 이 논문의 몫이다. 이 논문은 필요한 논증을 모두 제시한다. 특히 식 (1)을 이용하면 작은 집단의 명목수준이 관측값에 따라 달라져도 된다.]

#sec("2","A maximal inequality for the nulls","귀무가설에 대한 최대부등식")
#tr[Let $n$ be the number of true nulls. If $n=0$ the rate vanishes. Factor the covariance matrix to write their centered scores as $X_i=u_i^⊤ G$, where $G$ is a finite standard Gaussian vector and $norm(u_i)=1$. This includes singular matrices. Let $P_i$ be the p-value from $X_i$ in the chosen convention. On true labels $P_i<=p_i$. Put][참인 귀무가설 수를 $n$이라 하자. $n=0$이면 거짓발견률은 0이다. 공분산행렬을 분해해 평균을 뺀 점수를 $X_i=u_i^⊤ G$로 쓴다. $G$는 유한 차원 표준 가우스 벡터이고 $norm(u_i)=1$이다. 특이행렬도 가능하다. $X_i$로 계산한 p값을 $P_i$라 하면 참인 귀무가설에서 $P_i<=p_i$이다. 다음과 같이 둔다.]
$ F(t)=1/n sum_(i=1)^n ind_{P_i<=t}, quad M=sup_(0<t<=1) F(t)/t. $
#tr[We prove the estimate of Wei \[4, Section 3\] in the form][Wei \[4, 3절\]의 추정을 다음 형태로 증명한다.]
#num(4)[$ Prb(M>=h)<=C/h quad (h>0), quad C=cases(e & #tr[two tails][양측], 2e & #tr[right tails][오른쪽 단측]). $]

#sub("Gaussian sections","가우스 단면")
#tr[Let $K$ be closed, convex and symmetric about zero, and $u$ a unit vector. With $G_perp$ standard Gaussian on the orthogonal complement of $u$, the function $k(x)=Prb(x u+G_perp in K)$ is even and nonincreasing on $x>=0$. For nonempty $K$ approximate its indicator by $exp(-j dist(dot,K))$ as $j$ increases. Distance to $K$ is convex by the triangle inequality applied to convex combinations of approximating points. Multiplying by the Gaussian density on the orthogonal complement gives a positive continuous log concave function.][원점에 대칭인 닫힌 볼록집합을 $K$, 단위벡터를 $u$로 둔다. $u$의 직교여공간에서 표준 가우스 벡터 $G_perp$를 잡으면 $k(x)=Prb(x u+G_perp in K)$는 짝함수이고 $x>=0$에서 증가하지 않는다. $K$가 비어 있지 않을 때 $j$를 늘려 $exp(-j dist(dot,K))$로 지시함수를 근사한다. 거리를 근사하는 두 점의 볼록결합에 삼각부등식을 적용하면 $K$까지의 거리가 볼록함수임을 알 수 있다. 직교여공간의 가우스 밀도를 곱하면 양의 연속 로그오목함수가 된다.]

#tr[Integration in one coordinate preserves log concavity here. Let $f,g$ be the one-coordinate slices at the endpoints of a segment in the remaining variables, with integrals $a,b$. Let $h$ be the slice at fraction $theta in (0,1)$. Equating the cumulative integrals of $f/a$ and $g/b$ defines an increasing map $T$ with $T'=b f/(a g(T))$. Change variables by $z=(1-theta)x+theta T(x)$, which increases onto the line. Log concavity and $1-theta+theta T'>=(T')^theta$ give][한 좌표에 대해 적분해도 로그오목성이 유지된다. 나머지 좌표가 이루는 공간에서 선분을 잡고, 양 끝의 한 좌표 단면을 $f,g$, 적분값을 $a,b$로 둔다. 비율 $theta in (0,1)$인 지점의 단면을 $h$라 하자. $f/a$와 $g/b$의 누적적분값이 같아지도록 증가함수 $T$를 정하면 $T'=b f/(a g(T))$이다. 실수축 전체를 지나며 증가하는 $z=(1-theta)x+theta T(x)$로 변수를 바꾼다. 로그오목성과 $1-theta+theta T'>=(T')^theta$에서 다음을 얻는다.]
$ integral h(z) dif z >= integral f(x)^(1-theta)g(T(x))^theta T'(x)^theta dif x = a^(1-theta)b^theta. $
#tr[Gaussian domination ensures continuity and integrability at each successive integration. Pass to the limit by dominated convergence. An even log concave function decreases weakly on the positive half-line. In dimension one the section is simply a symmetric interval indicator. For open symmetric convex $K$ use][각 단계에서 가우스 밀도로 제어할 수 있어 연속성과 적분가능성이 유지된다. 지배수렴으로 극한을 취한다. 짝함수인 로그오목함수는 양의 반직선에서 증가하지 않는다. 1차원에서는 단면이 대칭 구간의 지시함수다. 열린 대칭 볼록집합 $K$에는 다음 근사를 쓴다.]
$ K_j={x:norm(x)<=j, dist(x,K^c)>=1/j} arrow.t K. $
#tr[Distance to the empty set is infinity. The distance condition means that the open ball of radius $1/j$ lies in $K$. It is convex by intersection of translates and closed by continuity of distance.][공집합까지의 거리는 무한대다. 거리 조건은 반지름 $1/j$인 열린 공이 $K$에 들어간다는 뜻이다. 이 조건을 만족하는 집합은 평행이동한 볼록집합들의 교집합이라 볼록하고 거리함수가 연속이므로 닫혀 있다.]

#sub("Stopping on a finite grid","유한 격자에서의 정지")
#tr[For two tails the $Y_i=-log(2Q(abs(X_i)))$ each have density $e^(-y)$ on $y>=0$. Put][양측에서 $Y_i=-log(2Q(abs(X_i)))$의 밀도는 $y>=0$에서 $e^(-y)$이다. 다음과 같이 둔다.]
$ L_b=e^b/n sum_i (Y_i-b)_+, quad b>=0. $
#tr[Integration by parts using $phi(t)=-phi'(t)/t$ gives $x<=nu(x)=phi(x)/Q(x)<=x+1/x$ for $x>0$. As $nu'=nu(nu-x)$, the hazard $nu$ is increasing. Hence $L_b$ is even and convex in $G$, and its mean is one. The integral of $L_b$ over any open symmetric convex $K$ decreases weakly as $b$ grows. Indeed the integral of each term before averaging, with the section for $u_i$, equals][부분적분에 $phi(t)=-phi'(t)/t$를 쓰면 $x>0$에서 $x<=nu(x)=phi(x)/Q(x)<=x+1/x$를 얻는다. $nu'=nu(nu-x)$이므로 위험률 $nu$는 증가한다. 따라서 $L_b$는 $G$에 대한 짝함수이자 볼록함수이며 평균은 1이다. 열린 대칭 볼록집합 $K$에서 $L_b$를 적분한 값은 $b$에 따라 증가하지 않는다. 실제로 $u_i$ 방향 단면을 쓰면 평균 전의 각 항을 적분한 값은 다음과 같다.]
$ integral_0^infinity w e^(-w) k_i (Q^(-1)(e^(-b-w)/2)) dif w. $
#tr[On an increasing finite grid stop when $L_b>=h$ or at the final point. The stopped value is the initial one plus successive increments multiplied by indicators of no earlier crossing. Each indicator restricts the integral to an open symmetric convex set. The stopped expectation is therefore at most one and the crossing probability at most $1/h$. Exhaust the nonnegative rationals by finite grids, use continuity and approach $h$ from below. This gives the same probability bound for $sup_(b>=0)L_b$. If $F(t)/t>=h>e$, then $e t<=1$ and $L_(-log(e t))>=F(t)/(e t)$. The empirical supremum is attained, proving (4). For right tails use that the two-sided p-value is at most twice the right-sided one. The proof works for every deterministic subfamily.][증가하는 유한 격자에서 $L_b>=h$가 되면 멈추고, 그렇지 않으면 마지막 점에서 멈춘다. 정지한 값은 초깃값에 각 증가분과 이전에 문턱을 넘지 않았다는 지시함수의 곱을 더한 것이다. 각 지시함수는 적분 영역을 열린 대칭 볼록집합으로 제한한다. 따라서 정지한 값의 기댓값은 1 이하이고 문턱에 이를 확률은 $1/h$ 이하다. 유한 격자를 늘려 음이 아닌 유리수를 모두 포함시키고, 연속성을 쓴 뒤 아래에서 $h$로 접근하면 $sup_(b>=0)L_b$에 같은 상한을 얻는다. $F(t)/t>=h>e$이면 $e t<=1$이고 $L_(-log(e t))>=F(t)/(e t)$이다. 경험적 상한값을 실제로 달성하므로 (4)가 성립한다. 오른쪽 단측에서는 양측 p값이 단측 p값의 두 배 이하임을 쓴다. 미리 정한 어떤 부분집단에도 적용된다.]

#tr[Ordinary BH satisfies $H<=min(1,q(n/m)M)$, by counting true passes at the selected threshold. Integrating $min(1,a/x)$ over $0<x<1$ gives][일반 BH에서 선택된 문턱을 넘는 참 귀무가설을 세면 $H<=min(1,q(n/m)M)$이다. $min(1,a/x)$를 $0<x<1$에서 적분하면 다음을 얻는다.]
#num(5)[$ Psi(a)=cases(a(1+log(1/a)) & 0<a<1, 1 & a>=1), quad Psi(0)=0. $]
#tr[Thus $Exp H<=Psi(C q n/m)$, proving the upper bound of Theorem 1.][따라서 $Exp H<=Psi(C q n/m)$으로 정리 1의 상한이 성립한다.]

#sec("3","Localization for Storey testing","Storey 방식의 작은 p값 제어")
#tr[Constants in Sections 3 and 4 can depend on $lambda$. Write][3절과 4절의 상수는 $lambda$에 따라 달라질 수 있다. 다음과 같이 둔다.]
$ B=F(lambda), quad A=1-B, quad d=Exp[A B], quad Exp B=lambda. $
#tr[If $R>0$ use $t=t_R$ from (2). The denominator is at least $n A$ since the centered true p-values are no larger than the original ones. Thus $V<=n F(t)$ and $t<=q R/(n A)$ on $A>0$, whence][기각 수가 양수이면 식 (2)의 $t=t_R$을 쓴다. 중심화한 참 귀무가설의 p값은 원래 p값 이하이므로 분모는 $n A$ 이상이다. $A>0$에서 $V<=n F(t)$이고 $t<=q R/(n A)$이므로]
#num(6)[$ H<=(q F(t))/(A t), quad t<=lambda. $]
#tr[A zero rejection count contributes zero. For $rho_(i j)=u_i^⊤ u_j$ put $r_(i j)=sqrt(2(1-rho_(i j)))$ in right tails and $r_(i j)=sqrt(2(1-abs(rho_(i j))))$ in two tails. With $I_i=ind_{P_i<=lambda}$ there exists $c>0$ such that][기각 수가 0이면 기여도 0이다. $rho_(i j)=u_i^⊤ u_j$에 대해 오른쪽 단측에서는 $r_(i j)=sqrt(2(1-rho_(i j)))$, 양측에서는 $r_(i j)=sqrt(2(1-abs(rho_(i j))))$로 둔다. $I_i=ind_{P_i<=lambda}$라 하자. 어떤 $c>0$에 대해]
#num(7)[$ Prb(I_i!=I_j)>=c r_(i j). $]
#tr[For two tails orient the second vector so the correlation is nonnegative. Put $z=Q^(-1)(lambda)$ or $Q^(-1)(lambda/2)$, respectively. For correlation $rho$ close to one, condition on $z<X_i<z+sqrt(1-rho^2)$. The conditional mean $rho X_i$ is within a bounded number of standard deviations of $z$. The other variable falls in $(z-sqrt(1-rho^2),z)$ with probability bounded below by a positive constant. For two tails this interval lies inside $(-z,z)$ for $rho$ sufficiently near one. The conditioning interval has probability at least a constant times $r_(i j)$. Elsewhere use continuity and compactness. Nonsingular pairs have positive densities, and at correlation $-1$ in right tails the events differ with positive probability. Continuity at the singular endpoints follows by coupling with two independent normals, since the boundary has probability zero.][양측에서는 두 번째 벡터의 부호를 골라 상관계수를 음이 아니게 만든다. 단측과 양측에서 각각 $z=Q^(-1)(lambda)$와 $Q^(-1)(lambda/2)$를 쓴다. 상관계수 $rho$가 1에 가까울 때 $z<X_i<z+sqrt(1-rho^2)$로 조건을 건다. 조건부 평균 $rho X_i$와 $z$ 사이 거리를 조건부 표준편차로 나눈 값은 유계다. 따라서 다른 변수가 $(z-sqrt(1-rho^2),z)$에 들어갈 확률은 어떤 양의 상수 이상이다. 양측에서는 $rho$가 1에 충분히 가까우면 이 구간이 $(-z,z)$ 안에 있다. 조건을 건 구간의 확률은 상수 곱하기 $r_(i j)$ 이상이다. 나머지 범위에서는 연속성과 콤팩트성을 쓴다. 비특이인 두 변수의 밀도는 양수이고, 단측에서 상관계수가 $-1$일 때도 두 사건이 다를 확률은 양수다. 특이한 끝점에서도 독립인 두 정규변수로 표현하면 경계의 확률이 0이라 연속성이 성립한다.]

#tr[The mean of the left side of (7) over ordered pairs is $2d$. Choose one reference row $u$ for which the mean of $r_i=r_(i,u)$ is at most $C_0 d$. For two tails orient each row toward it. Write][식 (7)의 왼쪽을 순서쌍 전체에서 평균하면 $2d$이다. 따라서 $r_i=r_(i,u)$의 평균이 $C_0 d$ 이하가 되는 기준 행 $u$를 고를 수 있다. 양측에서는 각 행의 부호를 기준 행에 맞춘다. 다음과 같이 쓴다.]
$ X=u^⊤ G, quad rho_i=u_i^⊤ u, quad X_i=rho_i X+W_i, quad Exp W_i^2=1-rho_i^2<=r_i^2. $
#tr[The residual vector $W$ is independent of $X$ but its coordinates may be dependent. Choose a large fixed $K$. Set $T={X<=K}$ for right tails and $T={abs(X)<=K}$ for two tails. Then for some $0<t_0<lambda$,][잔차 벡터 $W$는 $X$와 독립이지만 잔차끼리는 의존할 수 있다. 충분히 큰 $K$를 고정한다. 단측에서는 $T={X<=K}$, 양측에서는 $T={abs(X)<=K}$로 둔다. 어떤 $0<t_0<lambda$에 대해 다음이 성립한다.]
#num(8)[$ Exp[A ind_(T^c)]<=d/100, quad Prb(T, M_0>=h)<=C_1 d/h quad (h>0), quad M_0=sup_(0<t<=t_0)F(t)/t. $]
#tr[For $r_i>=1/2$, the probability of both $T^c$ and a failure $I_i=0$ is at most $2r_i Prb(T^c)$. If $r_i<1/2$, then $rho_i>7/8$ and on $T^c$ a failure requires $abs(W_i)>=K/2$ once $K>=4(abs(z)+1)$. Its probability is at most $4r_i^2/K^2$. Average and then choose $K$.][먼저 $r_i>=1/2$이면 $T^c$에서 $I_i=0$이 될 결합확률은 $2r_i Prb(T^c)$ 이하다. $r_i<1/2$이면 $rho_i>7/8$이고 $K>=4(abs(z)+1)$인 한 $T^c$에서 $I_i=0$이 되려면 $abs(W_i)>=K/2$여야 한다. 이 확률은 $4r_i^2/K^2$ 이하다. 평균을 구한 다음 $K$를 정한다.]

#tr[For the second bound the rows with $r_i>=1/2$ account for at most $2C_0 d$ of the family, so (4) controls their contribution. On $T$ the relevant score $X_i$ or $abs(X_i)$ for any remaining row is at most $K+abs(W_i)$. Take $t_0=Q(2K+2)$ or smaller. We have][두 번째 상한을 보자. $r_i>=1/2$인 행의 비율은 $2C_0 d$ 이하라서 (4)를 적용할 수 있다. 나머지 행은 $T$에서 해당 점수 $X_i$ 또는 $abs(X_i)$가 $K+abs(W_i)$ 이하다. $t_0$를 $Q(2K+2)$ 이하로 잡으면]
$ Exp[ind_T ind_{P_i<=t_0}/P_i]<=C_K r_i. $
#tr[For $r_i=0$ the left side vanishes. Otherwise it is bounded by integrating $1/Q(K+s)$ on $s>=K+2$ against the law of $r_i abs(N(0,1))$. The reciprocal is at most $C(1+K+s)e^((K+s)^2/2)$. Split the normal exponent into halves. Since $r_i<1/2$ one obtains an integrable bound $C_K (1+s)exp((K+s)^2/2-s^2)$ times $r_i^(-1) exp(-(K+2)^2/(4r_i^2))<=C_K r_i$. Bound the supremum for these rows by averaging the individual reciprocal terms, apply Markov's inequality and split $h$ between the two groups. This proves (8).][실제로 $r_i=0$이면 왼쪽이 0이다. 그 밖에는 $s>=K+2$에서 $1/Q(K+s)$를 $r_i abs(N(0,1))$의 분포에 대해 적분한 값 이하다. 이 역수는 $C(1+K+s)e^((K+s)^2/2)$ 이하이다. 정규밀도의 지수를 반으로 나누면 $r_i<1/2$이므로 적분가능한 $C_K (1+s)exp((K+s)^2/2-s^2)$에 $r_i^(-1)exp(-(K+2)^2/(4r_i^2))<=C_K r_i$를 곱한 상한을 얻는다. 이 행들의 상한값을 개별 역수 항들의 평균으로 제어하고 마르코프 부등식을 쓴다. 두 집단에 문턱 $h$를 나누어 적용하면 (8)이 성립한다.]

#sec("4","Upper bounds for the Storey excess","Storey 방식에서 기준값을 넘는 폭의 상한")
#tr[For small $q$ we first prove][먼저 $q$가 작을 때 다음을 보인다.]
#num(9)[$ Exp H>=lambda quad ==> quad d<=C q. $]
#tr[Compare $H$ with $B-A B/2$, which is nonnegative with mean $lambda-d/2$. On $T^c$ the positive excess is at most $3 A/2$, costing at most $3d/200$. On $T$ use three ranges, fixing a large $L$ and taking $L q<1/2$.][비교 대상 $B-A B/2$는 음이 아니며 평균이 $lambda-d/2$다. $T^c$에서 $H$가 이 값을 넘는 폭은 $3 A/2$ 이하이므로 기댓값에 미치는 영향은 $3d/200$ 이하다. $L$을 크게 고정하고 $L q<1/2$로 잡아 $T$를 세 구간으로 나눈다.]

- #tr[If $A<=L q$, the same comparison costs at most $3L q/2$.][$A<=L q$이면 같은 비교로 $3L q/2$ 이하를 얻는다.]
- #tr[If $L q<A<=1/2$, the comparison value is at least $1/4$. A threshold $t>t_0$ gives $H<=1/(L t_0)<=1/4$. Otherwise a positive excess entails $M_0>L/4$, costing at most $4C_1d/L$.][$L q<A<=1/2$이면 비교 대상이 $1/4$ 이상이다. $t>t_0$이면 $H<=1/(L t_0)<=1/4$이다. 그 밖에 초과분이 양수이려면 $M_0>L/4$여야 하므로 기여는 $4C_1d/L$ 이하다.]
- #tr[If $A>1/2$, the contribution with $t>t_0$ is at most $2q Exp[B ind_{A>1/2}]/t_0<=4q d/t_0$. By (6) and (8) the remaining part costs at most $Psi(2C_1 q d)$.][$A>1/2$이면 $t>t_0$인 부분의 기여는 $2q Exp[B ind_{A>1/2}]/t_0<=4q d/t_0$ 이하다. (6)과 (8)에 따라 나머지는 $Psi(2C_1 q d)$ 이하다.]

#tr[Choose $L>=max(4/t_0,64C_1)$, so $4C_1/L<=1/16$. If $d>=q$, the two terms in the last range are $o(d)$ uniformly by (5). Taking expectations proves (9). The case $d<q$ is immediate.][이제 $L>=max(4/t_0,64C_1)$로 잡아 $4C_1/L<=1/16$이 되게 한다. $d>=q$이면 (5)에 따라 마지막 구간의 두 항은 균일하게 $o(d)$이다. 기댓값을 취하면 (9)를 얻는다. $d<q$이면 자명하다.]

#sub("A median comparison","중앙값을 이용한 비교")
#tr[Assume $0<d<=C q$. At least $7n/8$ rows satisfy $r_i<=8C_0 d$. Call this set $J$. We claim][이제 $0<d<=C q$라고 하자. 적어도 $7n/8$개 행이 $r_i<=8C_0 d$를 만족한다. 이 행들의 집합을 $J$로 둔다. 다음 두 부등식이 핵심이다.]
#num(10)[$ Prb(A<=1/8)<=lambda+O(d^2), quad Prb(T^c, A>1/8)<=O(d^2). $]
#tr[For the second inequality instead take rows with $r_i<=16 C_0d$, leaving at most $n/16$ others. The expected number of failures on $T^c$ among the close rows divided by $n$ is $O(d^2)$ by the squared residual bound in (8). Apply Markov's inequality at $1/16$.][두 번째 부등식에는 $r_i<=16 C_0d$인 행을 쓴다. 나머지는 $n/16$개 이하다. (8)의 잔차 제곱 상한에 따르면 $T^c$에서 이 가까운 행들 중 통과하지 못한 수의 기댓값을 $n$으로 나눈 값은 $O(d^2)$이다. $1/16$에서 마르코프 부등식을 쓴다.]

#tr[For the first inequality let $M_J$ be the median of the residuals in $J$, averaging the middle two in an even sample. It is independent of $X$, has mean zero by symmetry, and satisfies][첫 번째 부등식에는 $J$에 속한 잔차들의 중앙값 $M_J$를 쓴다. 개수가 짝수이면 가운데 두 값의 평균을 쓴다. $M_J$는 $X$와 독립이고 대칭성에 따라 평균이 0이다. 또한 다음이 성립한다.]
$ Exp M_J^2 <= 2/abs(J) sum_(i in J) Exp W_i^2 = O(d^2). $
#tr[On $A<=1/8$ a strict majority of $J$ passes. For right tails their score median is at least $z$. Since $1-rho_i<=C_2 d^2$ on $J$,][$A<=1/8$이면 $J$의 과반수가 통과한다. 단측에서는 점수의 중앙값이 $z$ 이상이다. $J$에서 $1-rho_i<=C_2 d^2$이므로]
#num(11)[$ X+M_J+C_2d^2 abs(X)>=z. $]
#tr[For two tails, outside probability $O(d^2)$ fewer than $n/8$ rows in $J$ have $abs(W_i)>=z$, by Markov's inequality and $z>0$. Passing with sign opposite to $X$ requires such a residual. A strict majority of $J$ therefore passes with the same sign as $X$. This gives (11) as written or with $(-X,-M_J)$.][양측에서는 $z>0$이므로 마르코프 부등식에 따라 확률 $O(d^2)$의 예외를 빼면 $J$에서 $abs(W_i)>=z$인 행이 $n/8$개 미만이다. $X$와 반대 부호로 통과하려면 잔차가 그만큼 커야 한다. 따라서 $J$의 과반수가 $X$와 같은 부호로 통과한다. 그러면 (11)이 그대로 성립하거나 $(-X,-M_J)$로 바꾸면 성립한다.]

#tr[For $a=C_2d^2<1/2$ the inverse of $x mapsto x+a abs(x)$ differs from the identity at $y$ by at most $2a abs(y)$. Condition on $M_J$. Since $Q$ has bounded first and second derivatives, the probability of (11) is at most][$a=C_2d^2<1/2$일 때 $x mapsto x+a abs(x)$의 역함숫값과 $y$의 차이는 입력 $y$에서 절댓값이 $2a abs(y)$ 이하다. $M_J$로 조건을 건다. $Q$의 1차와 2차 도함수가 유계이므로 (11)의 확률은 다음 값 이하다.]
$ Exp Q(z-M_J)+O(a) <= Q(z)+O(d^2). $
#tr[Use this once for right tails and twice for two tails to obtain (10). If $d=0$, then $B$ takes only zero and one. On $B=0$ the cap precludes a true rejection, giving $Exp H<=lambda$.][단측에서는 한 번, 양측에서는 두 번 이 추정을 써서 (10)을 얻는다. $d=0$이면 $B$는 0과 1만 취한다. $B=0$에서 기각 기준의 상한 때문에 참 귀무가설을 기각할 수 없으므로 $Exp H<=lambda$이다.]

#tr[On $T ∩ {A>1/8}$, (6) bounds the contribution with $t>t_0$ by $8q Exp[B ind_{A>1/8}]/t_0=O(q d)$. The other part costs at most $Psi(8C_1 q d)$ by (8). Under the global null $H$ is zero or one, so (8) at a single threshold bounds that last cost by $8C_1 q d$. Equations (9) and (10) give both upper bounds of (3).][$T ∩ {A>1/8}$에서 (6)을 쓰면 $t>t_0$인 부분의 기여는 $8q Exp[B ind_{A>1/8}]/t_0=O(q d)$ 이하다. 나머지 부분은 (8)에 따라 $Psi(8C_1 q d)$ 이하다. 귀무가설이 모두 참이면 $H$가 0 또는 1이므로 (8)을 한 문턱에서만 써서 마지막 기여를 $8C_1 q d$ 이하로 줄인다. (9)와 (10)을 합치면 (3)의 두 상한을 얻는다.]

#sec("5","A family of distinguishable shifts","서로 구별할 수 있는 가우스 이동")
#tr[We turn to (1). We adapt Hoxha's separation, Gaussian selection and replication construction \[5, Sections 2–5\], including the even-cycle idea of Lemma 2 there. We assign one grid offset per class, adjust the margins and track all nearby nominal levels in a common realization. Set $N=ceil(q^(-1/20))$. Take five disjoint complete graphs on $N$ vertices and $p=5 binom(N,2)$ edge coordinates. Choose independent uniform vertex signs on all graphs and a common independent uniform sign $xi$. Define a finite law for $U$ on this space by][이제 (1)을 증명한다. 분포를 분리하고 가우스 점수를 고른 뒤 복제하는 Hoxha \[5, 2절부터 5절\]의 구성을 고쳐 쓴다. 보조정리 2의 짝수 길이 순환도 여기에 포함된다. 부류마다 격자 보정값을 하나씩 정하고 여유를 조정해, 가까운 명목수준을 모두 같은 표본에서 다룬다. $N=ceil(q^(-1/20))$로 놓고 꼭짓점이 $N$개인 서로소 완전그래프 5개를 잡는다. 간선에 대응하는 좌표는 $p=5 binom(N,2)$개다. 모든 꼭짓점에 독립으로 균등한 부호를 부여하고, 공통 부호 $xi$도 독립으로 균등하게 뽑는다. 이 공간에 다음과 같이 $U$의 유한 분포를 정한다.]
$ U_(a b)=xi sigma_a sigma_b / sqrt(N), quad B_0^2=norm(U)^2=5(N-1)/2. $
#tr[Let $W$ be standard Gaussian in the edge space. With $U$ independent of $W$, the density of $W+s U$ relative to the law of $W$ follows by completing the square.][간선 공간에서 $W$를 표준 가우스 벡터로 잡는다. $U$와 $W$는 독립이다. 완전제곱을 만들면 $W$의 분포에 대한 $W+s U$의 상대밀도가 나온다.]
$ Lambda_s (w)=Exp_U exp(s U^⊤ w-s^2 B_0^2/2). $
#tr[Denote this shifted law by $P_s$. Symmetry of $U$ makes $Lambda_s$ even. Put][이동한 분포를 $P_s$로 쓴다. $U$의 대칭성에 따라 $Lambda_s$는 짝함수다. 다음과 같이 정한다.]
$ K=512, quad J=floor((log N)/(8 K)), quad s_j=1-e^(-K j), quad 1<=j<=J. $
#tr[For all sufficiently large $N$ there exist compact sets $E_j$ such that, writing $E=union_j E_j$,][충분히 큰 모든 $N$에서 아래 조건을 만족하는 콤팩트집합 $E_j$가 있다. $E=union_j E_j$로 쓴다.]
#num(12)[$
 P_(s_j)(E_j)>=1/2, &quad norm(w)<=N^2 quad (w in E), \
 sup_(w in E, 0<=s<=s_J+1/N) Lambda_s (w)&<=N^4, \
 norm(w-w')_infinity &>=N^(-2) quad (w in E_j, w' in E_k, j!=k).
$]

#sub("Second moments and cycle counts","이차 모멘트와 순환 수")
#tr[With independent copies $U,U'$ we have][독립 복사본 $U,U'$로 다음을 얻는다.]
#num(13)[$ Exp Lambda_s (W)^2=Exp e^(s^2 U^⊤ U')<=e^(5/2)(1-s^2)^(-5/2), quad 0<=s<1. $]
#tr[Before multiplying by the common signs, the inner product in one graph is $((sum_a tau_a)^2/N-1)/2$ for independent uniform signs $tau_a$. A negative product of common signs costs at most $e^(1/2)$ per graph. Otherwise use a fresh standard normal $Z$ to bound the square exponential by][공통 부호를 곱하기 전 한 그래프의 내적은 독립인 균등 부호 $tau_a$에 대해 $((sum_a tau_a)^2/N-1)/2$이다. 공통 부호의 곱이 음수이면 그래프마다 $e^(1/2)$ 이하가 된다. 양수이면 독립인 표준정규변수 $Z$를 써서 제곱항의 지수함수를 다음과 같이 제어한다.]
$ Exp cosh(s Z / sqrt(N))^N <= Exp e^(s^2 Z^2/2)=(1-s^2)^(-1/2). $
#tr[Indeed $(log cosh x)'=tanh x<=x$ for $x>=0$. The graphs are independent given the common signs.][실제로 $x>=0$에서 $(log cosh x)'=tanh x<=x$이다. 공통 부호를 고정하면 그래프들은 독립이다.]

#tr[For $j<k$ let $I$ consist of even integers $ell$ in $[e^(K j+4), e^(K k-4)]$. By integrating $1/(4a)$ from the smallest index $a=ell/2$ through one past the largest,][$j<k$일 때 $[e^(K j+4), e^(K k-4)]$ 안의 짝수 $ell$ 전체를 $I$로 둔다. $a=ell/2$의 최솟값부터 최댓값에 1을 더한 수까지 $1/(4a)$를 적분하면]
$ A_I=sum_(ell in I) 1/(2ell) >= ((k-j)K-8)/4-1 >= 0.23(k-j)K. $
#tr[All lengths are at most $L=floor(N^(1/8))$. On each graph form the sum over undirected simple cycles, counted up to cyclic rotation and reversal.][모든 길이는 $L=floor(N^(1/8))$ 이하다. 각 그래프에서 방향과 출발점만 다른 단순 순환은 한 번만 세어 다음 합을 만든다.]
$ T_I (w)=sum_(ell in I) N^(-ell/2) sum_(C: abs(C)=ell) product_(a in C) w_a . $
#tr[Conditional on the signs under $P_s$, multiplication by the edge signs preserves every product. Thus the calculation uses independent $N(s/sqrt(N),1)$ entries. With $(N)_ell=N(N-1) dots.c (N-ell+1)$, uniformly for $s in [0,1]$ and all large $N$,][$P_s$에서 부호를 고정한 뒤 각 좌표에 해당 간선의 부호를 곱해도 모든 순환 곱은 그대로다. 따라서 독립인 $N(s/sqrt(N),1)$ 변수로 계산한다. $(N)_ell=N(N-1) dots.c (N-ell+1)$로 쓰면 충분히 큰 모든 $N$과 $s in [0,1]$에 대해 균일하게]
#num(14)[$ Exp_s T_I=sum_(ell in I) ((N)_ell s^ell)/(2ell N^ell), quad Var_s (T_I)<=1.1 A_I. $]
#tr[The expectation counts $(N)_ell/(2ell)$ cycles of length $ell$. Identical cycles contribute at most $e^(L/N) A_I$ to the variance. Cycles with disjoint edge sets have zero covariance. Two distinct cycles of lengths $ell,m'$ sharing $r>0$ edges share a union of $b>=1$ disjoint paths on $r+b$ vertices. Their normalized covariance is nonnegative and at most $e^(L/N)N^(-ell-m'+r)$ by using second moments on shared edges and means elsewhere.][길이 $ell$인 순환이 $(N)_ell/(2ell)$개이므로 기댓값이 나온다. 같은 순환끼리의 분산 기여는 $e^(L/N) A_I$ 이하다. 공통 간선이 없으면 공분산은 0이다. 길이가 $ell,m'$인 서로 다른 두 순환의 공통 간선이 $r>0$개라면 이들은 꼭짓점 $r+b$개 위의 서로소 경로 $b>=1$개를 이룬다. 공통 간선에는 이차 모멘트를, 나머지에는 평균을 쓰면 정규화한 공분산은 0 이상 $e^(L/N)N^(-ell-m'+r)$ 이하다.]

#tr[There are at most $N^ell (2 L^3)^b N^(m'-r-b)$ such ordered pairs. Specify the first sequence of vertices, the start and length of each common path there, its start and orientation in the second cycle, then the remaining vertices of the second cycle. Overcounting is harmless. Summing over $ell,m',r,b$ costs at most][이런 순서쌍은 $N^ell (2 L^3)^b N^(m'-r-b)$개 이하다. 첫 순환의 꼭짓점 열을 정하고 각 공통 경로의 시작점과 길이, 두 번째 순환에서의 시작점과 방향을 고른 다음 남은 꼭짓점을 채운다. 상한이므로 중복해서 세어도 된다. $ell,m',r,b$에 대해 모두 더한 값은 다음과 같이 작다.]
$ e^(L/N)L^3 sum_(b>=1) (2 L^3/N)^b = o(1). $
#tr[This proves (14). For the two strengths $s_j,s_k$ we have $s_j^ell<=e^(-e^4)$ and $s_k^ell>=1-e^(-4)$. Since $(N)_ell/N^ell>=1-L^2/N$, the means differ by at least $0.95 A_I$. Classify using their midpoint. By Chebyshev's inequality the error probability in one graph under either law is at most $24/(K abs(k-j))$. A majority of five errs with probability at most $10(24/(K abs(k-j)))^3$ by conditional independence. For either order, if $C_(j k)$ is the region voting for $j$, then][이로써 (14)를 증명했다. 두 세기 $s_j,s_k$에서 $s_j^ell<=e^(-e^4)$이고 $s_k^ell>=1-e^(-4)$이다. $(N)_ell/N^ell>=1-L^2/N$이므로 평균 차이는 $0.95 A_I$ 이상이다. 두 평균의 중간값으로 분류하자. 체비쇼프 부등식에 따라 한 그래프에서 틀릴 확률은 두 분포 모두 $24/(K abs(k-j))$ 이하다. 조건부 독립성에 따라 다섯 표 중 다수결이 틀릴 확률은 $10(24/(K abs(k-j)))^3$ 이하다. 두 순서 모두에서 $j$를 선택한 영역을 $C_(j k)$라 두면]
$ P_(s_j)(Lambda_(s_j)<e Lambda_(s_k))<=P_(s_j)(C_(j k)^c)+e P_(s_k)(C_(j k)). $
#tr[Summing over $k!=j$ gives at most $30(1+e)(24/K)^3<1/4$.][$k!=j$에 대해 더한 값은 $30(1+e)(24/K)^3<1/4$ 이하다.]

#sub("Compact decision regions","콤팩트한 판정 영역")
#tr[Let $E_j$ be the closed set satisfying $Lambda_(s_j)>=e Lambda_(s_k)$ for every $k!=j$, together with the norm bound and the full likelihood cap of (12). The norm restriction costs $O(N^(-2))$ by its second moment. Inside the ball the absolute $s$-derivative of the log likelihood is at most $B_0 N^2+B_0^2$ for $0<=s<=1$. A grid with gaps at most $N^(-3)$ and at most $N^3+2$ points detects every violation of the cap at height $N^4/2$ for large $N$. By (13) and Cauchy-Schwarz, $Exp_(s_j) Lambda_s<=C N^(5/16)$ there, since $1-s>=N^(-1/8)/2$. Markov's inequality and summation cost $o(1)$.][모든 $k!=j$에서 $Lambda_(s_j)>=e Lambda_(s_k)$이고 (12)의 노름과 우도 조건까지 만족하는 닫힌집합을 $E_j$로 둔다. 노름 제한으로 잃는 확률은 이차 모멘트에 따라 $O(N^(-2))$이다. 공 안에서 $0<=s<=1$이면 로그우도를 $s$로 미분한 값의 절댓값은 $B_0 N^2+B_0^2$ 이하다. 격자 간격을 $N^(-3)$ 이하로 정하고 격자점을 $N^3+2$개 이하로 두면 큰 $N$에서 우도 상한을 넘은 경우를 높이 $N^4/2$에서 모두 찾아낸다. 이때 $1-s>=N^(-1/8)/2$이므로 (13)과 코시 슈바르츠 부등식에 따라 $Exp_(s_j) Lambda_s<=C N^(5/16)$이다. 마르코프 부등식을 적용하고 더하면 잃는 확률은 $o(1)$이다.]

#tr[Finally $norm(nabla log Lambda_s)<=B_0$ by taking a weighted mean of $s U$. Between $E_j$ and $E_k$ the log likelihood ratio changes by at least two, so the maximum-norm distance is at least $1/(B_0 sqrt(p))>=N^(-2)$ for large $N$. This proves (12).][끝으로 $s U$의 가중평균을 쓰면 $norm(nabla log Lambda_s)<=B_0$이다. $E_j$와 $E_k$ 사이에서 로그우도비가 2 이상 변하므로 큰 $N$에서 최대노름 거리는 $1/(B_0 sqrt(p))>=N^(-2)$이다. 이로써 (12)를 얻었다.]

#sec("6","Gaussian alternatives with prescribed offsets","미리 정한 보정값을 쓰는 가우스 대립가설")
#tr[Set $c=1$ for right tails and $2$ for two tails and let $0<q<c Q(1)/2$. Put $p_c (y)=c Q(y)$ and $u=Q^(-1)(2q/c)>1$. A pass at $y$ means $Z>=y$ or $abs(Z)>=y$, respectively. In this section all parameters except the score $X arrow.r infinity$ are fixed. Consider any finite collection of nonempty compact sets $E_j subset.eq [-B,B]^p$ at pairwise maximum-norm distance at least $r>0$ with $r<=2B$. Set][오른쪽 단측에서는 $c=1$, 양측에서는 $c=2$로 놓고 $0<q<c Q(1)/2$라 하자. $p_c (y)=c Q(y)$, $u=Q^(-1)(2q/c)>1$로 쓴다. 문턱 $y$를 통과한다는 말은 각각 $Z>=y$ 또는 $abs(Z)>=y$를 뜻한다. 이 절에서는 무한대로 보낼 점수 $X$를 제외한 모수를 모두 고정한다. 비어 있지 않은 콤팩트집합 $E_j subset.eq [-B,B]^p$가 유한 개 있고 서로의 최대노름 거리가 $r>0$ 이상이라고 하자. $r<=2B$로 잡고 다음과 같이 둔다.]
$ a=1/(64p(1+B)), quad gamma=a r, quad epsilon=gamma/10^4. $

#lead[Selection lemma][선택 보조정리]
#tr[For each $j$, any $eta>0$ and any failure tolerance $alpha>0$ we construct finitely many Gaussian scores of variance one and positive means with nonnegative weights $omega$ summing to $o_(X arrow.r infinity)(1)$. The centered parts are linear in $W$ and additional independent standard normals. Set][각 $j$와 임의의 $eta>0$, 허용 실패확률 $alpha>0$에 대해 분산이 1이고 평균이 양수인 가우스 점수를 유한 개 구성한다. 음이 아닌 가중치 $omega$의 합은 $X arrow.r infinity$일 때 0으로 간다. 평균을 뺀 부분은 $W$와 추가한 독립 표준정규변수들의 선형결합이다. 다음과 같이 둔다.]
$ D_X (y,w)=q/(p_c (y)) sum omega ind_{#tr[pass at $y$][$y$에서 통과]}, quad W=w. $
#tr[For some fixed $C_ast>0$ and every sufficiently large $X$, with probability at least $1-alpha$ over the additional normals, the following hold simultaneously for $w in E=union_k E_k$, with $I_X=[X-C_ast/X,X+C_ast/X]$.][어떤 고정한 $C_ast>0$와 충분히 큰 모든 $X$에 대해, 추가 정규변수에 관한 확률 $1-alpha$ 이상으로 아래 세 조건이 $w in E=union_k E_k$에서 동시에 성립한다. 여기서 $I_X=[X-C_ast/X,X+C_ast/X]$이다.]
#num(15)[$
 sup_(y in I_X) D_X (y,w)&>=1+gamma/8 &&(w in E_j), \
 sup_(y in I_X) D_X (y,w)&<=1-gamma/4 &&(w in E ∖ E_j), \
 sup_(y>=u, y in.not I_X) D_X (y,w)&<=eta &&(w in E).
$]
#tr[At each level the construction assigns one offset to each class of auxiliary observations. A matching center lets all signed coordinate comparisons agree. All possible assignments are encoded before sampling.][각 단계에서 보조 관측값을 여러 부류로 나누고 부류마다 보정값을 하나씩 정한다. 중심이 맞으면 각 좌표의 양쪽 부호로 한 비교가 모두 일치한다. 가능한 배정을 표본을 뽑기 전에 전부 넣어 둔다.]

#sub("6.1   Counts of auxiliary normals","6.1   보조 정규변수의 개수")
#tr[Choose $3/4<beta<1$ close to one as specified below. Take $n_X=floor(X/phi(beta X))$ independent standard normals $G_b$ and put $T_b=X(G_b-beta X)$. The expected counting density is][아래에서 정할 대로 $3/4<beta<1$을 1에 가깝게 고른다. 독립 표준정규변수 $G_b$를 $n_X=floor(X/phi(beta X))$개 잡고 $T_b=X(G_b-beta X)$로 쓴다. 단위 구간당 기대 개수를 나타내는 밀도는]
$ c_X exp(-beta t-t^2/(2X^2)), quad c_X=n_X phi(beta X) / X<=1, quad c_X arrow.r 1. $
#tr[Assign indices cyclically to $P$ classes. For suitable constants $T>4$, $L>T+2$, $P,beta,C'$ the following all hold with probability at least $1-alpha/2$ for large $X$. In addition all indices with $T_b>=-L$ have distinct classes on the same event.][첨자를 $P$개 부류에 차례로 돌아가며 배정한다. $T>4$, $L>T+2$, $P,beta,C'$를 적절히 잡으면 큰 $X$에서 확률 $1-alpha/2$ 이상으로 다음이 모두 성립한다. 같은 사건에서 $T_b>=-L$인 첨자들은 모두 서로 다른 부류에 있다.]
#num(16)[$
 max_b abs(G_b)&<=beta X+T/X, quad 1/L sum_(-L+1<=T_b< -T)e^(T_b)>=1-10epsilon, \
 U(v)&=1/L (sum_(v-L-2<=T_b<v)e^(T_b)+e^v sum_b ind_{T_b>=v})<=1+10epsilon, \
 U(v)&<=C' e^((1-beta)v) quad (v<=-T).
$]

#tr[The middle bound holds for all real $v$. Partition the negative half-line into bins $[-(k+1)epsilon,-k epsilon)$, $k>=0$. The mean count in bin $k$ is at most $b_k=epsilon e^(beta(k+1)epsilon)$ and so is the variance. For all $k epsilon>=T$ at once the absolute deviations from the means are at most $epsilon b_k$ except with probability bounded by $sum_(k epsilon>=T)1/(epsilon^2 b_k)$, by Chebyshev's inequality. This bound tends to zero uniformly in $beta>3/4$ as $T$ increases. Choose $T$ a multiple of $epsilon$ such that this and $2e^(-beta T)/beta$, the bound for failure of the maximum restriction, are each below $alpha/10$. The number above $-T$ is at most a fixed $C_T$ except with probability below $alpha/10$ by Markov's inequality.][가운데 상한은 모든 실수 $v$에서 성립한다. 음의 반직선을 $[-(k+1)epsilon,-k epsilon)$, $k>=0$인 구간들로 나눈다. 구간 $k$에 속하는 개수의 평균과 분산은 모두 $b_k=epsilon e^(beta(k+1)epsilon)$ 이하다. 체비쇼프 부등식에 따라 $k epsilon>=T$인 구간 전체에서 평균과의 차이가 절댓값으로 $epsilon b_k$ 이하일 조건을 얻는다. 예외 확률은 $sum_(k epsilon>=T)1/(epsilon^2 b_k)$ 이하로, $T$가 커지면 $beta>3/4$에서 균일하게 0으로 간다. 이 상한과 최댓값 조건의 실패확률 상한 $2e^(-beta T)/beta$가 각각 $alpha/10$보다 작도록 $T$를 $epsilon$의 배수로 정한다. 마르코프 부등식을 쓰면 확률 $alpha/10$ 미만의 예외를 빼고 $-T$ 위의 개수도 고정 상수 $C_T$ 이하다.]

#tr[Each controlled bin contributes at most $(1+epsilon)e^epsilon epsilon$ to the exponential sum. If the bin ends at or below $v$ the bound gains a factor $e^((1-beta)v)$. A bin straddling $v$ costs at most another $e^epsilon$ in the latter estimate. At most $(L+2)/epsilon+2$ bins meet the interval in $U$, and the upper strip costs at most $C_T e^T$. Also $e^v sum_b ind_{T_b>=v}$ is bounded by a fixed constant, and by a constant times $e^((1-beta)v)$ for $v<=-T$, by summing the geometric series from $v$ to $-T$ and adding $e^v C_T$ when $v<=T$. These constants can be chosen uniformly in $3/4<beta<1$. Choose $L$ so large that all additive constants divided by $L$, including the bound for the last count, and $(T+4)/L$ are below $epsilon$. This gives the upper bounds.][개수 조건을 만족하는 각 구간이 지수합에 더하는 값은 $(1+epsilon)e^epsilon epsilon$ 이하다. 구간의 오른쪽 끝이 $v$ 이하이면 이 상한에 $e^((1-beta)v)$를 곱할 수 있다. $v$에 걸치는 구간은 이 추정에서 $e^epsilon$을 한 번 더 곱하면 된다. $U$의 합산 범위와 만나는 구간은 $(L+2)/epsilon+2$개 이하이고, 위쪽 영역의 기여는 $C_T e^T$ 이하다. $e^v sum_b ind_{T_b>=v}$도 고정 상수 이하이고 $v<=-T$에서는 상수 곱하기 $e^((1-beta)v)$ 이하다. $v$부터 $-T$까지 등비급수를 더하고 $v<=T$일 때 $e^v C_T$를 더하면 된다. 상수는 $3/4<beta<1$에서 공통으로 쓸 수 있다. 마지막 개수 항의 상한을 포함한 모든 덧셈 상수를 $L$로 나눈 값과 $(T+4)/L$이 $epsilon$ 미만이도록 $L$을 크게 잡는다. 이로써 상한을 얻는다.]

#tr[Now choose $beta$ so $e^(-(1-beta)L)>=1-epsilon$. On each whole bin in $[-L+1,-T)$ the mean is at least $(1-epsilon)epsilon e^(beta k epsilon)$ for large $X$. Subtract $epsilon b_k$ and multiply by $e^(-(k+1)epsilon)$ to get at least $(1-6epsilon)epsilon$ per bin. The retained length is at least $L-1-T-2epsilon$. Finally the expected number of pairs above $-L$ in one class, summed over classes, is at most $(e^(beta L)/beta)^2/P$ by independence and balanced sizes. Choose $P$ large. This proves (16).][이제 $e^(-(1-beta)L)>=1-epsilon$이 되도록 $beta$를 정한다. $[-L+1,-T)$에 온전히 들어간 구간의 평균은 큰 $X$에서 $(1-epsilon)epsilon e^(beta k epsilon)$ 이상이다. 여기서 $epsilon b_k$를 빼고 $e^(-(k+1)epsilon)$을 곱하면 구간마다 $(1-6epsilon)epsilon$ 이상을 얻는다. 남은 길이는 $L-1-T-2epsilon$ 이상이다. 마지막으로 $-L$ 위에서 같은 부류에 들어가는 쌍의 기대 개수는 독립성과 고른 배정에 따라 전체 부류를 합쳐 $(e^(beta L)/beta)^2/P$ 이하다. $P$를 크게 고르면 (16)이 성립한다.]

#sub("6.2   Gaussian rows and comparison of levels","6.2   가우스 점수와 단계별 비교")
#tr[Take finitely many centers in $E_j$ covering it within maximum-norm distance $r/128$. Use a grid in $[0,L]$ with endpoints and gaps at most $epsilon$. Index levels $i=1,dots.c,M_ast$ by every pair of a center $w_i$ and a map from the $P$ classes to the grid. Let $ell_(i b)$ be the assigned value for $b$ and $r_i=(i-1)Delta$, with spacing fixed below. For every $i,b$ and $v' in {± a e_h:1<=h<=p}$ use][집합 $E_j$에서 유한 개의 중심을 고른다. 집합 안의 모든 점이 어떤 중심에서 최대노름 거리 $r/128$ 안에 들게 한다. $[0,L]$에 양 끝점을 포함하고 간격이 $epsilon$ 이하인 격자를 둔다. 중심 $w_i$와 $P$개 부류에서 격자로 가는 함수를 짝지어 가능한 모든 쌍에 단계 번호 $i=1,dots.c,M_ast$를 붙인다. $b$가 속한 부류에 배정한 값을 $ell_(i b)$로, 단계 간격을 아래에서 정해 $r_i=(i-1)Delta$로 쓴다. 모든 $i,b$와 $v' in {± a e_h:1<=h<=p}$에 다음 점수와 가중치를 쓴다.]
#num(17)[$
 Z_(i b v')&=rho G_b+(v'^⊤ W)/X+(1-beta rho)X+(r_i+ell_(i b)-v'^⊤ w_i)/X, \
 omega_(i b v')&=(p_c (X))/q (1+gamma/4)/(2p L) exp(-r_i-ell_(i b)), quad rho=sqrt(1-a^2/X^2).
$]
#tr[The variances are one. For large $X$ the means are positive and the total weight is $O(n_X p_c (X))=o(1)$. At $y=X+(r_i+v)/X$ with $X(y-X)$ in any fixed compact range the opposite tail cannot pass for large $X$, by the maximum restriction in (16) and $beta<1$. A positive pass occurs exactly when][분산은 1이다. 큰 $X$에서 평균은 양수이고 총가중치는 $O(n_X p_c (X))=o(1)$이다. $y=X+(r_i+v)/X$에서 $X(y-X)$가 미리 고정한 유계 닫힌 구간에 있으면, (16)의 최댓값 조건과 $beta<1$에 따라 큰 $X$에서 반대쪽 꼬리는 통과하지 못한다. 양의 방향으로 통과할 필요충분조건은]
$ rho T_b+ell_(i b)+v'^⊤ (w-w_i)>=v. $
#tr[On this compact range a possible pass requires $T_b$ bounded above and below. Thus replacing $rho T_b$ by $T_b$ costs at most $epsilon$ for large $X$. Also $p_c (X)/p_c (y)=e^(r_i+v)(1+o(1))$ uniformly, by the hazard bounds.][이 범위에서 통과할 가능성이 있으면 $T_b$의 위아래가 모두 유계다. 따라서 큰 $X$에서 $rho T_b$를 $T_b$로 바꾸면 오차가 $epsilon$ 이하다. 위험률 상한과 하한을 쓰면 $p_c (X)/p_c (y)=e^(r_i+v)(1+o(1))$도 균일하게 성립한다.]

#tr[Set $h=a norm(w-w_i)_infinity<=1/(32p)$ and let $f_b$ be the fraction of these $2p$ comparisons passing. If all pass then $e^(v-ell_(i b))f_b<=e^(T_b+epsilon-h)$. If only some pass then the left side is at most $(1-1/(2p)) e^(T_b+epsilon+h)<=e^(T_b+epsilon-h)$. It is always at most $e^v$ and vanishes for $T_b<v-L-2$. Consequently this level contributes at most][$h=a norm(w-w_i)_infinity<=1/(32p)$로 놓고 $2p$번의 비교에서 통과한 비율을 $f_b$로 쓴다. 모두 통과하면 $e^(v-ell_(i b)) f_b<=e^(T_b+epsilon-h)$이다. 일부만 통과하면 왼쪽은 $(1-1/(2p))e^(T_b+epsilon+h)<=e^(T_b+epsilon-h)$ 이하다. 언제나 $e^v$ 이하이고 $T_b<v-L-2$일 때는 0이다. 따라서 이 단계의 기여는 다음 값 이하다.]
#num(18)[$ (1+o(1))(1+gamma/4)
 (e^(epsilon-h) U(v)+(1-e^(epsilon-h))_+ e^v/L sum_b ind_{T_b>=v}). $]
#tr[The last count times $e^v/L$ is at most $epsilon$ by the choice of $L$. For a wrong set $h>=gamma$, so (18) is at most $1-gamma/2$ for large $X$. The estimates give zero for $v>L+T+2$ and a bound $C'' e^((1-beta)v)$ for $v<=-T$. This last constant is independent of the spacing and compact range once $X$ is sufficiently large.][위에서 고른 $L$에 따라 마지막 개수에 $e^v/L$을 곱한 값은 $epsilon$ 이하다. 다른 집합에 속하면 $h>=gamma$이므로 큰 $X$에서 (18)은 $1-gamma/2$ 이하다. 같은 추정으로 $v>L+T+2$에서는 0이고 $v<=-T$에서는 $C'' e^((1-beta)v)$ 이하이다. $X$를 충분히 크게 잡으면 마지막 상수는 단계 간격과 고정 구간에 의존하지 않는다.]

#tr[For $w in E_j$ use a center with $h<=gamma/128$. For each $b$ in the lower sum of (16), prescribe the smallest grid point at least $-T_b+gamma/64$. These prescriptions are compatible because the classes are distinct. Complete the map arbitrarily. At that level use $v=0$. All these comparisons pass since $rho T_b>=T_b$. This gives a contribution at least][$w in E_j$이면 $h<=gamma/128$인 중심을 쓴다. (16)의 하한 합에 들어가는 각 $b$에 대해 $-T_b+gamma/64$ 이상인 가장 작은 격자점을 지정한다. 부류가 다르므로 지정이 충돌하지 않는다. 나머지를 임의로 정해 함수를 완성한다. 해당 단계에서 $v=0$으로 둔다. $rho T_b>=T_b$이므로 이 비교들은 모두 통과한다. 이때 기여는 다음 값 이상이다.]
$ (1-o(1))(1+gamma/4)e^(-gamma/64-epsilon)(1-10epsilon)>=1+gamma/8. $
#tr[The witnessing map can depend on the sample because every row and weight was fixed in advance. Take $Delta>2(L+T+3)$ large enough that][모든 행과 가중치를 미리 정했으므로 표본에 따라 조건을 만족하는 함수를 골라도 된다. $Delta>2(L+T+3)$을 충분히 크게 잡아]
$ sum_(k>=0) C'' e^(-(1-beta)(k+1/2)Delta)<gamma/8. $
#tr[At most one level is at distance strictly less than $Delta/2$. More distant lower levels contribute zero, and the upper ones together cost at most $gamma/8$. This proves the first two inequalities of (15) on every sufficiently large fixed compact height range containing all levels.][이 부등식을 만족시킨다. 거리가 $Delta/2$보다 작은 단계는 하나 이하다. 더 멀리 있는 아래 단계는 기여가 0이고 위 단계들은 합쳐서 $gamma/8$ 이하다. 모든 단계를 포함하는 충분히 큰 고정 구간에서 (15)의 앞 두 부등식을 얻는다.]

#sub("6.3   Other heights","6.3   나머지 문턱")
#tr[By (16) we also have $abs(Z_(i b v'))<=X+C_3/X$ on $E$ with a fixed $C_3$. For $u<=y<=X$ set $s=X(X-y)$ and $kappa=1-beta$. By (17) the normalized count is bounded uniformly in $w$ by][식 (16)에 따라 $E$에서 고정 상수 $C_3$에 대해 $abs(Z_(i b v'))<=X+C_3/X$이다. $u<=y<=X$에서 $s=X(X-y)$, $kappa=1-beta$로 둔다. 식 (17)을 쓰면 정규화한 개수는 모든 $w$에서 다음 값 이하다.]
$ C_4 (p_c (X))/(p_c (y)) sum_b ind_{abs(G_b)>=y-kappa X-C_5/X}. $
#tr[Using the two normal tail bounds and boundedness on $[0,1]$, its expectation is at most][정규 꼬리의 두 부등식과 $[0,1]$에서의 유계성을 쓰면 기댓값은 다음 값 이하다.]
$ C_6 (1+y)/(1+(y-kappa X)_+) exp((y^2-X^2+beta^2 X^2-(y-kappa X)_+^2)/2). $
#tr[The perturbation $C_5/X$ changes only the constant. The exponent is $-kappa s$ for $y>=kappa X$ and at most $-kappa s/2$ otherwise, since $(kappa X-y)^2<=kappa X(X-y)$ in the latter case. The prefactor is bounded for $y>=2kappa X$, and $O(1+X)$ below it, where $s>=(1-2kappa)X^2$. Hence the expectation is at most $C_7e^(-kappa s/4)$. On each unit interval of $s$ take the larger count and the larger normalizing factor at opposite endpoints. The ratio of factors is at most $e^2$ by the hazard bound for large $X$. Summing and applying Markov's inequality gives a fixed $C_ast$ beyond all levels and $C_3$ for which failure of the last inequality in (15) costs at most $alpha/2$. This fixes the compact range used above. Now choose $X$ sufficiently large. This proves (15).][$C_5/X$의 변화는 상수에만 영향을 준다. 지수부는 $y>=kappa X$에서 $-kappa s$이고, 나머지에서는 $(kappa X-y)^2<=kappa X(X-y)$이므로 $-kappa s/2$ 이하다. 앞의 계수는 $y>=2kappa X$에서 유계다. 그보다 작을 때는 $O(1+X)$이지만 $s>=(1-2kappa)X^2$이다. 따라서 기댓값은 $C_7 e^(-kappa s/4)$ 이하다. $s$의 각 단위 구간에서 양 끝점 중 개수가 더 큰 쪽과 정규화 계수가 더 큰 쪽을 각각 택한다. 위험률 상한에 따라 큰 $X$에서 두 끝점의 계수 비는 $e^2$ 이하다. 합을 구하고 마르코프 부등식을 쓰면 모든 단계와 $C_3$보다 크고 (15)의 마지막 부등식이 실패할 확률을 $alpha/2$ 이하로 만드는 고정된 $C_ast$가 있다. 이로써 앞서 쓴 구간이 정해진다. 이제 $X$를 충분히 크게 고르면 (15)가 성립한다.]

#sec("7","One population for many nominal levels","여러 명목수준에 같은 모형을 쓰는 하한")
#tr[Apply (15) to (12) with $r=N^(-2)$, $B=N^2$ and $p=5 binom(N,2)$. Then $gamma>=c_0 N^(-6)$ for an absolute $c_0>0$, and $q N^4+q^(2/5)=o(gamma)$. Use one independent auxiliary array per $j$, with $alpha=1/(10J)$, $eta=gamma/(100J)$ and $X=s_j S$. They all share $W$. First fix $q$, hence $N$. Next take $S$ large and finally take the family size $m$ large. The windows $I_(s_j S)$ are then disjoint, ordered and inside $[u,(s_J+1/N)S]$. Their estimates hold simultaneously with probability at least $9/10$ on an event independent of $W$.][식 (12)에 $r=N^(-2)$, $B=N^2$, $p=5 binom(N,2)$를 써서 (15)를 적용한다. 어떤 절대상수 $c_0>0$에 대해 $gamma>=c_0 N^(-6)$이므로 $q N^4+q^(2/5)=o(gamma)$이다. 각 $j$마다 독립인 보조 배열을 하나씩 두고 $alpha=1/(10J)$, $eta=gamma/(100J)$, $X=s_j S$를 쓴다. 모두 $W$를 공유한다. 먼저 $q$를 고정해 $N$을 정한다. 다음으로 $S$를 크게 잡고 마지막으로 검정 수 $m$을 크게 잡는다. 그러면 $I_(s_j S)$들은 순서대로 서로 겹치지 않게 $[u,(s_J+1/N)S]$ 안에 놓인다. $W$와 독립인 확률 $9/10$ 이상의 사건에서 이 구간들에 대한 추정이 모두 성립한다.]

#tr[Use $floor(m omega)$ copies of each alternative row in (17). The total alternative fraction is below $min(delta,1/100)$ for large enough $S$. Assign the rest to true nulls in the proportions of the finite law of $U$, rounding counts down and distributing leftover units with at most one unit of error per type. For every individual null of type $U$ use][식 (17)의 각 대립가설을 $floor(m omega)$개씩 넣는다. $S$를 충분히 크게 정하면 대립가설의 비율은 $min(delta,1/100)$보다 작다. 나머지는 $U$의 유한 분포에 정해진 비율로 참 귀무가설에 배정한다. 유형별 개수를 내림하고 남은 수를 나눠 오차가 각각 1 이하가 되게 한다. 유형 $U$인 각 귀무가설의 점수를 다음과 같이 둔다.]
$ Z=(U^⊤ W)/S+sqrt(1-B_0^2/S^2)Z'. $
#tr[Each $Z'$ is a fresh independent standard normal. The law of $U$ thus specifies fixed proportions only. Uniformly for $w in E$ and $u<=y<=(s_J+1/N)S$ the conditional passing probability averaged over the exact proportions, divided by $p_c (y)$, equals][각 $Z'$는 따로 뽑은 독립 표준정규변수다. $U$의 분포는 미리 정한 유형별 비율에만 쓰인다. $w in E$와 $u<=y<=(s_J+1/N)S$에서 조건부 통과 확률을 정확한 비율로 평균하고 $p_c (y)$로 나누면 균일하게]
#num(19)[$ (1+o_(S arrow.r infinity)(1)) Lambda_(y/S)(w). $]
#tr[Indeed in one tail the normal argument changes from $y$ by $-U^⊤ w / S + y B_0^2/(2 S^2)+O_N (S^(-3))$ uniformly. Integrate the hazard $x+O(1/x)$ over this short interval. The log ratio is $(y/S)U^⊤ w-(y/S)^2 B_0^2/2+o(1)$ uniformly since $y>1$. In the other tail replace $U$ by $-U$, leaving the mixture unchanged by symmetry. By continuity and positivity on the compact domain, $Lambda_(y/S)/Lambda_(s_j)=1+o(1)$ throughout window $j$.][를 얻는다. 한쪽 꼬리에서 정규분포에 대입하는 값은 $y$에서 균일하게 $-(U^⊤ w)/S+y B_0^2/(2 S^2)+O_N (S^(-3))$만큼 변한다. 짧은 구간에서 위험률 $x+O(1/x)$를 적분한다. $y>1$이므로 로그비는 균일하게 $(y/S)U^⊤ w-(y/S)^2 B_0^2/2+o(1)$이다. 반대쪽 꼬리에서는 $U$를 $-U$로 바꿔도 대칭성에 따라 혼합분포가 그대로다. 콤팩트 영역에서 연속이고 양수이므로 $j$번째 구간 전체에서 $Lambda_(y/S)/Lambda_(s_j)=1+o(1)$이다.]

#sub("Uniform counts and choice of rank","모든 문턱에서의 개수와 순위 선택")
#tr[Write $N_0 (y)$ for the null count and $N_"all" (y)$ for the total. Fix $S$ sufficiently large. For all large $m$, with conditional probability at least $9/10$ for every $w in E$, throughout the interval of (19) we have][참 귀무가설의 통과 수를 $N_0 (y)$, 전체 통과 수를 $N_"all" (y)$로 쓴다. $S$를 충분히 크게 고정한다. 큰 $m$에서 모든 $w in E$에 대해 조건부 확률 $9/10$ 이상으로 (19)의 구간 전체에서 다음을 얻는다.]
#num(20)[$ 1/2 Lambda_(y/S)(w) <= (N_0 (y))/(m p_c (y)) <= 2 Lambda_(y/S)(w). $]
#tr[The minimum of $p_c (y)Lambda_(y/S)(w)$ is strictly positive on this fixed domain. Conditional mean proportions are uniformly Lipschitz in $y$ since the private standard deviations exceed $1/2$. Rounding errors vanish uniformly. At each point on a fixed mesh the conditional variance of $(N_0 (y))/m$ is at most $1/m$. Choose the mesh so the conditional means vary by less than one twentieth of the minimum on each cell. Apply Chebyshev's inequality and a union bound at the same tolerance. Monotonicity bounds intermediate counts by their endpoint values. Together with (19) and the null fraction this gives (20). Rounding changes the normalized alternative count by at most $gamma/100$ for sufficiently large $m$, since the lists are finite and $p_c (y)$ is bounded away from zero at this fixed $S$.][고정한 영역에서 $p_c (y)Lambda_(y/S)(w)$의 최솟값은 양수다. 개별 잡음의 표준편차가 $1/2$보다 커서 조건부 평균 비율은 $y$에 대해 균일하게 립시츠 연속이다. 정수로 바꿀 때의 오차는 균일하게 0으로 간다. 각 격자점에서 $(N_0 (y))/m$의 조건부 분산은 $1/m$ 이하다. 각 칸에서 조건부 평균의 변화가 최솟값의 20분의 1보다 작도록 격자를 정한다. 같은 허용오차로 체비쇼프 부등식을 쓰고 예외 확률을 합한다. 통과 수가 단조로우므로 양 끝점으로 사이의 값을 제어한다. (19)와 참 귀무가설의 비율을 함께 쓰면 (20)이 나온다. 고정한 $S$에서 목록이 유한하고 $p_c (y)$의 하한이 양수이므로 큰 $m$에서 정규화한 대립가설 개수의 정수화 오차도 $gamma/100$ 이하다.]

#tr[For a level $v$ in (1), any $y>=u$ with $(v N_"all" (y))/(m p_c (y))>=1$ witnesses a successful rank. The count itself is then feasible. Conversely, if $R>0$ the least such $y$ is $Y=Q^(-1)(v R/(c m))$, since $v<2q$ and the rank is maximal. Thus $N_"all" (Y)=R$ and][식 (1)의 명목수준 $v$에서 $y>=u$이고 $(v N_"all" (y))/(m p_c (y))>=1$이면 이 통과 수 자체가 기각 조건을 만족하는 순위가 된다. 반대로 $R>0$이면 $v<2q$이고 $R$이 최대이므로 조건을 만족하는 가장 작은 $y$는 $Y=Q^(-1)(v R/(c m))$이다. 따라서 $N_"all" (Y)=R$이고]
#num(21)[$ H_BH (v)=v (N_0 (Y))/(m p_c (Y)). $]
#tr[Fix $w in E_j$ on the good auxiliary and null events. Window $j$ has a witness at every level $v$ by (15) after rounding. Write $I_j=I_(s_j S)$. For $u<=y<min I_j$, list $j$ is outside its window and at most one other list is inside its window. At level $q$, (15) therefore bounds the total normalized alternative count by $1-gamma/4+J eta$, also after rounding down. By (12) and (20) the null contribution is at most $2q N^4$. The sum of the two bounds times $1+q^(2/5)$ is still below one. Hence the least feasible height lies between $min I_j$ and the witness in $I_j$, inclusive. Thus every selected score lies in window $j$. By (20), (21) and the window comparison after (19), every proportion is at least $(q Lambda_(s_j)(w))/4$.][보조 배열과 참 귀무가설의 개수 조건이 성립할 때 $w in E_j$를 고정한다. 정수화한 뒤에도 (15)에 따라 모든 명목수준 $v$에서 $j$번째 구간 안에 조건을 만족하는 문턱이 있다. $I_j=I_(s_j S)$로 쓰자. $u<=y<min I_j$이면 $y$는 $j$번째 구간 밖에 있고, 다른 구간 중 많아야 한 곳에 속한다. 따라서 (15)에 따라 $q$로 정규화한 대립가설의 기여는 내림한 뒤에도 $1-gamma/4+J eta$ 이하다. (12)와 (20)에 따라 참인 귀무가설의 기여는 $2q N^4$ 이하다. 두 상한의 합에 $1+q^(2/5)$를 곱해도 1보다 작다. 따라서 조건을 만족하는 가장 작은 점수는 $j$번째 구간의 왼쪽 끝 이상이고, 이 구간 안에서 앞서 찾은 문턱 이하다. 즉 선택한 점수는 모두 $j$번째 구간에 있다. (20), (21)과 (19) 뒤의 구간 비교에 따라 거짓발견비율은 언제나 $(q Lambda_(s_j)(w))/4$ 이상이다.]

#tr[The joint conditional probability of these good events given $W=w in E$ is at least $4/5$. Integrating over the disjoint $E_j$ gives][$W=w in E$에서 두 조건을 동시에 만족할 조건부 확률은 $4/5$ 이상이다. 서로소인 $E_j$에서 적분하면]
$ Exp inf_v H_BH (v)>=q/5 sum_j P_(s_j)(E_j)>=q J/10, quad J/D arrow.r 1/(160K). $
#tr[The infimum is measurable since the proportions change only at finitely many rank comparisons.][비율이 변하는 순위 비교가 유한 개뿐이므로 하한값은 가측이다.]

#sub("Positive definite matrices","양의 정부호 행렬")
#tr[At fixed $m$ replace every centered score by $sqrt(1-tau^2)$ times itself plus $tau$ times a fresh independent standard normal. As $tau$ decreases to zero, almost surely all endpoint rank comparisons are eventually unchanged, since no original p-value lies at a fixed endpoint cutoff. At intermediate levels the rejection sets are nested between the endpoint sets. Consequently on each successful sample the selected thresholds remain between the original endpoint thresholds, inside the same window.][고정된 $m$에서 중심화한 각 점수에 $sqrt(1-tau^2)$를 곱하고 독립 표준정규변수에 $tau$를 곱해 더한다. 원래 p값이 고정된 끝점의 기각 기준과 같을 확률은 0이다. 따라서 $tau$를 0으로 보내면 거의 확실히 양 끝 명목수준의 모든 순위 비교가 결국 그대로 유지된다. 중간 명목수준의 기각집합은 양 끝의 기각집합 사이에 포함된다. 그러므로 위 조건이 성립한 표본에서는 선택한 문턱이 원래 양 끝 문턱 사이의 같은 구간 안에 남는다.]

#tr[The original null scores, or their absolute values in two tails, are almost surely distinct by the private noises. As the maximum perturbation goes to zero the uniform change in their count is eventually at most one. Take $m$ in (20) large enough that the normalized error is at most one eighth of the minimum likelihood. The integrated lower bound then persists up to a fixed factor by the lower limit inequality for nonnegative random variables. This proves (1).][원래 참 귀무가설의 점수 또는 양측에서 그 절댓값은 개별 잡음 때문에 거의 확실히 모두 다르다. 최대 변화가 0으로 가면 어느 문턱에서든 개수 차이가 결국 1 이하가 된다. 정규화한 오차가 최소 우도의 8분의 1 이하가 되도록 (20)의 $m$을 크게 정한다. 음이 아닌 확률변수의 하극한 부등식을 쓰면 적분한 하한이 고정된 상수 배까지 유지된다. 이로써 (1)을 얻는다.]

#sec("8","Lower bounds for the Storey excess","Storey 방식에서 기준값을 넘는 폭의 하한")
#tr[Let $K_lambda=4/(1-lambda)$. Take a group of $b>=2$ tests and an independent main group of $M=ceil(K_lambda b/q)$ copies of a centered normal, with common p-value $P$. When $P<=lambda$, the denominator of (2) is at most $1+b$ and $(q(1-lambda)M)/(1+b)>=lambda$. All $M$ main tests pass. If the small group contains $s$ false nulls then $H>=1-s/M$.][$K_lambda=4/(1-lambda)$로 둔다. 작은 집단에 검정 $b>=2$개를 놓는다. 이와 독립인 큰 집단에는 하나의 중심화한 정규변수를 $M=ceil(K_lambda b/q)$개 복제하고 공통 p값을 $P$로 쓴다. $P<=lambda$일 때 (2)의 분모는 $1+b$ 이하이고 $(q(1-lambda)M)/(1+b)>=lambda$이다. 큰 집단의 $M$개가 모두 통과한다. 작은 집단에 거짓 귀무가설이 $s$개라면 $H>=1-s/M$이다.]

#tr[When $P>lambda$ no main test can pass. For small $q$ the cap is inactive through rank $b$. Thus (2) becomes ordinary BH in the small group at a random level $v$ satisfying][$P>lambda$이면 큰 집단은 하나도 통과하지 못한다. 작은 $q$에서는 순위 $b$까지 기각 기준이 상한에 닿지 않는다. 따라서 (2)는 작은 집단에서 관측값으로 정해지는 명목수준 $v$로 일반 BH를 적용한 것과 같다. 이때 $v$는 다음을 만족한다.]
#num(22)[$
 r=(q^2 (1-lambda))/(K_lambda+2q)&<=(q(1-lambda)b)/(1+M+b)<=v \
 &<=(q(1-lambda)b)/(1+M)<=(q^2 (1-lambda))/K_lambda<=r(1+r^(2/5)).
$]
#tr[The first inequality uses $b>=2$ and the last holds for small $q$. No independence between the random level and the small group is needed. Choose the latter by (1) at level $r$, with false fraction at most $q^3$. Then][첫 부등식에 $b>=2$를 썼고 마지막 부등식은 작은 $q$에서 성립한다. 명목수준과 작은 집단 사이의 독립성은 필요 없다. 작은 집단은 (1)에서 명목수준 $r$로 고르고 거짓 귀무가설의 비율을 $q^3$ 이하로 잡는다. 그러면]
$ Exp H>=lambda(1-q^3 b/M)+(1-lambda)c_ast r log(1/r)>=lambda+c_lambda q^2 log(1/q) $
#tr[for some $c_lambda>0$ and all sufficiently small $q$. We choose $b$ before the main group, as allowed by (22). Under the global null take $b$ copies of a single centered normal independent of the main group. Their common p-value being at most $r$ suffices for rejection when $P>lambda$, giving $Exp H>=lambda+(1-lambda)r$.][가 어떤 $c_lambda>0$와 충분히 작은 모든 $q$에서 성립한다. (22)에 따라 큰 집단을 구성하기 전에 $b$를 정해도 된다. 귀무가설이 모두 참일 때는 큰 집단과 독립인 중심화한 정규변수를 $b$개 복제한다. $P>lambda$에서 이들의 공통 p값이 $r$ 이하이면 기각하므로 $Exp H>=lambda+(1-lambda)r$이다.]

#tr[For (2) perturb the scores as in Section 7. At fixed size there are finitely many possible deterministic cutoffs including $lambda$. By continuity of individual marginals every comparison is almost surely eventually unchanged. Bounded convergence permits a loss below $q^3$ while making the matrix positive definite. This completes the proof of Theorem 2.][식 (2)에서도 7절과 같이 점수에 잡음을 더한다. 검정 수를 고정하면 $lambda$를 포함해 가능한 기각 기준이 유한 개뿐이다. 각 주변분포가 연속이므로 거의 확실히 모든 비교가 결국 그대로 유지된다. 유계수렴에 따라 거짓발견률 손실을 $q^3$ 미만으로 제한하면서 행렬을 양의 정부호로 만들 수 있다. 이로써 정리 2를 증명했다.]

#pagebreak(weak:true)
#sec("9","Scope and verification","적용 범위와 검증")
#sub("A finite check under the global null","모든 귀무가설이 참인 유한 예시")
#tr[In Section 8 take $lambda=1/2$ and two independent groups, each with a common uniform p-value. For any positive sizes $M,b$ with $q M>=1+b$ and $q b<1+M$, the false discovery rate is exactly][8절에서 $lambda=1/2$로 두고 각 집단의 p값을 하나의 균등확률변수로 둔다. 두 집단은 서로 독립이다. 크기 $M,b$가 양의 정수이고 $q M>=1+b$, $q b<1+M$이면 거짓발견률을 다음 식으로 정확히 구할 수 있다.]
$ 1/2 + (q b)/(4(1+M)). $
#tr[When the main p-value is at most $1/2$, that group passes even if all $b$ other p-values exceed the cap. Otherwise, only the other group can pass. It does so exactly when its p-value is at most $(q b)/(2(1+M))$. This verifies the formula and shows the role of the denominator in (22). For $M+b=1000$, the choices $(q,b)=(0.05,46)$ and $(0.1,90)$ give about $0.500602$ and $0.502470$, respectively. Each calculation gives a lower bound on the supremum.][큰 집단의 p값이 $1/2$ 이하면 나머지 $b$개의 p값이 모두 상한을 넘어도 큰 집단은 통과한다. 큰 집단의 p값이 $1/2$보다 크면 작은 집단만 통과할 수 있다. 이때 작은 집단의 p값이 $(q b)/(2(1+M))$ 이하여야 하고 그 역도 성립한다. 이 계산에서 식 (22)의 분모가 하는 일을 볼 수 있다. 전체가 $M+b=1000$개일 때 $(q,b)=(0.05,46)$이면 약 $0.500602$, $(0.1,90)$이면 약 $0.502470$이다. 두 숫자는 각 예의 계산값이며 상한값 $S_lambda^0 (q)$의 하한이다.]

#sub("Limits and review","한계와 검토")
#tr[The result concerns rule (2), with fixed $lambda$, the plus-one correction and the cap. The construction uses finite but potentially enormous populations. It gives no accurate numerical estimate of the supremum at a fixed nominal level. For the ordinary rule, (4) and (5) are finite bounds. All arguments required for the orders are given above. No numerical computation or result from a preprint is an assumption.][결론은 $lambda$를 고정하고 1을 더해 추정하며 기각 기준의 상한을 둔 식 (2)에 관한 것이다. 구성에 쓰는 검정 수는 유한하지만 매우 클 수 있다. 이 구성으로 특정 명목수준에서 상한값이 얼마인지 정확히 추정할 수는 없다. 일반 BH의 (4)와 (5)는 유한 표본에도 적용된다. 차수에 필요한 논증은 모두 위에 제시했다. 수치 계산이나 심사 전 원고의 결과를 가정하지 않는다.]

#tr[OpenAI GPT-6 in Codex developed the proof. HyeongJun Yeo set the direction and ran the AI. Two fresh Codex readers separately examined only the English statements and proof. Both identified the same closed-set exhaustion error, corrected in Section 2. They checked the bounds and constructions, without assessing priority or verifying the Korean text. A further Codex reader (GPT-6.3 Astra) audited both language editions. Claude made the changes it asked for. The main one is the range of scores in the argument after (21), and the debt to \[5\] is now stated in full. No formal proof. Human expert review is pending.][여형준이 연구 방향을 정하고 AI를 실행했다. 증명은 Codex에서 실행한 OpenAI GPT-6가 구성했다. 두 Codex 검토자가 영문 명제와 증명만 따로 읽었다. 두 검토자가 지적한 닫힌집합 근사 오류를 2절에서 고쳤다. 상한과 하한 구성을 검토했으며 선후 관계나 한국어판은 검증하지 않았다. 이후 다른 Codex 검토자(GPT-6.3 Astra)가 한국어판과 영문판을 함께 검토했다. 그 지적에 따라 Claude가 원고를 고쳤다. 주된 수정은 (21) 뒤에서 점수의 범위를 바로잡은 것이고, \[5\]에서 가져온 방법도 모두 밝혔다. 형식 증명과 사람 전문가 검토는 아직 없다.]

#include "references.typ"

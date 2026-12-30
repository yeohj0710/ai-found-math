#let ko = sys.inputs.at("lang", default: "en") == "ko"
#let tr(en, kr) = if ko {kr} else {en}
#let title = tr("Finite Gaussian BH bounds at nominal levels 0.05 and 0.10", "가우스 BH 절차의 거짓발견률 범위")
#let short = tr("Finite Gaussian BH bounds", "가우스 BH 절차의 거짓발견률 범위")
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

#let hdr = tr[Finite Gaussian BH bounds at \ nominal levels 0.05 and 0.10][가우스 BH 절차의 거짓발견률 범위 \ 목표치 5%와 10%, 검정 수 1천, 1만, 10만, 100만 개]
#block[
  #set par(justify: false, leading: .48em)
  #text(size: 9.6pt, weight: tr(700,600), fill: mark)[#tr[Multiple testing][다중 검정]]
  #v(4pt)
  #text(font: headingface, size: tr(22pt,19pt), weight: 700)[#hdr]
  #v(6pt)
  #text(weight: tr(700,600))[#author]#h(.8em)#text(fill: shade, size: 9.6pt)[College of Pharmacy, Yonsei University]
]
#panel[
 #tr[At a nominal level of 5% and one million tests, explicit Gaussian models have false discovery rates above 5.68% in right-sided testing and 5.32% in two-sided testing. We give lower and upper enclosures of the worst case at two levels and four sizes. The upper bounds permit arbitrary alternative p-values. The interval widths reflect the gap between the construction and the bound.][검정 100만 개에 목표치 5%로 BH 절차를 적용하면 거짓발견률이 오른쪽 단측에서 5.68%, 양측에서 5.32%를 넘는 가우스 모형이 있다. 두 목표치와 네 가지 검정 수에서 최악값의 하한과 상한을 구한다. 상한은 대립가설이 참인 검정의 p값에 어떤 분포도 허용한다. 상한과 하한은 아직 차이가 크다.]
]
#sec("1","Model and bounds","모형과 거짓발견률 범위")
#tr[Write $phi$ for the standard normal density, $Q(x)=integral_x^infinity phi(v) dif v$ and $h=phi/Q$. Let $m$ jointly Gaussian scores have variances one, arbitrary means and arbitrary correlations. In right-sided testing ($c=1$) use $Q(Z)$ and count $mu<=0$ as a true null. In two-sided testing ($c=2$) use $2Q(abs(Z))$ and count $mu=0$ as a true null. Use one convention throughout a family.][표준정규밀도를 $phi$, 오른쪽 꼬리확률을 $Q(x)=integral_x^infinity phi(v) dif v$로 쓰고 $h=phi/Q$로 둔다. 검정통계량 $m$개는 결합정규분포를 따르며 분산은 1이다. 평균과 상관관계는 임의로 정할 수 있다. 오른쪽 단측 검정($c=1$)은 p값을 $Q(Z)$로 정하며 $mu<=0$이면 귀무가설이 참이다. 양측 검정($c=2$)은 $2Q(abs(Z))$를 쓰며 $mu=0$이면 귀무가설이 참이다. 한 집단 안에서는 한 방식만 쓴다.]

#tr[At $q=1/d$ the Benjamini-Hochberg (BH) rule \[1\] takes the largest rank $k$ with $p_((k))<=q k/m$. Reject all p-values at most the resulting cutoff, or none if there is no such rank. The number $R$ rejected is exactly $k$ at a successful maximum, even with ties. With $V$ the number of rejected true nulls, the false discovery rate is $FDR=Exp[V/max(1,R)]$.][목표치 $q=1/d$에서 Benjamini-Hochberg(BH) 절차 \[1\]는 $p_((k))<=q k/m$인 가장 큰 순위 $k$를 구한다. p값이 이때의 기준값 이하인 귀무가설을 모두 기각한다. 해당 순위가 없으면 하나도 기각하지 않는다. 최대 순위가 있으면 동점이 있어도 기각 수 $R$은 정확히 $k$다. 기각한 참귀무가설의 수를 $V$라고 하면 거짓발견률은 $FDR=Exp[V/max(1,R)]$이다.]

#lead[Theorem][정리]
#tr[In each row of Table 1 the supremum satisfies][표 1의 각 행에서 거짓발견률의 최악값은 다음 범위에 있다.]
$ (q A)/10^7 <= sup FDR <= B/10^6. $
#tr[The lower bound holds at the indicated size, even for the supremum over positive definite correlations. The upper bound holds also at any smaller size and requires joint Gaussianity only for the true nulls. It permits arbitrary p-values in $[0,1]$ on other labels. Neither endpoint is claimed optimal.][하한은 표에 적힌 검정 수에 적용되며 상관행렬을 양의 정부호로 제한해도 성립한다. 상한은 검정 수가 더 적어도 적용된다. 귀무가설이 참인 검정들만 결합정규분포를 따르면 된다. 그 밖의 p값은 $[0,1]$에서 임의로 택해도 된다. 어느 쪽도 최적이라고 주장하지 않는다.]

#sub("Background","선행 연구")
#tr[Dobriban \[2\] exhibited failure under two-sided Gaussian dependence. Meng \[3\] certified finite examples with a common factor, some with several identical signals. Our lower model has the same structure. What we add are explicit enclosures at the stated sizes. Lei \[4\] studied unrestricted inflation. The upper proof bounds a null count maximum related to the FDR-linking method of Su \[5\]. We derive the inequalities here.][Dobriban \[2\]은 상관이 있는 양측 가우스 검정에서 목표치를 넘는 예를 보였다. Meng \[3\]은 공통 요인이 있는 유한 모형에서 반례를 검증했고, 그중에는 똑같은 신호가 여럿인 예도 있다. 이 논문의 하한 모형도 같은 구조다. 새로 더한 것은 표에 적은 검정 수에서 직접 계산한 상한과 하한이다. Lei \[4\]는 검정 수에 제한이 없을 때의 증가 폭을 연구했다. 상한에서는 Su \[5\]의 거짓발견률 연결법과 관련된 참귀무가설 통과 수의 최댓값을 다룬다. 필요한 부등식은 본문에서 모두 증명한다.]

#pagebreak(weak:true)
#sub("Table 1. Integer enclosures and model parameters","표 1. 정수로 나타낸 범위와 모형의 모수")
#tr[In Section 3, $b$ is the number of false nulls, $u/100$ a loading and $v/1000$ the nonzero mean. The last two columns have different scales.][3절의 모형에서 $b$는 거짓 귀무가설의 수, $u/100$은 공통 요인에 곱하는 계수, $v/1000$은 0이 아닌 평균이다. 마지막 두 열의 단위가 다르다.]
#align(center)[
 #set text(size: 9.5pt)
 #let rows = (("1000","1","20","25","28","4061","10424069","305916"),
("1000","1","10","25","23","3544","10255448","551908"),
("1000","2","20","14","30","4621","10096544","283127"),
("1000","2","10","8","23","4420","10029290","500380"),
("10000","1","20","350","28","3969","10785458","323896"),
("10000","1","10","200","20","3627","10565729","588467"),
("10000","2","20","140","30","4638","10302685","297905"),
("10000","2","10","100","25","4388","10193110","531371"),
("100000","1","20","2500","25","4073","11110359","339040"),
("100000","1","10","2000","20","3628","10823275","618520"),
("100000","2","20","1400","28","4639","10499588","310749"),
("100000","2","10","1000","25","4540","10343336","557804"),
("1000000","1","20","25000","25","4073","11366056","351980"),
("1000000","1","10","20000","20","3628","11040409","643905"),
("1000000","2","20","14000","28","4790","10651664","322136"),
("1000000","2","10","14000","25","4445","10481315","580866"))
 #table(columns: (auto,auto,auto,auto,auto,auto,auto,auto), inset:(x:9pt,y:3.7pt),align:right,stroke:none,fill:(x,y)=>if y==0 {rgb("#e7f1ef")} else if calc.rem(y - 1,8) < 4 {rgb("#f3f6f6")},
 table.hline(stroke:.65pt + mark),
 [$m$],[$c$],[$d$],[$b$],[$u$],[$v$],[$A$],[$B$],
 table.hline(stroke:.3pt + shade),
 ..rows.flatten(), table.hline(stroke:.65pt + mark))
]
#tr[The numerical proof uses the accompanying files normal.py, lower.py, upper.py, check.py and bounds.csv. The calculations use integer enclosures throughout. No simulation or floating point probability functions enter them.][수치 증명에는 함께 제공하는 normal.py, lower.py, upper.py, check.py와 bounds.csv를 썼다. 모든 범위는 정수로 계산했다. 모의실험과 부동소수점 확률 함수는 쓰지 않았다.]

#sec("2","An integral upper bound","적분을 이용한 상한")
#tr[Set $t_1=q/c, t_0=t_1/m, H=1/q, a=2, L=5/4, D=L/(L-1)=5$. Define][$t_1=q/c, t_0=t_1/m, H=1/q, a=2, L=5/4, D=L/(L-1)=5$로 놓고 다음과 같이 정의한다.]
$ psi(v)=min(1,D(1/v-1/L)_+), quad v>0, quad C=integral_0^infinity psi(v) dif v=D log L. $
#tr[Let $n>0$ be the number of true nulls, the zero case being trivial. Factor their centered Gaussian scores into scalar products with a standard Gaussian $W$. Take unit rows $u_i$ from this factorization in one tail and both signs of each row in two tails. Each of the $c n$ rows has weight $w_i=1/(c n)$. Write][참귀무가설의 수를 $n>0$으로 둔다. 0개면 자명하다. 이 검정통계량에서 평균을 빼고 표준정규벡터 $W$와 단위벡터의 내적으로 쓴다. 단측에서는 이 단위벡터들을 $u_i$로 잡고 양측에서는 각 벡터의 두 부호를 모두 쓴다. $c n$개 각각에 가중치 $w_i=1/(c n)$을 준다.]
$ X_i=u_i^⊤ W, quad P_i=Q(X_i), quad F(t)=sum_i w_i psi(P_i/t), $
$ g(t)=(F(t))/t, quad M(t)=max_(t<=s<=t_1) g(s). $
#tr[At a positive rank take $t=(q R)/(c m)$. Each rejected true null supplies a signed pass $P_i<=t$, also when a one-sided mean is negative. Thus][기각 수가 양수면 $t=(q R)/(c m)$으로 둔다. 기각한 참귀무가설마다 $P_i<=t$인 부호가 하나씩 있다. 단측에서 평균이 음수여도 성립한다. 따라서]
#num(1)[$ FDR<=q Exp min(H,M(t_0)). $]
#tr[At a smaller size the needed interval is contained in the one used here.][검정 수가 더 적으면 필요한 구간은 이 구간에 포함된다.]

#sub("2.1   The backward maximum","2.1   남은 구간의 최댓값")
#tr[Set $B_t=min(H,max(a,M(t)))$ and $A_t=log(B_t/a)$. For every realization these functions of $t$ are Lipschitz on the closed interval. Almost everywhere $B'_t!=0$ requires $B_t=g(t)$, since $M(t)>g(t)$ makes the maximum locally constant. Thus][$B_t=min(H,max(a,M(t)))$, $A_t=log(B_t/a)$로 둔다. 각 표본에서 이들은 닫힌 구간 위의 립시츠 함수다. $M(t)>g(t)$이면 최댓값은 그 주변에서 일정하다. 따라서 거의 모든 점에서 $B'_t!=0$이면 $B_t=g(t)$이다. 부분적분하면]
$ B_(t_0) &= B_(t_1)-integral_(t_0)^(t_1)g(t) dif A_t \
 &=B_(t_1)-g(t_1) A_(t_1)+g(t_0) A_(t_0)+integral_(t_0)^(t_1) A_t g'(t) dif t. $
#tr[The first two terms on the last line sum to at most $a$, by $v log(v/a)>=v-a$ for $v>=a$. Uniform marginals give $Exp g(t_0)<=C$. Define][를 얻는다. $v>=a$에서 $v log(v/a)>=v-a$이므로 마지막 줄의 앞 두 항의 합은 $a$ 이하다. 주변분포가 균등하므로 $Exp g(t_0)<=C$이다. 다음 벡터와 연산자를 정의한다.]
$ U_t=sum_i w_i (psi(P_i/t))/(h(X_i)) u_i, quad delta U=W^⊤ U-op("div") U. $
#tr[Since $(1/h)'(x)=x/h(x)-1$, the divergence identity for one unweighted term gives $psi(v)+v psi'(v)$ at $v=P_i/t$. Thus $g'(t)=-(delta U_t)/t^2$. Integration by parts against Gaussian density gives][가중치를 뺀 각 항에 $delta$를 적용한다. $(1/h)'(x)=x/h(x)-1$이므로 $v=P_i/t$에서 $psi(v)+v psi'(v)$를 얻는다. 따라서 $g'(t)=-(delta U_t)/t^2$이다. 가우스 밀도에 대해 부분적분하면]
#num(2)[$ Exp min(H,M(t_0))<=a+C log(H/a)-integral_(t_0)^(t_1) Exp[U_t^⊤ nabla A_t] (dif t)/t^2. $]
#tr[Each term of $U_t$ vanishes below $z=Q^(-1)(L t_1)>1$ in its own coordinate and is bounded with bounded piecewise derivatives. For fixed endpoints the Lipschitz bounds for $g(s)$ in $W$ are uniform over $s$ since $phi$ is bounded and $s>=t_0>0$. Taking maxima, clipping and applying the logarithm preserve a uniform bound. Hence absolute continuity on coordinate lines and integrable bounds suffice for the integration. The piecewise derivatives in time are integrably bounded as well.][를 얻는다. $U_t$의 각 항은 해당 좌표가 $z=Q^(-1)(L t_1)>1$보다 작을 때 사라진다. 함수와 구간별 미분계수는 유계다. 구간을 고정하면 $phi$가 유계이고 $s>=t_0>0$이므로 $g(s)$의 $W$에 대한 립시츠 상수에 $s$와 무관한 상한이 있다. 최댓값을 취하고 범위를 제한하고 로그를 취해도 마찬가지다. 따라서 각 좌표선에서의 절대연속성과 적분 가능한 상한으로 부분적분을 정당화할 수 있다. 시간에 대한 구간별 미분계수에도 적분 가능한 상한이 있다.]

#sub("2.2   The maximizing threshold","2.2   최댓값을 주는 문턱")
#tr[At almost every $W$ for each fixed $t$, the gradient vanishes or has a representation at a maximizer $s in [t,t_1]$ of the form][$t$를 고정하면 거의 모든 $W$에서 기울기가 0이거나, 최댓값을 주는 $s in [t,t_1]$에서 다음과 같이 쓸 수 있다.]
#num(3)[$ nabla A_t=sum_j alpha_j h(X_j) u_j, quad
 0<=alpha_j<=(D w_j)/(a P_j) ind_{s<=P_j<=L s}. $]
#tr[For $s<t_1$ we may take $sum_j alpha_j<=1$. Indeed $F(s)$ is piecewise linear in $s$. Thus $g$ has a maximizer at an endpoint or a breakpoint. In the interior, entries at $s=P_j/L$ give upward slope jumps and exits at $s=P_j$ give downward jumps. Apart from null sets an entry and exit never coincide, and simultaneous exits come from identical rows. This follows from the bivariate normal density for nonparallel rows, from $Q(-x)=1-Q(x)$ for opposite rows and continuity of the marginals. At any fixed endpoint, exact breakpoints have probability zero.][$s<t_1$이면 $sum_j alpha_j<=1$로 잡을 수 있다. $F(s)$가 $s$에 대해 구간별 선형이므로 $g$는 끝점이나 꺾이는 점에서 최댓값을 갖는다. 내부에서 $s=P_j/L$일 때는 기울기가 뛰어오르고 $s=P_j$일 때는 떨어진다. 이를 각각 진입점과 이탈점이라 하자. 확률이 0인 경우를 빼면 진입점과 이탈점이 겹치지 않고 같은 벡터에서만 이탈점이 겹친다. 평행하지 않은 두 벡터에는 이변량 정규밀도를, 반대 벡터에는 $Q(-x)=1-Q(x)$를 쓰면 주변분포의 연속성에 따라 결론이 나온다. 고정된 끝점에서 꺾일 확률은 0이다.]

#tr[Grouping identical rows, away from those coincidences the maximum is locally the maximum of finitely many smooth candidates. Their partial derivatives agree almost everywhere on any tie set by absolute continuity on coordinate lines. The same reasoning applies to clipping. Thus it suffices to consider an active maximizer with $g(s)>=a$.][같은 벡터를 묶고 앞서 제외한 경우를 빼면, 각 점 주변에서 유한 개의 매끄러운 후보 중 최댓값을 구하면 된다. 좌표선에서 절대연속이므로 후보의 값이 같은 집합에서는 거의 모든 점에서 편미분도 같다. 범위를 제한할 때도 같은 논리가 적용된다. 따라서 $g(s)>=a$를 만족하는 최댓값에서 기울기를 구하면 충분하다.]

#tr[At a fixed endpoint put $alpha_j=(D w_j)/(P_j g(s))$ for $s<P_j<L s$ and zero otherwise. These are the gradient coefficients and sum to $(F'(s))/(g(s))$, at most one at a maximizing left endpoint when $t<t_1$. At an interior exit take the same coefficients on the strictly active rows, using the right derivative of $F$. Their sum is at most one. Differentiating $g(P_j)$ adds the remaining coefficient $1-(F'(s+))/(g(s))$ on the exiting direction, since $nabla log P_j=-h(X_j)u_j$. It is nonnegative and at most the sum of $(D w_j)/(s g(s))$ over exiting rows, by the nonnegative left derivative of $g$. Split it proportionally among them. This proves (3) and the sum bound.][고정된 끝점에서는 $s<P_j<L s$이면 $alpha_j=(D w_j)/(P_j g(s))$, 아니면 0으로 둔다. 이들이 기울기의 계수이고 합은 $(F'(s))/(g(s))$이다. $t<t_1$이고 왼쪽 끝점에서 최댓값이면 이 합이 1 이하다. 내부 이탈점에서는 $F$의 오른쪽 미분을 써서 위의 열린 구간에 든 항에 같은 계수를 준다. 이 합도 1 이하다. $nabla log P_j=-h(X_j)u_j$이므로 $g(P_j)$를 미분하면 이탈하는 방향에 나머지 계수 $1-(F'(s+))/(g(s))$가 더해진다. 이 값은 음이 아니다. $g$의 왼쪽 미분이 음이 아니므로 이탈하는 행들의 $(D w_j)/(s g(s))$ 합을 넘지 않는다. 그 비율대로 나누면 (3)과 계수 합의 상한을 얻는다.]

#sub("2.3   Negative correlations","2.3   음의 상관관계")
#tr[Put $k=Q^(-1)(t_1)$, $X=Q^(-1)(t_0)$. Use $b_1 (x)=0.32$ and $b_2 (x)=0.06x$ for $x>=z$. Set][$k=Q^(-1)(t_1)$과 $X=Q^(-1)(t_0)$를 쓰고 $x>=z$에서 $b_1 (x)=0.32$, $b_2 (x)=0.06x$로 둔다. 다음 상한을 쓴다.]
$ w(x)=min{C-min(1,(Q(x))/t_1),(Q(x))/t_0}. $
#tr[The integral of $(Q(x)psi((Q(x))/t))/t^2$ over $[t_0,t_1]$ equals that of $psi$ from $(Q(x))/t_1$ to $(Q(x))/t_0$. It vanishes for $x<z$ and is at most $w(x)$ otherwise.][$(Q(x)psi((Q(x))/t))/t^2$을 $[t_0,t_1]$에서 적분한 값은 $psi$를 $(Q(x))/t_1$부터 $(Q(x))/t_0$까지 적분한 값이다. $x<z$이면 0이고 나머지 경우에는 $w(x)$ 이하다.]

#tr[In a term of $-U_t^⊤ nabla A_t$ fix the first row with $X_i=x>=z$. Only $u_i^⊤ u_j=-r<0$ can cost anything. For $s<t_1$, bound the weighted sum of $r h(X_j)$ by $b_c (x)$ plus the sum of the weighted excesses above it, using (3) and its sum bound. At $s=t_1$ retain the full value for each second row, which has $X_j<=k$. In either case such rows with $y=X_j$ satisfy][$-U_t^⊤ nabla A_t$의 각 항에서 $X_i=x>=z$인 첫 행을 고정한다. $u_i^⊤ u_j=-r<0$일 때만 양의 기여가 생긴다. $s<t_1$일 때는 (3)과 계수 합의 상한에 따라 $r h(X_j)$의 가중합은 $b_c (x)$에 그 값보다 큰 부분의 가중합을 더한 값 이하다. $s=t_1$이면 두 번째 행의 값을 전부 센다. 이때 $X_j<=k$이다. 두 경우 모두 해당 행의 $y=X_j$는 다음 조건을 만족한다.]
$ z<=y<=X, quad Q(x)<=L Q(y). $
#tr[The last inequality follows from $P_i<=L t<=L s<=L P_j$. A pair with $r=1$ never contributes, as $x,y>0$. For $0<r<1$ the ratio of the joint density to $phi(x)phi(y)$ is at most][마지막 부등식은 $P_i<=L t<=L s<=L P_j$에서 나온다. $x,y>0$이므로 $r=1$인 쌍은 기여하지 않는다. $0<r<1$이면 결합밀도를 $phi(x)phi(y)$로 나눈 값은 다음 값 이하다.]
$ T_r (x,y)=exp(-(2r x y+r^2 (x^2+y^2-1))/(2(1-r^2))). $
#tr[This uses $-log(1-r^2)<=r^2/(1-r^2)$. The bound decreases in each variable for $x,y>=1$. Integrate the factor $(phi(x))/(h(x))=Q(x)$ in $t$ as above, while $(phi(y))/P_j=h(y)$. Set][여기서 $-log(1-r^2)<=r^2/(1-r^2)$를 썼다. $x,y>=1$일 때 이 상한은 각 변수가 커지면 감소한다. 위와 같이 $(phi(x))/(h(x))=Q(x)$에 해당하는 항을 $t$에 대해 적분한다. $(phi(y))/P_j=h(y)$이다. 다음과 같이 둔다.]
$ cal(Y)(x)={y:z<=y<=X, Q(x)<=L Q(y)}, $
$ I(r)=integral_z^infinity w(x) integral_(cal(Y)(x)) T_r (x,y) h(y)
 [r h(y)-ind_{y>k} b_c (x)]_+ dif y dif x. $
#tr[Equations (1) to (3) give the following estimate.][식 (1)부터 (3)까지를 쓰면 다음 상한을 얻는다.]
#num(4)[$ FDR<=q[a+C log(H/a)+integral_z^infinity w(x)b_c (x) dif x+D/a sup_(0<r<1) kappa_c (r) I(r)], $]
$ kappa_1 (r)=1/(1+r), quad kappa_2 (r)=1/2. $
#tr[In one tail $sum_(i,j) w_i w_j (1-u_i^⊤ u_j)=1-norm(sum_i w_i u_i)^2<=1$, and a negative pair has factor $1+r$. In two tails negative pairs have mass at most $1/2$ by sign symmetry.][단측에서는 $sum_(i,j) w_i w_j (1-u_i^⊤ u_j)=1-norm(sum_i w_i u_i)^2<=1$이며 음의 상관을 갖는 쌍에는 $1+r$이 곱해진다. 양측에서는 부호 대칭성에 따라 음의 상관을 갖는 쌍의 가중치 합이 $1/2$ 이하다.]

#sec("3","A Gaussian family for the lower bounds","하한을 만드는 가우스 모형")
#tr[Use independent standard normals $Y,E_1,...,E_n$, with $n=m-b$. Set $rho=u/100$, $sigma=sqrt(1-rho^2)$ and $mu=v/1000$. The true scores are $rho Y+sigma E_i$ and each of the $b$ alternatives is $mu-Y$. These scores have variance one. Conditional on $Y=y$, write][$n=m-b$로 두고 독립 표준정규변수 $Y,E_1,...,E_n$을 쓴다. $rho=u/100$, $sigma=sqrt(1-rho^2)$, $mu=v/1000$으로 둔다. 참귀무가설에 해당하는 통계량은 $rho Y+sigma E_i$이고 나머지 $b$개는 모두 $mu-Y$이다. 모두 분산은 1이다. $Y=y$라는 조건에서 다음과 같이 쓴다.]
$ z_k=Q^(-1)(k/(d m c)), quad r_y (k)=(d m f_y (k))/k, $
$ f_y (k)=Q((z_k-rho y)/sigma)+(c-1)Q((z_k+rho y)/sigma). $
#tr[Replace the first true p-value by zero and write $K$ for the BH rank after replacement. Conditioning also on all other p-values, that label is originally rejected exactly when its original p-value is at most $q K/m$, and then $R=K$. Indeed the replacement can only raise the rank. An originally rejected label cannot make a higher rank successful by the replacement. Conversely at the stated cutoff the original sample already attains rank $K$. The remaining noise $E_1$ is independent. Thus][첫 참귀무가설의 p값을 0으로 바꾼 뒤 BH 순위를 $K$로 둔다. 다른 p값도 모두 고정하자. 원래 표본에서 이 가설을 기각할 필요충분조건은 그 p값이 $q K/m$ 이하인 것이다. 그때 $R=K$이다. p값을 0으로 바꾸면 순위는 낮아지지 않는다. 원래 기각한 가설의 p값을 바꿔도 더 큰 순위를 새로 만족시키지 못한다. 역으로 원래 p값이 위 기준을 충족하면 원래 표본도 순위 $K$를 충족한다. 남은 잡음 $E_1$이 독립이므로]
#num(5)[$ FDR/q=n/m Exp[r_Y (K)]. $]

#tr[For each fixed $y$, $r_y$ is unimodal, allowing monotonicity. Divide the conditional density of the score in one tail, or of its absolute value in two tails, by the corresponding null density. On $x>0$ the quotient is a constant times][$y$를 고정하면 $r_y$는 단봉함수다. 단조인 경우도 포함한다. 단측에서는 통계량의 조건부 밀도를, 양측에서는 그 절댓값의 조건부 밀도를 해당 귀무가설 아래의 밀도로 나눈다. $x>0$에서 몫은 다음 함수의 상수배다.]
$ e^(-(rho^2 x^2)/(2 sigma^2)) cases(
   e^((rho y x)/sigma^2) & quad c=1,
   cosh((rho y x)/sigma^2) & quad c=2
 ). $
#tr[The logarithmic derivative decreases in one tail. In two tails divide the derivative of the logarithm by $x$ and use that $(tanh v)/v$ decreases on $v>0$ by concavity of $tanh$. When $y=0$ the divided derivative is $-rho^2/sigma^2$. The quotient is thus nondecreasing and then nonincreasing, allowing an empty first part.][단측에서는 로그미분이 감소한다. 양측에서는 로그미분을 $x$로 나눈다. $tanh$가 양의 구간에서 오목하므로 $v>0$에서 $(tanh v)/v$가 감소한다. $y=0$이면 나눈 값은 $-rho^2/sigma^2$이다. 따라서 밀도의 몫은 처음에는 증가하고 그 뒤 감소한다. 처음 구간이 비어 있어도 된다.]

#tr[For such a quotient $l$ and base density $g$, the derivative of the tail ratio has the sign of][이런 형태의 밀도비 $l$과 기준 밀도 $g$에 대해 꼬리확률 비의 미분은 다음 식과 부호가 같다.]
$ integral_x^infinity (l(t)-l(x)) g(t) dif t. $
#tr[This expression is nonpositive on the decreasing part. On the increasing part its derivative is $-l'(x)integral_x^infinity g(t)dif t<=0$. Thus the tail ratio is also unimodal. Reversing the order of thresholds preserves this property. In particular the minimum on any rank interval is at an endpoint.][감소 구간에서 이 식은 양수가 아니다. 증가 구간에서는 이 식의 미분이 $-l'(x)integral_x^infinity g(t)dif t<=0$이다. 따라서 꼬리확률의 비도 단봉함수다. 문턱의 순서를 뒤집어도 이 성질은 유지된다. 특히 순위 구간에서 최솟값은 양 끝점 중 하나에서 나온다.]

#tr[Only $-5<=y<=5$ is used for the lower bound. Throughout it $mu-y> -z_m$ in the two-tailed examples, as checked in the code. The count of passing alternatives is therefore $s_y (k)=b ind_{mu-y>=z_k}$. For each cell of factor values let $k_0=b+1$ if all alternatives certainly pass at rank $b+1$ throughout it. Otherwise take $k_0=1$. Either way $K>=k_0$.][하한에는 $-5<=y<=5$만 쓴다. 양측 예시에서 이 구간 내내 $mu-y> -z_m$임을 코드로 확인한다. 따라서 거짓 귀무가설 중 통과하는 수는 $s_y (k)=b ind_{mu-y>=z_k}$이다. 공통 요인의 값이 속한 작은 구간 전체에서 거짓 귀무가설이 순위 $b+1$에 모두 통과하면 $k_0=b+1$로 둔다. 그 밖에는 $k_0=1$로 둔다. 어느 경우든 $K>=k_0$이다.]

#sub("3.1   Probability caps on ranks","3.1   순위별 확률 상한")
#tr[Set $N=n-1$. Partition ranks above $k_0$ into successive integer intervals $[h_0,k]$. For every $y$ in the cell take $p^(-) (k)<=f_y (k)<=p^(+) (k)$. For a singleton $k<=15$, the event $K=k$ requires exactly $j=k-1-s_y (k)$ of the $N$ remaining true labels to pass at rank $k$. None of the rest can enter at $k+1$, by maximality. Independence conditional on $Y$ bounds this probability by][$N=n-1$로 둔다. $k_0$보다 큰 순위를 연속한 정수 구간 $[h_0,k]$로 나눈다. 공통 요인의 작은 구간 안의 모든 $y$에 대해 $p^(-) (k)<=f_y (k)<=p^(+) (k)$로 잡는다. $k<=15$인 한 점짜리 순위 구간에서 $K=k$이면 남은 참귀무가설 $N$개 중 정확히 $j=k-1-s_y (k)$개가 순위 $k$에서 통과한다. 최대 순위이므로 $k+1$에서 새로 통과하는 가설은 없다. $Y$를 고정했을 때의 독립성에 따라 확률은 다음 값 이하다.]
#num(6)[$ binom(N,j) (p^(+) (k))^j (1-p^(-) (k+1))^(N-j). $]
#tr[Use zero for invalid $j$ and take the larger bound if both signal counts are possible.][가능한 범위를 벗어난 $j$에는 0을 쓴다. 통과한 신호 수가 두 값 모두 가능하면 더 큰 상한을 쓴다.]

#tr[For every other interval bound $s_y (k)$ above by $s^(+) (k)$ and set $j=h_0-1-s^(+) (k)$. To have $K$ in this interval, at least $j$ of those $N$ labels must pass at rank $k$. Use zero for $j>N$, one for $j<=lambda=N p^(+) (k)$, and otherwise the following quantity.][다른 순위 구간에서는 $s_y (k)$의 상한을 $s^(+) (k)$로 두고 $j=h_0-1-s^(+) (k)$로 놓는다. $K$가 구간에 들려면 $N$개 중 $j$개 이상이 순위 $k$에서 통과해야 한다. $j>N$이면 0, $j<=lambda=N p^(+) (k)$이면 1을 쓰고 나머지에는 다음 값을 쓴다.]
#num(7)[$ min( lambda/(lambda+(j-lambda)^2), lambda^l/(j(j-1) dots (j-l+1)) ), quad
 l=min(8,j,ceil(j-lambda)). $]
#tr[Use common uniform variables to increase the Bernoulli probabilities to $p^(+) (k)$. The tail cannot decrease, and the resulting sum $Z$ has mean $lambda$ and variance at most $lambda$. Markov's inequality applied to $(Z-lambda+lambda/(j-lambda))^2$ gives the first bound. Summing over ordered tuples of distinct labels bounds the expected falling factorial of order $l$ by $lambda^l$, giving the second.][같은 균등확률변수를 써서 각 베르누이 확률을 $p^(+) (k)$로 높이면 꼬리확률은 줄지 않는다. 이때 합 $Z$의 평균은 $lambda$, 분산은 $lambda$ 이하다. $(Z-lambda+lambda/(j-lambda))^2$에 마르코프 부등식을 쓰면 첫 상한이 나온다. 서로 다른 검정 $l$개를 순서 있게 고르는 경우를 모두 더하면 $l$차 하강계승의 기댓값은 $lambda^l$ 이하다. 이로부터 두 번째 상한이 나온다.]

#sub("3.2   Combining the bounds","3.2   구간별 하한의 합")
#tr[Use the endpoint list in lower.py. It contains $1,...,16$, $m$, two sequences starting at 16 and $b+1$ with increments $max(1,floor(k/4))$ while below $m$, and the floors of $b+1$ multiplied by 1.02, 1.07 and 1.15. Keep distinct endpoints at most $m$. Each interval starts one rank after the preceding endpoint. Use the singleton $k_0$ separately and discard earlier endpoints.][lower.py의 끝점 목록을 쓴다. $1,...,16$과 $m$을 넣는다. 16과 $b+1$에서 각각 시작해 $m$ 미만인 동안 $max(1,floor(k/4))$씩 늘린 두 수열을 더한다. $b+1$에 1.02, 1.07, 1.15를 각각 곱해 내림한 값도 넣는다. $m$ 이하만 남기고 중복을 없앤다. 각 구간은 앞 끝점의 다음 순위에서 시작한다. $k_0$은 그 한 점만 따로 쓰고 앞선 끝점들은 버린다.]

#tr[At each endpoint take the running minimum of $(d m p^(-) (k))/k$ starting at $k_0$. By unimodality this bounds $r_y (K)$ below everywhere in the interval ending there. Start at the last endpoint and assign as much of the remaining unit probability as allowed. Continue backwards, assigning any remainder to $k_0$. The running minima are nonincreasing. This maximizes the mass of every suffix under the caps, so telescoping gives a lower bound on the expectation. Multiply by the cell probability from below, sum over cells and use (5).][각 끝점에서 $k_0$부터 그 지점까지 $(d m p^(-) (k))/k$의 최솟값을 택한다. 단봉성에 따라 해당 구간 전체에서 $r_y (K)$의 하한이다. 맨 끝부터 남은 확률을 상한까지 채우고 앞쪽으로 이동한다. 마지막에 남은 확률은 $k_0$에 준다. 이렇게 구한 하한은 뒤로 갈수록 작거나 같다. 뒤쪽 구간을 몇 개씩 모아도 그 합에 가능한 가장 큰 확률을 배정하므로, 차이를 차례로 더하면 기댓값의 하한을 얻는다. 각 하한에 해당 구간의 확률 하한을 곱해 모두 더하고 (5)를 쓴다.]

#tr[To get positive definite correlations, at fixed size replace each centered score $X_i$ by $sqrt(1-epsilon^2) X_i+epsilon G_i$ with fresh independent standard normals $G_i$, keeping the means. Almost surely no individual p-value equals a fixed critical value. The comparisons and the false discovery proportion therefore eventually agree as $epsilon arrow.b 0$. Bounded convergence proves the assertion.][양의 정부호 상관행렬을 얻기 위해 검정 수와 평균을 고정한다. 각 중심화한 점수 $X_i$를 새 독립 표준정규변수 $G_i$를 쓴 $sqrt(1-epsilon^2) X_i+epsilon G_i$로 바꾼다. 거의 확실히 개별 p값은 고정된 기각 기준과 같지 않다. 따라서 $epsilon arrow.b 0$일 때 비교 결과와 거짓발견비율이 결국 원래와 같아진다. 유계수렴에 따라 결론이 성립한다.]

#sec("4","Integer certificates","정수 연산을 이용한 검증")
#tr[All scales and steps below are part of the proof. Floor division gives a lower bound. Negating the floor of the negative gives an upper bound. Operations use arbitrary-size integers except for the explicitly bounded arrays below.][아래 배율과 간격은 모두 증명의 일부다. 나눗셈에서 아래로 내리면 하한을 얻고 부호를 바꿔 내린 뒤 다시 부호를 바꾸면 상한을 얻는다. 아래에 범위를 명시한 배열 외에는 자릿수 제한이 없는 정수로 계산한다.]

#sub("4.1   Normal probabilities","4.1   정규분포 확률")
#tr[In normal.py set $S=10^8, P=10^26, W=10^74$. Here $W$ is only an integer scale. The unit for $Q$ and $phi$ is $1/P$. Use][normal.py에서 $S=10^8, P=10^26, W=10^74$로 둔다. 여기서 $W$는 정수 배율이다. $Q$와 $phi$의 단위는 $1/P$이다. 다음 식을 쓴다.]
$ pi=16 arctan(1/5)-4 arctan(1/239). $
#tr[Indeed twice and four times $arctan(1/5)$ have tangents $5/12$ and $120/119$. Subtracting $arctan(1/239)$ from the larger angle gives tangent one at an angle in $(0,pi/2)$. Round outwards the initial 71 terms of the integrated geometric series for each arctangent at scale $W$. The next term bounds the remainder below $1/W$. Taking integer square roots approximates $1/sqrt(2pi)$ within $10^4/W$, checked by the interval width.][$arctan(1/5)$의 두 배와 네 배 각의 탄젠트는 각각 $5/12$와 $120/119$이다. 큰 쪽에서 $arctan(1/239)$를 빼면 각은 $(0,pi/2)$에 있고 탄젠트는 1이다. 각 아크탄젠트는 등비급수를 적분해 얻은 처음 71개 항을 배율 $W$에서 바깥쪽으로 반올림한다. 나머지는 다음 항의 크기로 상한을 잡으면 $1/W$ 미만이다. 정수 제곱근을 써서 $1/sqrt(2pi)$를 근사한다. 구간 폭으로 검사한 오차는 $10^4/W$ 미만이다.]

#tr[For $0<=x<=9$ at scale $S$ sum through $k=220$ in the following series.][배율 $S$에서 $0<=x<=9$이면 다음 두 급수를 $k=220$까지 더한다.]
$ e^(-x^2/2)=sum_(k>=0) ((-x^2/2)^k)/(k!), quad
 integral_0^x e^(-v^2/2) dif v=x sum_(k>=0) ((-x^2/2)^k)/((2k+1)k!). $
#tr[Both remainders are bounded by $(9 times 41^221)/(221!)<0.09/P$, checked by integers. The unsigned recurrence starts at $W$, multiplies by $x^2/(2k+2)$ and rounds down. The absolute error in a term is at most $e^41/W$ after rescaling, by summing propagated unit errors and bounding every product of $j$ successive factors in the factorial below by $j!$. Once a rounded term vanishes all subsequent rounded terms vanish. Extra divisions by $2k+1$ cost at most $1/W$ each. Using $e^41<3^41$, recurrence and constant errors in the sums are below $0.01/P$. Including final rounding, both integers returned by direct have error less than two units.][두 나머지의 절댓값은 $(9 times 41^221)/(221!)<0.09/P$로 제한되며 정수로 검사한다. 부호를 뺀 점화식은 $W$에서 시작한다. 매번 $x^2/(2k+2)$를 곱해 내린다. 계승에서 이웃한 $j$개 인수의 곱은 $j!$ 이상이다. 이 성질을 써서 매 단계의 단위 오차가 누적되는 양을 더하면 원래 배율로 돌린 각 항의 절대오차는 $e^41/W$ 이하다. 내린 항이 0이 되면 이후의 내린 항은 모두 0이다. $2k+1$로 추가로 나눌 때의 오차는 매번 $1/W$ 이하다. $e^41<3^41$을 쓰면 합에서 점화식과 상수의 오차는 $0.01/P$ 미만이다. 마지막 반올림까지 포함해 direct가 돌려주는 두 정수의 오차는 각각 두 단위보다 작다.]

#tr[Bisection for critical values uses direct evaluations and strict comparisons, returning adjacent multiples of $1/S$. A table at multiples of $1/J$, $J=1000$, covers $[0,9]$. For $i/J<=x<=(i+1)/J$ the line joining the endpoint values is above $Q(x)$ by convexity. Its excess is at most][기각 기준은 direct와 엄격부등식을 써서 이분법으로 구한다. 경계는 서로 이웃한 $1/S$의 배수다. $J=1000$으로 놓고 $[0,9]$에서 $1/J$ 간격의 표를 만든다. $i/J<=x<=(i+1)/J$에서 끝점을 잇는 직선은 볼록성에 따라 $Q(x)$보다 위에 있다. 그 차이의 상한은]
$ ((i+1)phi(i/J))/(8J^3). $
#tr[Indeed $Q''(x)=x phi(x)$, and comparison with the quadratic having the upper bound on the second derivative gives this interpolation error. Include both endpoint errors and the loss below one unit in integer interpolation. Use symmetry for negative arguments. For $x>=9$ use $[0,Q(9)]$ with the upper endpoint rounded up.][이다. $Q''(x)=x phi(x)$이므로 이계도함수의 상한을 이계도함수로 갖는 이차함수와 비교하면 된다. 양 끝점의 오차와 정수 보간에서 한 단위 미만인 손실도 포함한다. 음의 입력은 대칭성을 쓰고 $x>=9$에서는 $[0,Q(9)]$의 위 끝값을 올려 쓴다.]

#tr[Use check.py for the certified widths in lower.py. Integrate over $[-5,5]$ with cell width $1/J$ for $m=1000$ and $3/J$ otherwise, truncating the last cell. Use endpoint differences for masses. Bound $± rho y$ by the two endpoints. Use adjacent bounds for $sigma$ from the integer square root. Round arguments outwards according to the numerator sign. Use the bounds on $z_k$ also for the signal comparisons. Round lower ratios and masses down. Round (6) and (7) up, including all multiplications in repeated squaring for the survival power at scale $P$. Ratios and probability caps are both scaled by $P$. Including the factor cell's mass gives scale $P^3$. The floor of $10^7$ times the lower bound on (5) gives $A$.][check.py가 lower.py에 넘기는 검증용 간격을 쓴다. $[-5,5]$에서 $m=1000$이면 간격 $1/J$, 그 외에는 $3/J$로 적분하고 마지막 구간은 필요하면 자른다. 끝값의 차이로 확률을 구한다. $± rho y$는 양 끝점으로 제한한다. $sigma$에는 정수 제곱근에서 구한 이웃한 경계를 쓴다. 분자의 부호를 고려해 입력을 구간 바깥쪽으로 반올림한다. $z_k$의 범위는 신호를 비교할 때도 쓴다. 비와 확률의 하한은 내린다. 식 (6)과 (7)은 올린다. 배율 $P$에서 생존확률의 거듭제곱을 반복제곱으로 구할 때도 곱한 뒤 매번 올린다. 비와 확률 상한의 배율은 각각 $P$이고 구간의 확률을 곱하면 $P^3$이 된다. 식 (5)의 하한에 $10^7$을 곱해 내리면 $A$이다.]

#sub("4.2   The integral bound","4.2   적분 상한")
#tr[In upper.py use scale $K=10^6$. The bounds $C<=1.116$, $log 10<=2.303$, $log 5<=1.610$ follow from the first 19 terms of the exponential series including degree zero. The table checks $z>1$, $X<6$ and $phi(9)<10^(-17)$. Also $h$ increases since $h'=h(h-x)$ and $x Q(x)<phi(x)$ for $x>0$ by integration. The table verifies $h(y)<7$ over the integration range. The part $x>9$ in the brackets in (4) is below $1/K$. Indeed][upper.py에서는 배율 $K=10^6$을 쓴다. 지수급수에서 상수항부터 19개 항을 더하면 $C<=1.116$, $log 10<=2.303$, $log 5<=1.610$을 얻는다. 표로 $z>1$, $X<6$, $phi(9)<10^(-17)$을 확인한다. $h'=h(h-x)$이고 $x>0$에서 적분으로 $x Q(x)<phi(x)$를 얻으므로 $h$는 증가한다. 적분 구간에서 $h(y)<7$임을 표로 확인한다. 식 (4)의 괄호 안에서 $x>9$인 부분은 $1/K$ 미만이다. 실제로]
$ w(x)<=4 times 10^7 Q(x), quad b_c (x)<=x, quad integral_9^infinity x Q(x) dif x <= Q(9)<=phi(9), $
#tr[and the inner integral is at most $5 times 49$.][이고 안쪽 적분은 $5 times 49$ 이하다.]

#tr[Use squares of side $25/J$ on $[1,9]times[1,6]$. Retain every cell that can meet the domain using endpoint comparisons with the indicated errors. Bound each entry of the minimum defining $w$ from above separately. Use $b_c$ at the right endpoint for the single integral. In the double integral use $h$ at the upper endpoint and subtract $b_c$ at the left endpoint only if all of the cell has $Q(y)<t_1$. Partition $0<=r<=1$ into 200 equal intervals. Use the low endpoints in $kappa_c$ and $T_r$, together with the lower spatial endpoints. Use the high endpoints in $r h(y)$. Sum cells before taking the largest of the 200 bounds.][$[1,9]times[1,6]$에 한 변이 $25/J$인 정사각형을 쓴다. 앞서 구한 오차를 포함해 끝값을 비교하고 영역과 만날 수 있는 모든 칸을 남긴다. $w$를 정의하는 최솟값의 각 항에 따로 상한을 둔다. 단일 적분에서는 오른쪽 끝의 $b_c$를 쓴다. 이중 적분에서는 위쪽 끝의 $h$를 쓰고 칸 전체에서 $Q(y)<t_1$일 때만 왼쪽 끝의 $b_c$를 뺀다. $0<=r<=1$을 200등분한다. $kappa_c$와 $T_r$에는 아래 끝값을 쓰고 공간 좌표에도 아래 끝값을 쓴다. $r h(y)$에는 위 끝값을 쓴다. 먼저 칸을 다 더한 뒤 200개 상한 중 가장 큰 값을 고른다.]

#tr[For $T_r=e^(-v)$ round $v$ down to a multiple of $1/1000$ and cap it at 16. Use $(1+v/4096)^(-4096)$ at this reduced argument as an upper bound, since $1+z<=e^z$. Repeated squaring rounds up at scale $10^22$ and then returns an upper bound at scale $K$. Round all positive products upwards on rescaling in the upper sums.][$T_r=e^(-v)$에서 $v$를 $1/1000$의 배수로 내리고 16을 넘으면 16으로 바꾼다. $1+z<=e^z$이므로 바꾼 값에 $(1+v/4096)^(-4096)$을 적용하면 상한이 된다. 반복제곱할 때는 배율 $10^22$에서 올리고 마지막에 배율 $K$의 상한을 구한다. 상한합에 쓰는 양수의 곱은 배율을 바꿀 때마다 올린다.]

#tr[The arrays use signed 64-bit integers. Spatial indices are at most 9000 and 6000. With $i<200$ the exponent numerator scaled by 1000 is below $10^16$ and its denominator below $10^11$. Weights are at most $1.116K$, hazards at most $7K$, residuals at most $7K$ and the exponential bound at most $K$. No other array product before division reaches $10^14$. Each sum contains at most $320 times 200$ terms below $60K$, so is below $4 times 10^12$. Taking the ceiling of $K$ times (4) with the tail allowance gives $B$. This proves the bounds.][배열은 부호 있는 64비트 정수를 쓴다. 공간 인덱스는 각각 9000과 6000 이하다. $i<200$에서 지수의 분자에 1000을 곱한 값은 $10^16$ 미만이고 분모는 $10^11$ 미만이다. 가중치는 $1.116K$, 위험률은 $7K$, 남은 부분은 $7K$, 지수함수 상한은 $K$ 이하다. 그 밖의 배열 계산에서 나누기 전의 곱은 $10^14$ 미만이다. 한 합 안에 $60K$ 미만인 항이 최대 $320 times 200$개이므로 합은 $4 times 10^12$ 미만이다. 꼬리 부분까지 포함해 식 (4)에 $K$를 곱한 값을 올리면 $B$가 된다. 이로써 범위를 증명했다.]

#sub("Verification","검증 범위")
#tr[OpenAI GPT-6 in Codex developed the proof. HyeongJun Yeo set the goal and ran the AI. Two separate GPT-6 readers reviewed the English proof and the certificate sources. They checked the inequalities, rounding and data, without running the programs or checking the translation. A separate run from a copy verified all 16 rows. No formal proof or human expert review yet.][여형준이 목표를 정하고 AI를 실행했다. 증명은 Codex의 OpenAI GPT-6가 만들었다. 별도 GPT-6 검토자 두 명이 영문 증명과 검산 코드를 읽고 부등식, 반올림과 표를 확인했다. 검토자들은 코드를 실행하거나 번역을 확인하지 않았다. 별도로 복사본에서 실행해 16개 행을 모두 확인했다. 형식 검증과 사람 전문가 검토는 아직 없다.]

#include "references.typ"

#let ink = rgb("#172738")
#let blue = rgb("#00596a")
#let rule = rgb("#a6bfc1")
#let dim = rgb("#475a67")
#let gray = rgb("#f0f6f5")
#let authorline = "HyeongJun Yeo, College of Pharmacy, Yonsei University"
#let main(lang, title, short, body) = {
  let ko = lang == "ko"
  let family = if ko { ("Pretendard", "Libertinus Serif") } else { "Libertinus Serif" }
  set document(title:title, author:"HyeongJun Yeo", date:datetime(year:2026,month:12,day:30))
  set page(paper:"a4", margin:(x:23mm,top:23mm,bottom:22mm), header:context {
    if counter(page).get().first() > 1 {
      set text(font:family, size:8.8pt,fill:dim)
      short
      h(1fr)
      [H. J. Yeo]
      v(3pt)
      line(length:100%,stroke:.45pt + rule)
    }
  },footer:context {
    set text(font:family,size:8.8pt,fill:dim)
    line(length:100%,stroke:.45pt + rule)
    v(3pt)
    if ko [심사 전 초안] else [Preprint]
    h(1fr)
    counter(page).display("1 / 1",both:true)
  })
  set text(font:family,size:if ko {11.6pt} else {12.3pt},fill:ink,lang:lang)
  set par(leading:if ko {.89em} else {.74em},spacing:if ko {1.05em} else {.95em},justify:not ko)
  set list(marker:text(fill:blue)[•],indent:0pt,body-indent:6pt,spacing:6pt)
  set enum(indent:0pt, body-indent:5pt,spacing:6pt)
  show math.equation: set text(font:"New Computer Modern Math",size:if ko {11.9pt} else {12.0pt})
  show math.equation.where(block:true): set block(above:.75em, below:.75em)
  show heading.where(level:1): it => block(above:10pt,below:10pt,width:100%,{
    set text(fill:ink,weight:700,size:if ko {16.8pt} else {17.3pt})
    set par(leading:.4em,justify:false)
    it.body
  })
  show heading.where(level:2): it => block(above:10pt,below:5pt,
    text(fill:blue,size:if ko {12.7pt} else {12.3pt},weight:700,it.body))
  show link: set text(fill:blue)
  body
}
#let front(ko,title) = {
  text(size:9.6pt,fill:blue,weight:700, if ko [그래프 알고리즘 #h(1fr) 2026년 12월 30일] else [GRAPH ALGORITHMS #h(1fr) 30 DECEMBER 2026])
  v(9pt)
  block(width:100%,{
    set par(leading:.3em,justify:false)
    text(size:if ko {20pt} else {21pt}, weight:700,title)
  })
  v(1pt)
  text(size:10.4pt,fill:dim,font:"Libertinus Serif",authorline)
  v(6pt)
  line(length:100%,stroke:.9pt + blue)
}
#let theorem(body) = block(width:100%, fill:gray, inset:(x:11pt,y:10pt),stroke:(left:1.9pt+blue),above:9pt,below:9pt,body)
#let note(body) = block(width:100%,{
  set text(size:9.8pt,fill:dim)
  set par(leading:.55em,justify:false)
  body
})
#let endmark = box(inset:(left:3pt),text(8.8pt,fill:blue)[□])
#let ref(i,url,name,info) = block(width:100%,above:6.5pt,below:6.5pt,{
  set text(lang:"en",font:"Libertinus Serif",size:10.55pt)
  set par(leading:.56em,justify:false)
  grid(columns:(19pt,1fr),text(fill:blue,weight:700)[\[#i\]], [#name #link(url)[#info]])
})

#let tag(n,body) = block(width:100%,above:.78em, below:.78em,
  grid(columns:(22pt,1fr,22pt),align:(left+horizon,center+horizon,right+horizon),
    [],body,text(size:10.4pt,fill:dim)[(#n)]))


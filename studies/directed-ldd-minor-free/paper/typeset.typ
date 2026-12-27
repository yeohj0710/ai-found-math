#let ink = rgb("#182732")
#let accent = rgb("#00685f")
#let gray = rgb("#4b5c67")
#let pale = rgb("#edf6f4")
#let rule = rgb("#b6cbc9")
#let author = "HyeongJun Yeo, College of Pharmacy, Yonsei University"
#let sans = "Liberation Sans"
#let book(lang, title, short, body) = {
  let ko = lang == "ko"
  let ui = if ko { "Pretendard" } else { sans }
  set document(title: title, author: "HyeongJun Yeo", date: datetime(year:2026,month:12,day:26))
  set page(paper: "a4", margin: (top: 24mm, bottom: 24mm, x: 24mm),
    header: context {
      if counter(page).get().first() != 1 {
        set text(font: ui, size: 8.8pt, fill: gray, weight: 500)
        [#short #h(1fr) H. J. Yeo]
        v(1.8mm)
        line(length: 100%, stroke: .5pt + rule)
      }
    },
    footer: context {
      set text(font: ui, size: 8.6pt, fill: gray)
      [#if ko [심사 전 초안] else [Preprint] #h(1fr) #counter(page).display("1 / 1",both:true)]
    })
  set text(font: if ko { ("Pretendard", "Libertinus Serif") } else { "Libertinus Serif" },
    size: if ko {10.9pt} else {11.65pt}, lang: lang, fill: ink)
  set par(leading: if ko {0.80em} else {0.665em}, justify: not ko, spacing: if ko {1.04em} else {.85em})
  set list(indent: 3pt, body-indent: 6pt, spacing: .55em, marker: text(fill: accent)[▪])
  set enum(indent: 4pt, body-indent: 6pt, spacing: .55em)
  show math.equation: set text(font: "New Computer Modern Math", size: if ko {11.2pt} else {11.65pt})
  show math.equation.where(block:true): set block(above: .8em, below: .8em)
  show heading.where(level:1): it => block(width: 100%, above: 1.1em, below: .8em,
    text(font:ui,weight:700, size:if ko {16pt} else {16.3pt},fill:ink,it.body))
  show heading.where(level:2): it => block(above: 1em, below: .55em,
    text(font:ui,weight: if ko {600} else {700}, size: if ko {12.2pt} else {12pt}, fill:accent, it.body))
  show link: set text(fill:accent)
  body
}
#let front(ko, title) = {
  let f = if ko {"Pretendard"} else {sans}
  text(font:f,size:9.4pt,weight:if ko {600} else {700},fill:accent,
    if ko [그래프 이론 #h(1fr) 2026년 12월 26일] else [GRAPH THEORY #h(1fr) 26 DECEMBER 2026])
  v(4mm)
  block(width:100%, {
    set par(leading: .34em, justify:false)
    text(font:f,weight:if ko {800} else {700},size:if ko {22pt} else {21pt},title)
  })
  v(2mm)
  text(font:sans,size:10pt,fill:gray, author)
  v(3mm)
  line(length:100%,stroke:1pt+accent)
}
#let result(body) = block(width:100%,fill:pale,inset:(x:10pt,y:9pt),above:.85em,below:.85em,
  stroke:(left:1.8pt+accent),body)
#let labeltext(body) = text(fill:accent,weight:700,body)
#let caption(body) = block(width:100%,{
  set par(leading:.55em,justify:false)
  text(size:9.6pt,fill:gray,body)
})
#let endmark = box(inset:(left:3pt), text(fill:accent)[□])

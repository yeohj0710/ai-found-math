#let dark = rgb("#192c3a")
#let soft = rgb("#45606b")
#let sea = rgb("#076961")
#let light = rgb("#eaf5f4")
#let amber = rgb("#a24714")
#let linecolor = rgb("#bdd3d5")
#let fonts(ko) = if ko { ("Pretendard", "Libertinus Serif") } else { "Libertinus Serif" }
#let setup(ko: false, title: "", body) = {
  set document(title: title, author: "HyeongJun Yeo", date: none)
  set text(font: fonts(ko), fill: dark, lang: if ko { "ko" } else { "en" },
    size: if ko { 10.9pt } else { 12.05pt })
  set page(paper: "a4", margin: (inside: 24mm, outside: 24mm, top: 24mm, bottom: 23mm),
    header: context if counter(page).get().first() >= 2 {
      set text(size: 8.8pt, weight: 500, fill: soft)
      if ko { [방향 그래프의 병목 경로] } else { [Directed bottleneck paths] }
      h(1fr)
      if ko { [한 출발점에서 모든 도착점까지] } else { [From one source to all destinations] }
      v(3pt)
      line(length: 100%, stroke: .5pt + linecolor)
    },
    footer: context {
      line(length: 100%, stroke: .5pt + linecolor)
      v(3pt)
      set text(size: 8.8pt, fill: soft, weight: 500)
      [HyeongJun Yeo]
      h(1fr)
      counter(page).display("1")
    })
  set par(justify: true, leading: if ko { .90em } else { .70em },
    spacing: if ko { 1.0em } else { .76em })
  set list(marker: text(fill: sea)[•], indent: 0pt, body-indent: 6pt, spacing: .56em)
  set enum(indent: 0pt, body-indent: 6pt, spacing: .57em)
  set table(stroke: none, inset: (x: 6pt, y: 5pt), align: left+horizon)
  show heading.where(level: 1): x => {
    block(above: .93em, below: .72em, sticky: true)[#text(size: 17.1pt, weight: 750)[#x.body]]
  }
  show heading.where(level: 2): x => {
    block(above: 1.13em, below: .46em, sticky: true)[#text(size: 12.85pt, weight: 675, fill: sea)[#x.body]]
  }
  show heading.where(level: 3): x => {
    block(above: 1.0em, below: .47em, sticky: true)[#text(size: 11.65pt, weight: 660, fill: sea)[#x.body]]
  }
  show math.equation.where(block: true): set block(above: .65em, below: .66em, breakable: false)
  show link: set text(fill: sea)
  body
}
#let sec(n, name) = heading(level: 1)[#text(fill: sea)[#n]#h(9pt)#name]
#let label(name) = text(weight: 680, fill: sea, name)
#let note(x) = block(above: 7pt, below: .75em, width: 100%)[
  #set text(size: .9em, fill: soft)
  #set par(justify: false, leading: .57em)
  #x
]
#let frame(x) = block(width: 100%, inset: (x: 13pt, y: 10pt),
  stroke: (left: 2pt + sea), fill: light, above: 10pt, below: 10pt, breakable: false, x)
#let first(title, summary, ko: false) = {
  block(width: 100%, above: 0pt, below: 8pt)[
    #set par(justify: false, leading: .4em)
    #text(size: if ko { 23.5pt } else { 24.6pt }, weight: 800, if ko { [방향 그래프의 단일 출발점 병목 경로를\ 구하는 결정적 알고리즘] } else { title })
  ]
  block(above: 4pt, below: 15pt)[
    #text(size: if ko { 10.4pt } else { 11.6pt }, weight: 500, fill: soft)[HyeongJun Yeo, College of Pharmacy, Yonsei University.]
  ]
  frame([#label(if ko { [요약] } else { [Abstract] })#h(4pt)#summary])
}
#let eqtag(n) = box(width: 100%)[#align(right)[(#n)]]
#let num(n) = [#text(fill: sea, weight: 650)[#n]#h(5pt)]

#let ink = rgb("#192f3d")
#let muted = rgb("#4b6470")
#let accent = rgb("#006954")
#let pale = rgb("#edf6f2")
#let rule = rgb("#c5d6d6")
#let sans = "Pretendard"
#let owner = "HyeongJun Yeo, College of Pharmacy, Yonsei University"

#let article(lang, title, short, body) = {
  let ko = lang == "ko"
  set document(title: title, author: owner, date: none)
  set page(paper: "a4",
    margin: (left: 23mm, right: 23mm, top: 23mm, bottom: 22mm),
    header: context {
      if counter(page).get().first() > 1 {
        set text(font: sans, size: 8.8pt, weight: 500, fill: muted)
        grid(columns: (1fr, auto), [#short], [HyeongJun Yeo])
        v(1.8mm)
        line(length: 100%, stroke: 0.5pt + rule)
      }
    },
    footer: context {
      set text(font: sans, size: 8.6pt, weight: 500, fill: muted)
      align(right, [#counter(page).display()#h(4pt)/#h(4pt)#counter(page).final().first()])
    })
  set text(lang: lang, font: if ko { sans } else { "Libertinus Serif" },
    size: if ko { 11.25pt } else { 11.85pt }, fill: ink, hyphenate: not ko)
  set par(leading: if ko { 0.91em } else { 0.77em },
          spacing: if ko { 1.24em } else { 1.15em },
          justify: true, first-line-indent: 0pt)
  set block(above: 0.82em, below: 0.82em)
  show math.equation: set text(font: "New Computer Modern Math",
    size: if ko { 11.35pt } else { 11.55pt })
  show math.equation.where(block: false): it => box(it)
  show math.equation.where(block: true): set block(above: 0.8em, below: 0.8em)
  show link: set text(fill: accent)
  show heading.where(level: 1): it => block(above: 1.25em, below: 0.75em, sticky: true)[
    #text(font: sans, size: if ko { 16pt } else { 15.6pt }, weight: 700, fill: ink, it.body)
  ]
  show heading.where(level: 2): it => block(above: 1.05em, below: 0.58em, sticky: true)[
    #text(font: sans, size: 12pt, weight: 650, fill: accent, it.body)
  ]
  body
}

#let opening(title, subject) = block(width: 100%, breakable: false)[
  #set text(font: sans)
  #set par(leading: 0.56em, justify: false)
  #text(size: 9.2pt, weight: 650, fill: accent, tracking: 0.05em, subject)
  #v(5pt)
  #block(width: 100%)[#text(size: 23.5pt, weight: 800, fill: ink, title)]
  #v(4pt)
  #text(size: 10.2pt, weight: 500, fill: muted, owner)
  #v(5pt)
  #line(length: 100%, stroke: 1.2pt + accent)
]
#let statement(body) = block(width: 100%, fill: pale,
  stroke: (left: 2.2pt + accent), inset: (x: 12pt, y: 9pt),
  above: 1em, below: 1em, breakable: false, body)
#let label(body) = text(font: sans, size: 10.8pt, weight: 700, fill: accent, body)
#let note(body) = block(width: 100%, breakable: false, above: 0.85em, below: 0.85em)[
  #set text(size: 0.91em, fill: muted)
  #set par(leading: 0.75em, justify: false)
  #body
]
#let step(num, title) = block(width: 100%, above: 1.2em, below: 0.62em, sticky: true)[
  #set text(font: sans, size: 11.5pt, weight: 650)
  #text(fill: accent, num) #h(3pt) #title
]
#let references(items) = {
  set text(size: 10.25pt)
  set par(justify: false, leading: 0.58em, spacing: 6pt)
  for (i, item) in items.enumerate() {
    block(width: 100%, breakable: false)[
      #grid(columns: (21pt, 1fr), [\[#(i+1)\]], item)
    ]
  }
}

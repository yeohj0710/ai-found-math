#import "layout.typ": accent, muted, rule
#let references(ko: false) = {
  let web(address, name) = link(address, text(fill:accent, name))
  let arx(id) = web("https://arxiv.org/abs/" + id, "arXiv:" + id)
  let doi(id) = web("https://doi.org/" + id, "doi:" + id)
  let item(num, names, title, detail) = [
    #block(above: 12pt, below: 12pt, width:100%)[
      #grid(columns:(21pt,1fr),gutter:3pt,
        text(weight:700, fill:accent)[#str("[")#num#str("]")],
        [#names #text(weight:600,title) #detail])
    ]#label("bib"+str(num))
  ]
  set par(justify:false)
  item(1,
    [Ran Duan, Jiayi Mao, Xiao Mao, Xinkai Shu and Longhui Yin.],
    [Breaking the Sorting Barrier for Directed Single-Source Shortest Paths.],
    [STOC 2025, pp. 36–44. #doi("10.1145/3717823.3718179"). #arx("2504.17033v2").])
  item(2,
    [Ran Duan, Xiao Mao, Xinkai Shu and Longhui Yin.],
    [A Faster Directed Single-Source Shortest Path Algorithm.],
    [ICALP 2026, LIPIcs 374, article 81. #doi("10.4230/LIPIcs.ICALP.2026.81"). #arx("2602.07868v2").])
  item(3,
    [Valery (Binyamin) Grishin and Aryeh Lev Zabokritskiy (Yohananov).],
    [Improved Bounds for Directed SSSP in Sparse and Intermediate-Density Graphs.],
    [2026. #arx("2611.26453v2").])
  item(4,
    [Jerry Yao-Chieh Hu and Zhao Song.],
    [Fixed-Depth Bootstrapping for Directed Shortest Paths.],
    [2026. #arx("2611.36521v1").])
  item(5,
    [Nikolai Khobotov.],
    [An Implementation and Audit of the Duan–Mao–Shu–Yin Directed Shortest-Path Algorithm.],
    [Zenodo, 2026. #doi("10.5281/zenodo.21478494").])
  item(6,
    [Valery (Binyamin) Grishin and Aryeh Lev Zabokritskiy (Yohananov).],
    [Faster Directed SSSP on Digraphs with Random Sparse Supports or Few DFS Exceptions.],
    [2026. #arx("2611.29660v1").])
  item(7,
    [Bin Cai.],
    [Beyond Distance Ordering: Resource Complexity and Universal Optimality of Exact Labeled Directed Shortest Paths.],
    [2026. #arx("2609.04825v1").])
  item(8,
    [Bin Cai.],
    [Uniform Guarded Bootstrapping for Topology-Sensitive Directed Shortest Paths.],
    [2026. #arx("2611.34600v1").])
}


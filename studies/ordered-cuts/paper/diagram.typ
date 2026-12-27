#let windows() = {
  let ink = rgb("#193650")
  let teal = rgb("#0c685d")
  let slate = rgb("#516579")
  let sea = rgb("#d4f0ea")
  let mist = rgb("#f3f6fa")
  set text(font:"New Computer Modern Math", fill: ink, size: 11pt)
  show math.equation: set text(font:"New Computer Modern Math",size:11pt)
  let tile(i,on) = box(width:35pt,height:18pt,fill:if on {sea} else {mist}, radius:2.3pt,
      stroke:if on {.56pt+rgb("#66a99d")} else {.32pt+rgb("#cad2dd")})[
      #align(center+horizon,text(fill:if on {teal} else {slate})[$a_#i$])]
  let rows=()
  for j in range(5) {
    rows.push($X_#j$)
    for i in range(1,9){
      rows.push(tile(i, j < i and i<=j+4))
    }
  }
  align(center,grid(columns:(40pt,)+(35pt,)*8,rows:(18pt,)*5,gutter:3pt,align:center+horizon,..rows))
  v(4pt)
  align(center,text(fill:teal)[$ F(X_0) <= F(X_1) <= F(X_2) <= F(X_3) <= F(X_4) $])
}

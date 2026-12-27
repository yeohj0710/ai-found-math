#let network(branches: false) = {
  let ink = rgb("#20435c")
  let teal = rgb("#0e7367")
  let warm = rgb("#a45133")
  let light = rgb("#f1f5f9")
  let put(x,y,it) = place(top+left,dx:x*1pt,dy:y*1pt,it)
  let node(x,y,c,r:3.6) = put(x - r,y - r,circle(radius:r*1pt,fill:c,stroke:.6pt+white))
  let edge(x,y,u,v,c,th:1.1) = put(0,0,line(start:(x*1pt,y*1pt),end:(u*1pt,v*1pt),stroke:th*1pt+c))
  let arrow(x,y,u,v,c,th:1.1,f:.64) = {
    edge(x,y,u,v,c,th:th)
    let a=u - x
    let b=v - y
    let l=calc.sqrt(a*a + b*b)
    let px=x+f*a
    let py=y+f*b
    for d in (-1,1) {
      edge(px,py,px - (4.3*a + d*2.5*b)/l,py - (4.3*b - d*2.5*a)/l,c,th:th)
    }
  }
  let label(x,y,z) = put(x - 34,y,box(width:68pt,align(center,z)))
  box(width:368pt,height:111pt,fill:light,radius:6pt)[
    #set text(font:"New Computer Modern Math",size:11pt,fill:ink)
    #if not branches {
      for (y,j,k) in ((18,1,1),(42,2,2),(66,3,3),(90,4,4)) {
        arrow(69,y,135,54,teal)
        arrow(233,54,299,y,teal,f:.42)
        node(69,y,ink)
        node(299,y,ink)
        label(44,y - 4,$u_(#j)$)
        label(324,y - 4,$v_(#k)$)
      }
      arrow(135,54,233,54,warm,th:1.85)
      node(135,54,warm,r:5)
      node(233,54,warm,r:5)
      label(135,69,$x$)
      label(233,69,$y$)
      label(184,34,$j=2$)
    } else {
      for (y,j) in ((24,$D 2^i$),(89,$D 2^(i+1)$)) {
        arrow(52,56,128,y,teal,f:.53)
        arrow(128,y,240,y,warm,th:1.65)
        arrow(240,y,316,56,teal,f:.5)
        node(128,y,teal)
        node(240,y,teal)
        label(184,y - 16,j)
      }
      label(86,21,$1$)
      label(282,21,$1$)
      arrow(52,56,316,56,ink,th:1.4)
      label(184,40,$N Q$)
      node(52,56,ink,r:5.5)
      node(316,56,ink,r:5.5)
      label(29,51,$x^-$)
      label(339,51,$x^+$)
    }
  ]
}

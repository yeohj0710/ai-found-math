#let transfer() = {
  let ink = rgb("#20435c")
  let teal = rgb("#0e7367")
  let warm = rgb("#a45133")
  let fog = rgb("#f1f5f9")
  let put(x,y,it) = place(top+left,dx:x*1pt,dy:y*1pt,it)
  let dot(x,y,c,rad:3.0) = put(x - rad,y - rad,circle(radius:rad*1pt,fill:c,stroke:.44pt+white))
  let edge(x,y,u,v,c,th:.81) = put(0,0,line(start:(x*1pt,y*1pt),end:(u*1pt,v*1pt),stroke:th*1pt+c))
  let arrow(x,y,d,c) = {
    edge(x - 4*d,y - 2.4,x,y,c,th:1.1)
    edge(x - 4*d,y+2.4,x,y,c,th:1.1)
  }
  let label(x,y,z) = put(x - 20,y,box(width:40pt,align(center,z)))
  box(width:368pt,height:102pt,fill:fog,radius:5pt)[
    #set text(font:"New Computer Modern Math",size:11pt,fill:ink)
    #for (cx,d,i) in ((47,1,1),(321,-1,2)){
      put(cx - 28,23,circle(radius:28pt,stroke:1pt+ink))
      for a in range(1,8){
        dot(cx+d*28*calc.cos(45deg*a),51+28*calc.sin(45deg*a),ink)
      }
      arrow(cx+11,25.3,1,ink)
      label(cx,46,$C_#i$)
    }
    #for (y,d,i) in ((24,1,1),(78,-1,2)){
      for x in (120,184,248){
        put(x - 7,y - 17,rect(width:14pt,height:34pt,radius:6pt,fill:white,stroke:.5pt+rgb("#b9cdd9")))
      }
      for (x,u) in ((75,120),(120,184),(184,248),(248,293)){
        let z = if x==75 {51} else {y}
        let w = if u==293 {51} else {y}
        edge(x,z,u,w,teal,th:1.45)
        let mx = if d==1 {x+.61*(u - x)} else {x+.39*(u - x)}
        if z==w {arrow(mx,y,d,teal)}
      }
      for x in (120,184,248){
        for f in (-10,10){dot(x,y+f,rgb("#8ea8b7"),rad:2.8)}
        dot(x,y,teal,rad:3.55)
      }
    }
    #dot(75,51,warm,rad:4.4)
    #dot(293,51,warm,rad:4.4)
    #label(184,46,$h=3$)
  ]
}

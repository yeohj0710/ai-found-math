#let bridge = {
  let leftc = rgb("#0b6597")
  let rightc = rgb("#a4441e")
  let green = rgb("#00685f")
  let dark = rgb("#182732")
  let shift(x,y,body) = place(top+left, dx:x*1pt,dy:y*1pt,body)
  let label(x,y,body,c:dark) = shift(x - 22,y - 9,box(width:44pt, height:18pt,
    align(center+horizon,text(size:10.8pt, fill:c, body))))
  let dot(x,y,r,c) = shift(x - r,y - r,circle(radius:r*1pt,fill:c))
  let arrow(x,y,w,h,c) = {
    let a = calc.atan2(w,h)
    let l = calc.sqrt(w*w+h*h)
    shift(x,y,rotate(a,origin: left+top,box(width:l*1pt,height:1pt,{
      place(top+left,line(length:(l - 5)*1pt,stroke:1.2pt+c))
      place(top+left,dx:(l - 7)*1pt,dy:-3.5pt,polygon(fill:c,(0pt,0pt),(8pt,3.5pt),(0pt,7pt)))
    })))
  }
  block(width:450pt,height:129pt,{
    shift(6,6,rect(fill:rgb("#eef6fb"),width:114pt,height:48pt,radius:24pt))
    shift(330,6,rect(fill:rgb("#fcf1eb"),width:114pt,height:48pt,radius:24pt))
    label(39,30,[$L_i$],c:leftc)
    label(409,30,[$R_i$],c:rightc)
    dot(87,30,3.3,leftc)
    label(87,16,[$x$],c:leftc)
    dot(363,30,3.3,rightc)
    label(363,16,[$y$],c:rightc)
    arrow(89,34,41,50,leftc)
    arrow(320,83,40,-49,rightc)
    label(87,70,[$< r$],c:leftc)
    label(363,70,[$< r$],c:rightc)
    label(225,29,[$< 3r$],c:green)
    shift(136,42,line(length:178pt,stroke:.8pt+green))
    for x in (136,314) {shift(x,42,line(start:(0pt,-3pt),end:(0pt,3pt),stroke:.8pt+green))}
    let xs=(40,135,225,315,410)
    for j in range(4) {
      let from = xs.at(j)
      let to = xs.at(j+1)
      arrow(from+6,89,to - from - 13,0,if j in (1,2) {green} else {dark})
    }
    for (x,name) in xs.zip(([$p_1$],[$p_t$],[$p_i$],[$p_j$],[$p_h$])) {
      if x==225 {dot(x,89,10,rgb("#c7e6df"))}
      dot(x,89,if x==225 {5} else {3.3},if x==225 {green} else {dark})
      label(x,111,name)
    }
  })
}
#if sys.inputs.at("standalone",default:"0") == "1" {
  set page(width:450pt,height:129pt,margin:0pt)
  set text(font:"Libertinus Serif")
  bridge
}

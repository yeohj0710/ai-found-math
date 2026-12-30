#import "layout.typ": dark, soft, sea, amber, light, linecolor, fonts
#let tags(ko: false) = {
  set text(font: fonts(ko), size: 10pt, fill: dark)
  set par(justify: false)
  let put(x,y,w,content) = place(top+left, dx:x*1pt, dy:y*1pt, block(width:w*1pt, align(center,content)))
  let level(v) = 138 - 15*v
  let token(x,v,c) = {
    place(top+left, dx:(x - 11)*1pt, dy:(level(v) - 11)*1pt,
      circle(radius:11pt, fill:c, stroke:1.5pt+white))
    put(x - 13,level(v) - 4.7,26,text(size:12pt,weight:700,fill:white)[#v])
  }
  let path(a,b,c) = place(top+left, dx:66pt, dy:level(a)*1pt,
    line(end:(316pt,(level(b) - level(a))*1pt), stroke:2.1pt+c))
  block(width:448pt,height:177pt,fill:rgb("#f4f8f9"),radius:6pt)[
    #for (i,head) in (if ko {([출발],[한 번 갱신한 뒤],[도착])} else {([Start],[After one sweep],[Finish])}).enumerate() {
      let x=66+158*i
      put(x - 68,10,136,text(weight:650,fill:soft,head))
      place(top+left,dx:x*1pt,dy:31pt,line(end:(0pt,119pt),stroke:(paint:linecolor,thickness:.85pt,dash:"dashed")))
      put(x - 57,156,114,($2a$, $a+z$, $2z$).at(i))
    }
    #path(0,6,sea)
    #path(4,2,amber)
    #token(66,0,sea)
    #token(382,6,sea)
    #token(66,4,amber)
    #token(382,2,amber)
    #token(224,3,dark)
  ]
}

#let constraint(ko:false) = {
  set text(font: fonts(ko), size:10.25pt, fill:dark)
  set par(justify:false)
  let c1=rgb("#cfeae5")
  let c2=rgb("#fae1c9")
  let idle=rgb("#edf3f5")
  let word(a,b) = if ko {a} else {b}
  table(columns: (2.1fr,1fr,1fr,1fr,1fr,1fr,1fr), align:center+horizon, stroke:1.4pt+white,
    fill:(x,y)=> if x==0 {idle} else if y==0 {dark} else if y==1 and x in (1,2,4) {c1} else if y==2 and x in (2,3,6) {c2} else {idle},
    inset:(x:1pt,y:7pt),
    word([표시 좌표],[Mark]),..range(1,7).map(v=>text(fill:white,weight:600)[#v]),
    text(fill:sea,weight:650,word([첫째 집합],[Set at $u$])),[1],[2],[],[4],[],[],
    text(fill:amber,weight:650,word([둘째 집합],[Set at $v$])),[],[2],[3],[],[],[6],
    text(weight:650,word([목표 행],[Target])),[*1*],[],[*3*],[*4*],[],[])
}
#let crossing(ko:false) = {
  set text(font: fonts(ko),size:10.5pt,fill:dark)
  set par(justify:false)
  let put(x,y,w,content) = place(top+left, dx:x*1pt, dy:y*1pt, block(width:w*1pt,align(center,content)))
  let label(x,y,t,color) = put(x,y,92,text(weight:620,fill:color,t))
  block(width:448pt,height:152pt,fill:rgb("#f6f9fa"),radius:5pt)[
    #place(top+left,dx:184pt,dy:12pt,rect(width:248pt,height:124pt,radius:4pt,fill:rgb("#e0f1ed")))
    #place(top+left,dx:184pt,dy:9pt,line(end:(0pt,133pt),stroke:(paint:sea,thickness:1pt,dash:"dashed")))
    #put(89,13,80,text(weight:630,fill:sea,if ko {[경계 $alpha$]} else {[Cut $alpha$]}))
    #put(215,14,192,text(weight:630,fill:sea,if ko {[호출에 남는 구역]} else {[Region inside the call]}))
    #for (i,desc,color) in ((0, if ko {[이전 입구]} else {[Older entry]},amber),(1, if ko {[최저가 입구]} else {[Best entry]},sea)) {
      let y=54+46*i
      label(6,y - 5,desc,color)
      place(top+left,dx:101pt,dy:y*1pt,line(end:(117pt,0pt),stroke:1.5pt+color))
      place(top+left,dx:96pt,dy:(y - 4)*1pt,circle(radius:4pt,fill:color))
      place(top+left,dx:212pt,dy:(y - 4)*1pt,circle(radius:4pt,fill:color))
      put(221,y - 5,50,if i==0 {[$j+1$]} else {[$j$]})
      place(top+left,dx:273pt,dy:y*1pt,line(end:(39pt,(23 - 46*i)*1pt),stroke:1.4pt+color))
    }
    #place(top+left,dx:307pt,dy:48pt,rect(width:104pt,height:58pt,fill:white,radius:5pt,stroke:.65pt+linecolor))
    #put(312,64,94,if ko {[격자와 끝점 트리]} else {[Grid and final trees]})
    #put(312,82,94,text(size:9.5pt,fill:soft)[$>= K$ #if ko {[정점]} else {[vertices]}])
  ]
}

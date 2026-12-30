#import "layout.typ": dark, soft, sea, amber, linecolor, fonts
#let bands(ko:false) = {
  set text(font:fonts(ko),size:10.5pt,fill:dark)
  set par(justify:false,leading:.52em)
  let tr(a,b) = if ko {a} else {b}
  let mark(x,y,w,body) = place(top+left, dx:x*1pt, dy:y*1pt,
    block(width:w*1pt,align(center,body)))
  let item(x,y,w,h,c) = place(top+left,dx:x*1pt,dy:y*1pt,
    rect(width:w*1pt,height:h*1pt,radius:3pt,fill:c))
  block(width:448pt,height:174pt,fill:rgb("#f2f7f8"),radius:6pt)[
    #mark(3,11,442,text(fill:soft,size:10pt,weight:630,tr([한 칸에 바꿀 좌표의 번호를 표시했습니다.], [Coordinate changed at each transition])))
    #for (y,title,seq,parts) in (
        (36,tr([역순 복귀],[Reversed]), (1,2,3,4,4,3,2,1), ((0,2),(2,4),(6,2))),
        (94,tr([같은 순서],[Repeated]), (1,2,3,4,1,2,3,4), ((0,2),(2,2),(4,2),(6,2)))){
      mark(1,y+7,74,text(weight:620,title))
      for (idx,n) in seq.enumerate(){
        let x=76+38*idx
        let c=if n < 3 {sea} else {amber}
        item(x,y,35,24,if n < 3 {rgb("#d5ede9")} else {rgb("#fbe5d3")})
        mark(x,y+6,35,text(weight:750,size:12.6pt,fill:c)[#n])
      }
      for (a,len) in parts{
        let col=if seq.at(a) < 3 {sea} else {amber}
        item(76+38*a,y+28,38*len - 3,4,col)
      }
      mark(380,y+7,65,text(size:11pt,weight:650)[#parts.len()#h(3pt)#tr([구간],[runs])])
    }
    #mark(6,147,436,text(fill:soft,size:9.85pt,tr([두 좌표 구간은 1, 2와 3, 4입니다. 아래 막대 하나가 연속한 한 구간입니다.],[The bands are {1, 2} and {3, 4}. Each bar spans one run.])))
  ]
}

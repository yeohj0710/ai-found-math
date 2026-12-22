// Independent referee implementation, written from the definitions in sections 2-7 of the PDF only.
// lit: literal codec with a real bit stream. rank: suffix-array cost computation for long inputs.
use std::collections::{BTreeMap,BTreeSet,HashMap,HashSet};
pub type W=Vec<u16>;
const MP:u64=(1<<61)-1;
fn mul(a:u64,b:u64)->u64{let x=(a as u128)*(b as u128);let r=((x>>61) as u64)+((x as u64)&MP);if r>=MP{r-MP}else{r}}
const BASE:u64=911382323_777_131;
fn mix(mut x:u64)->u64{x^=x>>30;x=x.wrapping_mul(0xbf58476d1ce4e5b9);x^=x>>27;x=x.wrapping_mul(0x94d049bb133111eb);x^(x>>31)}
fn whash(w:&[u16])->u64{let mut h=0;for &c in w{h=mul(h,BASE)+(c as u64)+1;if h>=MP{h-=MP}}h}
fn prio(h:u64,seed:u64)->u64{mix(h^mix(seed.wrapping_mul(0x9e3779b97f4a7c15).wrapping_add(77)))}
fn lgp(mut x:u64)->u64{let mut b=0;while x>1{x>>=1;b+=1}b}
// ---------- bits
#[derive(Default)] pub struct Bits{v:Vec<bool>,p:usize}
impl Bits{
 fn put(&mut self,x:u64,n:usize){for i in (0..n).rev(){self.v.push(x>>i&1==1)}}
 fn get(&mut self,n:usize)->u64{let mut x=0;for _ in 0..n{x=x*2+self.v[self.p] as u64;self.p+=1}x}
 fn gam(&mut self,x:u64){assert!(x>0);let b=lgp(x) as usize;self.put(0,b);self.put(x,b+1)}
 fn ungam(&mut self)->u64{let mut b=0;while self.get(1)==0{b+=1}let mut x=1;for _ in 0..b{x=x*2+self.get(1)}x}
}
fn root(d:&[usize])->usize{let m=*d.iter().max().unwrap();let mut k=1;while k<m{k*=2}k}
fn put_rel(b:&mut Bits,d:&[usize],pts:&BTreeSet<Vec<usize>>){
 let mut k=root(d);let q=d.len();
 while k>=2{let mut c:BTreeMap<Vec<usize>,u64>=BTreeMap::new();
  for p in pts{let cell:Vec<usize>=p.iter().map(|x|x/k).collect();let mut i=0;for z in 0..q{if (p[z]/(k/2))%2==1{i|=1<<z}}*c.entry(cell).or_insert(0)|=1<<i;}
  for (_,m) in c{b.put(m,1<<q)} k/=2;}
}
fn get_rel(b:&mut Bits,d:&[usize])->BTreeSet<Vec<usize>>{
 let mut k=root(d);let q=d.len();let mut cells:BTreeSet<Vec<usize>>=BTreeSet::new();cells.insert(vec![0;q]);
 while k>=2{let mut nx=BTreeSet::new();for c in &cells{let m=b.get(1<<q);for i in 0..1<<q{if m>>i&1==1{nx.insert((0..q).map(|z|c[z]*2+(i>>z&1)).collect::<Vec<_>>());}}}cells=nx;k/=2}
 cells}
// ---------- literal
fn per(w:&[u16],u:usize)->Option<usize>{(1..=u).find(|&v|(0..w.len()-v).all(|i|w[i]==w[i+v]))}
fn selected(p:&[u16],u:usize,seed:u64)->bool{ // patch 6u, start at offset u
 let sh=|o:usize|per(&p[o..o+4*u],u).is_some();
 let s=sh(u); if s!=sh(u-1){return true} if s{return false}
 let pr=|o:usize|prio(whash(&p[o..o+4*u]),seed); let me=pr(u);
 let ok=|r:std::ops::Range<usize>|r.clone().all(|o|o==u||(!sh(o)&&pr(o)>me));
 ok(u..2*u)||ok(1..u+1)}
fn canon(p:&[u16],v:usize)->(W,usize){let rot=|s:usize|(0..v).map(|i|p[(s+i)%v]).collect::<W>();let s=(0..v).min_by_key(|&s|rot(s)).unwrap();(rot(s),(v-s)%v)} // phase of p[0]
struct Groups{reg:BTreeMap<W,(Vec<W>,Vec<W>)>,peri:BTreeMap<W,(Vec<(usize,W)>,Vec<(usize,W)>)>}
fn rv(w:&W)->W{w.iter().rev().cloned().collect()}
fn left_label(w:&[u16],u:usize)->Option<(W,usize,W)>{let b=w.len()-8*u;let p=&w[b..];let v=per(p,u)?;if w[b-1]==p[v-1]{return None}let(c,i)=canon(&p[..v],v);Some((c,i,w[..b].to_vec()))}
fn right_label(w:&[u16],u:usize)->Option<(W,usize,W)>{let h=8*u;let p=&w[..h];let v=per(p,u)?;if w[h]==p[h-v]{return None}let(c,i)=canon(&p[..v],v);Some((c.clone(),(i+h)%v,w[h..].to_vec()))}
fn groups(s:&BTreeSet<W>,u:usize,seed:u64)->Groups{
 let mut g=Groups{reg:BTreeMap::new(),peri:BTreeMap::new()};let mut memo:HashMap<W,bool>=HashMap::new();
 for w in s{let m=w.len();let b=m-8*u;
  let mut sel=|c:&[u16]|{let p=c[u..7*u].to_vec();*memo.entry(p.clone()).or_insert_with(||selected(&p,u,seed))};
  let c=&w[b..];if sel(c){g.reg.entry(c.to_vec()).or_default().0.push(w[..b].to_vec())}
  let c=&w[..8*u];if sel(c){g.reg.entry(c.to_vec()).or_default().1.push(w[8*u..].to_vec())}
  if let Some((c,i,l))=left_label(w,u){g.peri.entry(c).or_default().0.push((i,l))}
  if let Some((c,e,r))=right_label(w,u){g.peri.entry(c).or_default().1.push((e,r))}}
 for (_,x) in g.reg.iter_mut(){x.0.sort_by_key(rv);x.1.sort()}
 for (_,x) in g.peri.iter_mut(){x.0.sort_by_key(|y|(y.0,rv(&y.1)));x.1.sort()}
 g}
fn spec(t:&[u16],m:usize)->BTreeSet<W>{let mut p=vec![0u16;m];p.extend(t);p.extend(vec![0;m]);p.windows(m).map(|w|w.to_vec()).collect()}
#[derive(Default,Clone,Debug)] pub struct Cost{pub reg:u64,pub flags:u64,pub q:u64,pub tri:u64,pub lab:u64,pub steps:Vec<u64>}
impl Cost{fn tot(&self)->u64{self.reg+self.flags+self.q+self.tri}}
fn enc_step(t:&[u16],s:&BTreeSet<W>,m:usize,u:usize,seed:u64,o:&mut Bits,c:&mut Cost){
 let h=8*u;let b=m-h;let m2=m+6*u;let g=groups(s,u,seed);let pad=2*m2+4*u;
 let mut p=vec![0u16;pad];p.extend(t);p.extend(vec![0;pad]);let st=o.v.len();
 let mut rel:HashMap<&W,BTreeSet<Vec<usize>>>=HashMap::new();
 let li:HashMap<&W,(HashMap<&W,usize>,HashMap<&W,usize>)>=g.reg.iter().map(|(k,x)|(k,(x.0.iter().enumerate().map(|(i,w)|(w,i)).collect(),x.1.iter().enumerate().map(|(i,w)|(w,i)).collect()))).collect();
 for w in p.windows(2*m-h){let k=w[b..b+h].to_vec();if let Some((kk,(l,r)))=li.get_key_value(&k){rel.entry(kk).or_default().insert(vec![l[&w[..b].to_vec()],r[&w[b+h..].to_vec()]]);}}
 for (k,x) in &g.reg{c.lab+=(x.0.len()+x.1.len()) as u64;put_rel(o,&[x.0.len(),x.1.len()],&rel[k])}
 c.reg+=(o.v.len()-st) as u64;
 // runs
 let np=p.len();let mut runs:BTreeMap<W,(BTreeMap<(usize,W),(bool,bool)>,BTreeMap<(usize,W),(bool,bool)>,BTreeSet<((usize,W),(usize,W),usize)>)>=BTreeMap::new();
 for a in 0..=np-m{let w=&p[a..a+m];
  if let Some((cc,i,l))=left_label(w,u){let v=cc.len();let s=a+b;let mut e=s+h;while e<np&&p[e]==p[e-v]{e+=1}
   let r=e-s;let z=runs.entry(cc.clone()).or_default();let long=e==np||r>=m2+v;let f=z.0.entry((i,l.clone())).or_default();if long{f.1=true}else{f.0=true;let ph=(i+r)%v;let rr=p[e..e+b].to_vec();z.2.insert(((i,l),(ph,rr),r/v));}}
  if let Some((cc,e,r))=right_label(w,u){let v=cc.len();let en=a+h;let mut s=a;while s>0&&p[s-1]==p[s-1+v]{s-=1}
   let long=s==0||en-s>=m2+v;let f=runs.entry(cc).or_default().1.entry((e,r)).or_default();if long{f.1=true}else{f.0=true}}}
 assert!(runs.keys().eq(g.peri.keys()));
 for (k,x) in &g.peri{let z=&runs[k];assert_eq!(z.0.len(),x.0.len());assert_eq!(z.1.len(),x.1.len());
  let s0=o.v.len();for l in &x.0{let f=z.0[l];o.put(f.1 as u64,1);o.put(f.0 as u64,1)}for l in &x.1{let f=z.1[l];o.put(f.1 as u64,1);o.put(f.0 as u64,1)}
  c.flags+=(o.v.len()-s0) as u64;
  let al:Vec<_>=x.0.iter().filter(|l|z.0[*l].0).collect();let ar:Vec<_>=x.1.iter().filter(|l|z.1[*l].0).collect();
  assert_eq!(al.is_empty(),ar.is_empty());if al.is_empty(){continue}
  let q=z.2.iter().map(|y|y.2).max().unwrap();let s1=o.v.len();o.gam(q as u64);c.q+=(o.v.len()-s1) as u64;let s2=o.v.len();
  let pts=z.2.iter().map(|y|vec![al.iter().position(|l|**l==y.0).unwrap(),ar.iter().position(|l|**l==y.1).unwrap(),y.2]).collect();
  put_rel(o,&[al.len(),ar.len(),q+1],&pts);c.tri+=(o.v.len()-s2) as u64;}
 c.steps.push((o.v.len()-st) as u64);
}
fn dec_step(s:&BTreeSet<W>,m:usize,u:usize,seed:u64,o:&mut Bits)->BTreeSet<W>{
 let m2=m+6*u;let g=groups(s,u,seed);let mut pool:HashSet<W>=HashSet::new();pool.insert(vec![0;m2]);
 for (k,x) in &g.reg{for y in get_rel(o,&[x.0.len(),x.1.len()]){let mut w=x.0[y[0]].clone();w.extend(k);w.extend(&x.1[y[1]]);pool.insert(w);}}
 for (k,x) in &g.peri{let v=k.len();
  let mut fl=|n:usize|(0..n).map(|_|(o.get(1)==1,o.get(1)==1)).collect::<Vec<_>>();let f0=fl(x.0.len());let f1=fl(x.1.len());
  for (l,f) in x.0.iter().zip(&f0){if f.0{let mut w=l.1.clone();w.extend((0..m2+v).map(|i|k[(l.0+i)%v]));pool.insert(w);}}
  for (r,f) in x.1.iter().zip(&f1){if f.0{let n=m2+v;let mut w:W=(0..n).map(|i|k[(r.0+v*n-n+i)%v]).collect();w.extend(&r.1);pool.insert(w);}}
  let al:Vec<_>=x.0.iter().zip(&f0).filter(|y|y.1.1).map(|y|y.0).collect();let ar:Vec<_>=x.1.iter().zip(&f1).filter(|y|y.1.1).map(|y|y.0).collect();
  if al.is_empty(){continue}let q=o.ungam() as usize;
  for y in get_rel(o,&[al.len(),ar.len(),q+1]){let(l,r)=(al[y[0]],ar[y[1]]);let len=y[2]*v+(r.0+v-l.0)%v;let mut w=l.1.clone();w.extend((0..len).map(|i|k[(l.0+i)%v]));w.extend(&r.1);pool.insert(w);}}
 let mut out=BTreeSet::new();for w in pool{for f in w.windows(m2){out.insert(f.to_vec());}}out}
/// run all steps; force: number of steps to do even if m>=n. Returns costs; panics if any set differs.
pub fn lit(t:&[u16],seed:u64,minsteps:usize)->(Cost,usize){
 let mut o=Bits::default();let mut c=Cost::default();let mut s=spec(t,24);let(mut m,mut u,mut k)=(24,1,0);
 while m<t.len()||k<minsteps{enc_step(t,&s,m,u,seed,&mut o,&mut c);let d=dec_step(&s,m,u,seed,&mut o);
  assert_eq!(o.p,o.v.len(),"field boundary");m+=6*u;assert!(d==spec(t,m),"spectrum mismatch m={} t={:?}",m,t);s=d;k+=1;if m==48*u{u*=2}}
 if m>=t.len()&&!t.is_empty(){let n=t.len();let mut z:HashSet<W>=HashSet::new();for w in &s{for f in w.windows(n){if f.iter().all(|&x|x>0){z.insert(f.to_vec());}}}assert!(z.len()==1&&z.contains(t))}
 (c,k)}
// ---------- rank based
fn sa_lcp(t:&[u16])->(Vec<u32>,Vec<u32>){let n=t.len();
 let mut r:Vec<u32>=t.iter().map(|&x|x as u32+1).collect();let mut sa:Vec<u32>=(0..n as u32).collect();let mut k=1usize;
 let mut keys:Vec<u64>=vec![0;n];let mut first=true;
 loop{for i in 0..n{keys[i]=if first{r[i] as u64}else{(r[i] as u64)<<32|if i+k<n{r[i+k] as u64}else{0}}}
  sa.sort_unstable_by_key(|&i|keys[i as usize]);let mut c=1u32;r[sa[0] as usize]=1;let mut nr=vec![0u32;n];nr[sa[0] as usize]=1;
  for i in 1..n{if keys[sa[i] as usize]!=keys[sa[i-1] as usize]{c+=1}nr[sa[i] as usize]=c}r=nr;if c as usize==n{break}if first{first=false}else{k*=2}}
 let mut lcp=vec![0u32;n];let mut h=0usize;
 for i in 0..n{let ri=r[i] as usize-1;if ri==0{h=0;continue}let j=sa[ri-1] as usize;while i+h<n&&j+h<n&&t[i+h]==t[j+h]{h+=1}lcp[ri]=h as u32;h=h.saturating_sub(1)}
 (sa,lcp)}
struct Rk{t:W,sa:Vec<u32>,lcp:Vec<u32>,rsa:Vec<u32>,rlcp:Vec<u32>,h:Vec<u64>,pw:Vec<u64>}
impl Rk{
 fn new(t:W)->Rk{let(sa,lcp)=sa_lcp(&t);let r=rv(&t);let(rsa,rlcp)=sa_lcp(&r);let mut h=vec![0u64];let mut pw=vec![1u64];for &c in &t{let mut x=mul(*h.last().unwrap(),BASE)+c as u64+1;if x>=MP{x-=MP}h.push(x);pw.push(mul(*pw.last().unwrap(),BASE))}Rk{t,sa,lcp,rsa,rlcp,h,pw}}
 fn hs(&self,a:usize,l:usize)->u64{let x=self.h[a+l]+MP-mul(self.h[a],self.pw[l]);if x>=MP{x-MP}else{x}}
 fn cls(&self,len:usize)->Vec<u32>{cl(&self.sa,&self.lcp,len,self.t.len())}
 fn clb(&self,len:usize)->Vec<u32>{let n=self.t.len();let c=cl(&self.rsa,&self.rlcp,len,n);let mut o=vec![u32::MAX;n+1];for e in 1..=n{o[e]=c[n-e]}o} // word ending at e
}
fn cl(sa:&[u32],lcp:&[u32],len:usize,n:usize)->Vec<u32>{let mut o=vec![u32::MAX;n];let mut c=0;for i in 0..n{if (lcp[i] as usize)<len{c+=1}let p=sa[i] as usize;if p+len<=n{o[p]=c}}o}
fn cells(d:&[usize],pts:&[[usize;3]])->u64{let q=d.len();let mut k=root(d);let mut c=0;let mut v:Vec<[usize;3]>;while k>=2{v=pts.iter().map(|p|[p[0]/k,p[1]/k,p[2]/k]).collect();v.sort_unstable();v.dedup();c+=v.len() as u64*(1<<q);k/=2}c}
pub struct Prep{rk:Rk,pad:usize,n:usize}
pub fn prep(t:&[u16])->Prep{let n=t.len();let pad=n*3/2+200;let mut p=vec![0u16;pad];p.extend(t);p.extend(vec![0;pad]);Prep{rk:Rk::new(p),pad,n}}
fn minrot(s:&[u16])->usize{let n=s.len();let(mut i,mut j,mut k)=(0,1,0);while i<n&&j<n&&k<n{let a=s[(i+k)%n];let b=s[(j+k)%n];if a==b{k+=1}else{if a>b{i+=k+1}else{j+=k+1}if i==j{j+=1}k=0}}i.min(j)}
pub fn rank(p:&Prep,seed:u64)->Cost{
 let rk=&p.rk;let nn=rk.t.len();let mut c=Cost::default();let(mut m,mut u)=(24usize,1usize);
 while m<p.n{let h=8*u;let b=m-h;let m2=m+6*u;let bef=c.tot();
  // status
  let two=rk.cls(2*u);let ns=nn-4*u+1;let mut last:HashMap<u32,usize>=HashMap::new();let mut pr=vec![0u32;ns];
  let mut lastv=vec![usize::MAX;nn+2];let _=&mut last;
  for t in (0..nn-2*u+1).rev(){let k=two[t] as usize;let q=lastv[k];if t<ns&&q!=usize::MAX&&q-t<=u{let w=q-t;if rk.hs(t,4*u-w)==rk.hs(t+w,4*u-w){pr[t]=w as u32}}lastv[k]=t}
  let key:Vec<u64>=(0..ns).map(|t|if pr[t]==0{prio(rk.hs(t,4*u),seed)}else{0}).collect();
  let mut sel=vec![false;ns];
  // stretches of nonshort starts
  let mut a=0;while a<ns{if pr[a]>0{a+=1;continue}let mut e=a;while e<ns&&pr[e]==0{e+=1}
   if e-a>=u{ // window minima
    let mut dq:std::collections::VecDeque<usize>=Default::default();
    for t in a..e{while let Some(&x)=dq.back(){if key[x]>key[t]{dq.pop_back();}else{break}}dq.push_back(t);if t+1>=a+u{let s=t+1-u;while dq[0]<s{dq.pop_front();}let x=dq[0];if x==s||x==t{sel[x]=true}}}}
   a=e}
  for t in 1..ns{if (pr[t]>0)!=(pr[t-1]>0){sel[t]=true}}
  let cu=rk.cls(h);let cr=rk.cls(b);let clf=rk.clb(b);
  let lo=p.pad-8*u;let hi=p.pad+p.n+8*u;
  let mut tr:Vec<(u32,u32,u32)>=vec![];
  for t in lo..hi{if sel[t]{let j=t+2*u;tr.push((cu[j-4*u],clf[j-4*u],cr[j+4*u]));}}
  tr.sort_unstable();tr.dedup();let mut i=0;
  while i<tr.len(){let mut e=i;while e<tr.len()&&tr[e].0==tr[i].0{e+=1}
   let mut l:Vec<u32>=tr[i..e].iter().map(|x|x.1).collect();l.dedup();let mut r:Vec<u32>=tr[i..e].iter().map(|x|x.2).collect();r.sort_unstable();r.dedup();c.lab+=(l.len()+r.len()) as u64;
   let pts:Vec<[usize;3]>=tr[i..e].iter().map(|x|[l.binary_search(&x.1).unwrap(),r.binary_search(&x.2).unwrap(),0]).collect();c.reg+=cells(&[l.len(),r.len()],&pts);i=e}
  // runs
  #[derive(Default)] struct Cl{l:BTreeMap<(usize,u32),(bool,bool)>,r:BTreeMap<(usize,u32),(bool,bool)>,x:BTreeSet<((usize,u32),(usize,u32),usize)>}
  let mut cs:HashMap<(usize,u64),Cl>=HashMap::new();
  let mut a=0;while a<ns{if pr[a]==0{a+=1;continue}let mut e=a;while e+1<ns&&pr[e+1]>0{e+=1}let(s,en)=(a,e+4*u);let v=pr[a] as usize;a=e+1;let r=en-s;if r<h{continue}
   let mr=minrot(&rk.t[s..s+v]);let mut w:W=rk.t[s+mr..s+v].to_vec();w.extend(&rk.t[s..s+mr]);let id=(v,whash(&w));let ph=(v-mr)%v;
   let z=cs.entry(id).or_default();let li=s==0;let ri=en==nn;let long=li||ri||r>=m2+v;
   let ll=if li{None}else{Some((ph,clf[s]))};let rl=if ri{None}else{Some(((ph+r)%v,cr[en]))};
   for (x,q) in [(ll,&mut z.l),(rl,&mut z.r)]{if let Some(x)=x{let f=q.entry(x).or_default();if long{f.1=true}else{f.0=true}}}
   if !long{z.x.insert((ll.unwrap(),rl.unwrap(),r/v));}}
  for (_,z) in &cs{c.flags+=2*(z.l.len()+z.r.len()) as u64;if z.x.is_empty(){continue}
   let al:Vec<_>=z.l.iter().filter(|y|y.1.0).map(|y|*y.0).collect();let ar:Vec<_>=z.r.iter().filter(|y|y.1.0).map(|y|*y.0).collect();let q=z.x.iter().map(|y|y.2).max().unwrap();c.q+=2*lgp(q as u64)+1;
   let pts:Vec<[usize;3]>=z.x.iter().map(|y|[al.binary_search(&y.0).unwrap(),ar.binary_search(&y.1).unwrap(),y.2]).collect();c.tri+=cells(&[al.len(),ar.len(),q+1],&pts)}
  c.steps.push(c.tot()-bef);m+=6*u;if m==48*u{u*=2}}
 c}
pub fn delta(p:&Prep)->f64{let n=p.n;let mut cnt=vec![0i64;n+2]; // distinct substrings of T per length, via a separate SA
 let t=&p.rk.t[p.pad..p.pad+n];let(sa,l)=sa_lcp(t);for i in 0..n{let a=l[i] as usize+1;let b=n-sa[i] as usize;if a<=b{cnt[a]+=1;cnt[b+1]-=1}}let mut s=0;let mut d=0f64;for k in 1..=n{s+=cnt[k];d=d.max(s as f64/k as f64)}d}
pub struct Rng(pub u64);impl Rng{pub fn n(&mut self)->u64{self.0=self.0.wrapping_add(0x9e3779b97f4a7c15);mix(self.0)}pub fn b(&mut self,k:usize)->usize{(self.n()%k as u64) as usize}}

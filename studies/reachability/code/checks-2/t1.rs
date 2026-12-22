mod referee;use referee::*;
fn main(){
 // exhaustive small strings: 9 steps (u=1,2 and first u=4) regardless of n
 let mut cnt=0u64;let mut st=0usize;
 for (sig,mx) in [(2usize,11usize),(3,7),(4,5)]{for n in 1..=mx{for x in 0..sig.pow(n as u32){let mut y=x;let t:Vec<u16>=(0..n).map(|_|{let d=y%sig;y/=sig;d as u16+1}).collect();let(_,k)=lit(&t,x as u64%5,7);cnt+=1;st+=k}}}
 println!("exhaustive {} strings, {} steps ok",cnt,st);
 // structured random, checked against rank costs too
 let mut r=Rng(5);let mut c2=0;let mut st2=0;
 for it in 0..1500{let n=25+r.b(if it%10==0{700}else{170});let sig=1+r.b(3);let mut t:Vec<u16>=vec![];
  while t.len()<n{match r.b(5){0=>{let c=1+r.b(sig) as u16;for _ in 0..1+r.b(60){t.push(c)}}
   1=>{let p:Vec<u16>=(0..1+r.b(9)).map(|_|1+r.b(sig) as u16).collect();for i in 0..r.b(120){t.push(p[i%p.len()])}}
   2=>{for _ in 0..r.b(20){t.push(1+r.b(sig) as u16)}}
   3 if t.len()>4=>{let a=r.b(t.len());let l=1+r.b(t.len()-a);let w=t[a..a+l].to_vec();t.extend(w)}
   _ if t.len()>4=>{let a=r.b(t.len());let l=1+r.b(t.len()-a);let mut w=t[a..a+l].to_vec();let k=r.b(l);w[k]=1+r.b(sig) as u16;t.extend(w)}
   _=>{t.push(1)}}}
  t.truncate(n);let sd=it as u64;let(c,k)=lit(&t,sd,0);let p=prep(&t);let d=rank(&p,sd);
  assert_eq!((c.reg,c.flags,c.q,c.tri,c.lab,&c.steps),(d.reg,d.flags,d.q,d.tri,d.lab,&d.steps),"cost mismatch {:?}",t);c2+=1;st2+=k}
 println!("random structured {} strings, {} steps: real decoding ok and both cost programs agree",c2,st2);
}

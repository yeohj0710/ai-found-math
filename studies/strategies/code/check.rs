use std::io::{self,BufRead};
// With the first k tiles, a lists labels by x+y and b gives ranks by x-y.
fn search(s:&[i32],l:i32,k:usize,a:[usize;9],b:[usize;9])->bool {
    let mut x=[0;9];
    let mut y=[0;9];
    for i in 0..k {
        let u=a[i];
        for j in 0..i {
            let v=a[j];
            if b[v]<b[u] {x[u]=x[u].max(x[v]+s[v]);}
            else {y[u]=y[u].max(y[v]+s[v]);}
        }
        if x[u].max(y[u])+s[u]>l {return false;}
    }
    if k==s.len() {return true;}
    for p in 0..=k {
        let mut c=a;
        c.copy_within(p..k,p+1);
        c[p]=k;
        for q in 0..=k {
            let mut d=b;
            for t in &mut d[..k] {if *t>=q {*t+=1;}}
            d[k]=q;
            if search(s,l,k+1,c,d) {return true;}
        }
    }
    false
}
fn main(){
    for line in io::stdin().lock().lines(){
        let row:Vec<i32>=line.unwrap().split_whitespace().map(|w|w.parse().unwrap()).collect();
        let (l,s)=(row[0],&row[1..]);
        assert!(s.len()>=2 && s.len()<=9 && row.iter().all(|&x|x>0 && x<=10000000));
        // Square symmetry puts tile 0 to the left of 1 in the two orders.
        let z=[0,1,2,3,4,5,6,7,8];
        println!("{}",search(s,l,2,z,z) as u8);
    }
}

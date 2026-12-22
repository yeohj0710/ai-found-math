"""Integer branch proof. Units 1/N. Variable order (a,b,c)."""
from math import isqrt
from collections import Counter
N=10**9
P=18058132*10**18
S=585786438
def reason(low,high):
 a,b,c=low
 A,B,C=high
 if A*B*C<=P:return 'product'
 if B<c:return 'order'
 if a+b>S or b+c>S or a+c>S:return 'two disks'
 if b+c>=583000000:return 'analytic'
 def minimum(y):
  return a+isqrt(max(0,(2*(a+y)-N)*N))
 x=N-c-max(b,minimum(b))
 y=N-b-max(c,minimum(c))
 if x<0 or y<0 or x*x+y*y<(b+c)**2:return 'separation'
def run():
 count=Counter(); stack=[((0,0,0),(N//2,)*3,0)];depth=0
 while stack:
  low,high,k=stack.pop()
  r=reason(low,high)
  if r:
   count[r]+=1
   depth=max(depth,k)
   continue
  i=k%3
  if high[i]-low[i]<=1: raise ValueError((low,high))
  m=((high[i]+low[i])//2,)
  stack.append((low,high[:i]+m+high[i+1:],k+1))
  stack.append((low[:i]+m+low[i+1:],high,k+1))
 print(count,depth)
if __name__=='__main__':run()

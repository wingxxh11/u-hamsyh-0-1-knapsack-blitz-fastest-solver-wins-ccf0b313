import sys;import os;from operator import add,itemgetter,mul,ge;from itertools import repeat,accumulate;from bisect import bisect_right,bisect_left;g=(1<<45)-1;d=45;o=itemgetter(0);l=itemgetter(1)
def mitm_small(items,k):
 l=len(items)//2;e=[(0,0)]
 for f,g in items[:l]:e+=[(c,b+g)for a,b in e if(c:=(a+f))<=k]
 d=[(0,0)]
 for f,g in items[l:]:d+=[(c,b+g)for a,b in d if(c:=(a+f))<=k]
 d.sort();m=[];n=[];o=-1
 for i,c in d:
  if c>o:o=c;m.append(i);n.append(c)
 j=0
 for i,c in e:
  p=c+n[bisect_right(m,k-i)-1]
  if p>j:j=p
 return j
def enum_merge_prune(t,u,n=None):
 o=u<<d|g;keys=[0];p=bisect_right;e=False;f=False;h=g;i=0
 for q,r in t:
  keys+=list(map(add,keys,repeat(q<<d|r)));keys.sort();del keys[p(keys,o):]
  if n is not None:
   i+=len(keys)
   if i>n:return None
  if not f and len(keys)>4096:
   f=True;a=-1;j=0
   for c in keys[::len(keys)//1024]:
    b=c&h
    if b>a:a=b;j+=1
   e=j<512
  if e:
   a=-1;l=[];s=l.append
   for c in keys:
    b=c&h
    if b>a:a=b;s(c)
   keys=l
 return keys
def mitm_packed(items,o,w=None):
 p=len(items)//2;q=enum_merge_prune(items[p:],o,w)
 if q is None:return None
 i=[];r=[];c=-1;x=i.append;y=r.append;f=g
 for a in q:
  b=a&f
  if b>c:c=b;x(a>>d);y(b)
 e=enum_merge_prune(items[:p],o,w)
 if e is None:return None
 if len(e)>2048:
  c=-1;s=0
  for a in e[::len(e)//1024]:
   b=a&f
   if b>c:c=b;s+=1
  if s<614:
   c=-1;t=[];z=t.append
   for a in e:
    b=a&f
    if b>c:c=b;z(a)
   e=t
 l=0;n=len(i)-1
 for a in e:
  aa=o-(a>>d)
  while i[n]>aa:n-=1
  u=(a&f)+r[n]
  if u>l:l=u
 return l
def mitm(items,a,b=None):
 if len(items)<=20:return mitm_small(items,a)
 return mitm_packed(items,a,b)
def sort_by_efficiency(items):
 d=sorted(items,key=lambda a:a[1]/a[0],reverse=True);b=[a[0]for a in d];c=[a[1]for a in d]
 if len(b)>1 and(not all(map(ge,map(mul,c,b[1:]),map(mul,c[1:],b)))):
  e=len(b)
  for g in range(e):
   f=False
   for a in range(e-1):
    if c[a]*b[a+1]<c[a+1]*b[a]:b[a],b[a+1]=(b[a+1],b[a]);c[a],c[a+1]=(c[a+1],c[a]);f=True
   if not f:break
 return(b,c)
def improve_incumbent(c,f,z,j,l,q,ac):
 r=len(c)
 for ad in range(ac):
  aa=z-l;a=[a for a in range(r)if j[a]];a.sort(key=lambda a:c[a]);ab=[c[a]for a in a];s=[0]*len(a);t=[0]*len(a);m=None;u=-1
  for b in range(len(a)-1,-1,-1):
   w=f[a[b]]
   if m is None or w<m:m=w;u=b
   s[b]=m;t[b]=u
  o=0;g=-1;h=-1
  for d in range(r):
   if j[d]:continue
   x=c[d]-aa
   if x<=0:
    if f[d]>o:o=f[d];g=d;h=-2
    continue
   b=bisect_left(ab,x)
   if b<len(a):
    y=f[d]-s[b]
    if y>o:o=y;g=d;h=a[t[b]]
  if g<0:break
  if h>=0:j[h]=False;l-=c[h];q-=f[h]
  j[g]=True;l+=c[g];q+=f[g]
  for k in range(r):
   if not j[k]and l+c[k]<=z:j[k]=True;l+=c[k];q+=f[k]
 return q
def pareto(items,af,aa):
 d=[0];e=[0];ab=bisect_right;l=0;ac=len(items)
 for ad,(t,ae)in enumerate(items):
  g=ab(d,af-t);u=list(map(add,d[:g],repeat(t)));m=list(map(add,e[:g],repeat(ae)));x=[];y=[];o=x.append;p=y.append;b=0;c=0;q=len(d);f=-1
  while b<q and c<g:
   h=d[b];r=u[c]
   if h<r:a=e[b];b+=1;s=h
   elif r<h:a=m[c];c+=1;s=r
   else:
    a=e[b];z=m[c]
    if z>a:a=z
    b+=1;c+=1;s=h
   if a>f:f=a;o(s);p(a)
  while b<q:
   a=e[b]
   if a>f:f=a;o(d[b]);p(a)
   b+=1
  while c<g:
   a=m[c]
   if a>f:f=a;o(u[c]);p(a)
   c+=1
  d=x;e=y;l+=q+g
  if l>aa or l+len(d)*(ac-ad-1)>aa*1.25:return None
 return e[-1]
def dp_solve(items,l,n,m):
 if m:d=n;b=[-10**18]*(d+1);b[0]=0;g=[(b,-a)for a,b in items]
 else:d=l;b=[0]*(d+1);g=items
 if d>=256:
  for e,f in g:b[e:]=[b if b>=c+f else c+f for b,c in zip(b[e:],b)]
 else:
  for e,f in g:
   for h in range(d,e-1,-1):
    i=b[h-e]+f
    if i>b[h]:b[h]=i
 if m:
  for j in range(d,-1,-1):
   if b[j]>=-l:return j
  return 0
 return b[d]
def solve_core(b,c):
 d=len(b);f=sum(map(l,b));g=d*(c+1)if c<=4000000 else None;h=d*(f+1)if f<=4000000 else None;a=None
 if g is not None or h is not None:a=min((a for a in(g,h)if a is not None))
 if d<=32:
  if a is None or(1<<(d+1)//2)*8<a:return mitm(b,c)
 if d<=44:
  e=mitm(b,c,a//3 if a is not None else 1000000)
  if e is not None:return e
 if a is None:return pareto(b,c,10**18)
 if a>80000:
  e=pareto(b,c,min(int(a*0.2),2000000))
  if e is not None:return e
 if h is not None and(g is None or h<g):return dp_solve(b,c,f,True)
 return dp_solve(b,c,f,False)
def solve_case(items,h):
 g=len(items)
 if g<=20:return mitm_small(items,h)
 c,d=sort_by_efficiency(items);p=[0]+list(accumulate(c));q=[0]+list(accumulate(d));r=[False]*g;m=0;o=0
 for a in range(g):
  if m+c[a]<=h:r[a]=True;m+=c[a];o+=d[a]
 f=improve_incumbent(c,d,h,r,m,o,20 if g<=300 else 5)if g<=2000 else o;e=bisect_right(p,h)-1;s=h-p[e]
 if q[e]+d[e]*s//c[e]<=f:return f
 t=c[e];u=d[e];x=(q[e]-f)*t+u*s;j=[];v=0;k=0
 for a in range(g):
  if a==e:j.append((c[a],d[a]));continue
  l=d[a]*t-u*c[a]
  if l<0:l=-l
  if l>=x:
   if a<e:v+=c[a];k+=d[a]
  else:j.append((c[a],d[a]))
 y=h-v
 if not j:return f if f>=k else k
 w=k+solve_core(j,y);return f if f>=w else w
def solve_ws(d,f,a):
 if a==0 or not d:return 0
 g=len(d)
 if a>10**12 and sum(d)<=a:return sum(f)
 if a>10**11 and sum([b for b in d if b<=a])<=a:return sum([c for b,c in zip(d,f)if b<=a])
 if a<=4000 and g>=400:
  j=2000 if g>2000 else g;m=[b for b,c in zip(d[:j],f[:j])if b<=a and c>0]
  if len(m)*g//j>=400 and len(set(m))<=64:
   h=[[]for a in range(a+1)]
   for c,p in zip(d,f):
    if c<=a and p>0:h[c].append(p)
   u=sum(map(len,h));i=[(a,h[a])for a in range(1,a+1)if h[a]];q=len(i)
   if q<=64 and u>=20*q:
    r=0;s=0
    for c,b in i:r+=c*len(b);e=a//c;s+=(len(b)if len(b)<e else e)*a
    if r<=a:return sum((sum(a)for b,a in i))
    if s<=2000000:
     from heapq import nlargest;t=[];x=t.append
     for c,b in i:
      e=a//c
      if len(b)>e:b=sorted(b,reverse=True)[:e]if e*8>=len(b)else nlargest(e,b)
      for y in b:x((c,y))
     return dp_solve(t,a,0,False)
 items=[(b,c)for b,c in zip(d,f)if b<=a and c>0]
 if not items:return 0
 if len(items)<=20:return mitm_small(items,a)
 if sum(map(o,items))<=a:return sum(map(l,items))
 return solve_case(items,a)
def main():
 if len(sys.argv)>=3:j=sys.argv[1];g=sys.argv[2]
 else:c=os.listdir('/input')[0];j='/input/'+c;l=c[:-3]if c.endswith('.in')else c;g='/output/'+l+'.out'
 with open(j,'rb')as d:m=d.read()
 b=list(map(int,m.split()))
 if not b:open(g,'w').close();return
 n=b[0];a=1;h=[];k=h.append
 for r in range(n):
  e=b[a];o=b[a+1];a+=2
  if e==0:k(0);continue
  p=b[a:a+2*e:2];q=b[a+1:a+2*e:2];a+=2*e;k(solve_ws(p,q,o))
 with open(g,'w')as d:
  d.write('\n'.join(map(str,h)))
  if h:d.write('\n')
if __name__=='__main__':main()

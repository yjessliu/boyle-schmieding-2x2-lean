# Exact integer check of the final SE certificate (R' = B^(2L) R, S, lag 4L+1) between C = A^T and the
# one-chain-per-row expansion B of sP(s), for every window r (non-strict) up to a bound, on a grid.
import math, sys
def mm(A,B):
    n=len(A); k=len(B); p=len(B[0])
    Bt=list(zip(*B))
    return [[sum(a*b for a,b in zip(A[i],Bt[j])) for j in range(p)] for i in range(n)]
def mpow(A,e):
    n=len(A); R=[[int(i==j) for j in range(n)] for i in range(n)]; P=A
    while e:
        if e&1: R=mm(R,P)
        P=mm(P,P); e>>=1
    return R
def padd(a,b):
    n=max(len(a),len(b)); return [ (a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0) for i in range(n)]
def pev(poly,M):  # poly: coeff list low->high
    n=len(M); acc=[[0]*n for _ in range(n)]
    for c in reversed(poly):
        acc=mm(acc,M); 
        for i in range(n): acc[i][i]+=c
    return acc
def check(t,m,n,Y,rmax=40,strict_only=False):
    d=-(n*Y+m*m+t*m); y=m*m+m+Y
    f=[(n-1)*Y+(t-1)*(m+1)]; f.append(f[0]+y*(t-1))
    for _ in range(rmax+3): f.append(f[-1]+y*f[-2])
    C=[[-m,n],[Y,t+m]]
    out=[]
    for r in range(1,rmax+1):
        num=(y-m)*f[r]-m*y*f[r-1]
        assert num%Y==0
        kap=num//Y; alpha=f[r]-kap
        assert (y*alpha)%m==0
        gam=y*alpha//m
        if not (kap>=0 and alpha>=0): continue
        if strict_only and not(kap>0 and alpha>0): continue
        L=r+1 if alpha>0 else r
        p=[[[0]*(L+1) for _ in range(2)] for _ in range(2)]
        p[0][0][0]=t-1
        for j in range(r): p[0][0][j+1]=f[j]
        if r+1<=L: p[0][0][r+1]=alpha
        p[0][1][0]=1; p[0][1][1]=m
        p[1][0][r]=kap
        if r+1<=L: p[1][0][r+1]=gam
        p[1][1][0]=1; p[1][1][1]=y
        assert all(c>=0 for i in range(2) for j in range(2) for c in p[i][j])
        N=2*(L+1); idx=lambda i,h: i*(L+1)+h
        B=[[0]*N for _ in range(N)]
        for i in range(2):
            for h in range(L+1):
                if h<L: B[idx(i,h)][idx(i,h+1)]+=1
                for j in range(2): B[idx(i,h)][idx(j,0)]+=p[i][j][h]
        # T^{(h)} as coeff lists
        T=[[[[1 if i==j else 0]] for j in range(2)] for i in range(2)]
        for i in range(2):
            for j in range(2):
                for h in range(L+1):
                    prev=T[i][j][h]; T[i][j].append(padd([0]+prev,[-p[i][j][h]]))
        Q11=T[0][0][L+1]
        # synthetic division by (X+m): Q11 = (X+m) h + rem
        coeffs=Q11[:]; deg=len(coeffs)-1; hq=[0]*deg; carry=0
        for k in range(deg,0,-1):
            carry=coeffs[k]+ (0 if k==deg else 0)
        # do it properly (high to low)
        hi=list(reversed(coeffs)); q=[]; acc=0
        for c in hi:
            acc=acc*(-m)+c; q.append(acc)
        rem=q[-1]; hq=list(reversed(q[:-1]))
        assert rem==n*(-m)**(L+1), (rem, n*(-m)**(L+1))
        eps=[[0,1]]; e1=[[1,0]]
        rho0=mm(eps,mpow(C,L))
        a=mm(mm(eps,C),pev(hq,C)); b=mm(e1,C)
        rho1=[[a[0][k]+(-m)**(L+1)*b[0][k] for k in range(2)]]
        rho=[rho0,rho1]; sig=[[n-1,t-1],[0,1]]
        R=[[0,0] for _ in range(N)]; S=[[0]*N for _ in range(2)]
        for i in range(2):
            for h in range(L+1):
                row=[0,0]
                for j in range(2):
                    v=mm(rho[j],pev(T[i][j][h],C))[0]; row=[row[0]+v[0],row[1]+v[1]]
                R[idx(i,h)]=row
                col=mm(mpow(C,L-h),[[sig[i][0]],[sig[i][1]]])
                S[0][idx(i,h)]=col[0][0]; S[1][idx(i,h)]=col[1][0]
        R2=mm(mpow(B,2*L),R); ell=4*L+1
        assert mm(B,R2)==mm(R2,C); assert mm(S,B)==mm(C,S)
        assert mm(R2,S)==mpow(B,ell); assert mm(S,R2)==mpow(C,ell)
        prim = all(x>0 for row in mpow(B,3*L+3) for x in row)
        out.append((r,L,kap,alpha,prim))
    return out
if __name__!="__main__": raise SystemExit
tot=0; nonprim=[]; zero_cases=0
T_=int(sys.argv[1]) if len(sys.argv)>1 else 6; NY=int(sys.argv[2]) if len(sys.argv)>2 else 20; RM=int(sys.argv[3]) if len(sys.argv)>3 else 12
for t in range(1,T_+1):
 for m in range(1,T_+1):
  for n in range(1,NY+1):
   for Y in range(1,NY+1):
    if (t,n)==(1,1): continue
    d=-(n*Y+m*m+t*m); D=t*t-4*d
    if math.isqrt(D)**2==D: continue
    res=check(t,m,n,Y,rmax=RM)
    for (r,L,k,a,pr) in res:
        tot+=1
        if k==0 or a==0: zero_cases+=1
        if not pr: nonprim.append((t,m,n,Y,r,L,k,a))
print("certificates checked:",tot,"boundary(kappa=0 or alpha=0):",zero_cases,"nonprimitive:",nonprim[:10])

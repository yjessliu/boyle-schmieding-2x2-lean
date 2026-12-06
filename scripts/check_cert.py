# Numeric check of the explicit SE certificate (chain expansion B of sP(s)  <->  C = A^T).
import sympy as sp, itertools, math, sys
X=sp.symbols('X')
def build(t,m,n,Y):
    d=-(n*Y+m*m+t*m); y=m*m+m+Y
    # g: G0=n-1, G1=t-1-m(n-1), G_{j+1}=G_j+y G_{j-1};  g_r = G_{r+1}
    G=[n-1,t-1-m*(n-1)]
    for _ in range(200): G.append(G[-1]+y*G[-2])
    f=[t-1]  # f_{-1}
    f0=(n-1)*Y+(t-1)*(m+1); f=[f0, f0+y*(t-1)]
    for _ in range(200): f.append(f[-1]+y*f[-2])
    for r in range(1,150):
        g_r=G[r+1]; g_r1=G[r+2]
        kap=((y-m)*f[r]-m*y*f[r-1]); assert kap%Y==0; kap//=Y
        assert kap==g_r1
        alpha=f[r]-kap; assert alpha==m*g_r
        if g_r>0 and g_r1>0: break
    gam=y*alpha//m
    L=r+1
    p=[[[0]*(L+1) for _ in range(2)] for _ in range(2)]
    p[0][0][0]=t-1
    for j in range(r): p[0][0][j+1]=f[j]
    p[0][0][r+1]=alpha
    p[0][1][0]=1; p[0][1][1]=m
    p[1][0][r]=kap; p[1][0][r+1]=gam
    p[1][1][0]=1; p[1][1][1]=y
    Pm=sp.Matrix(2,2,lambda i,j: sum(p[i][j][g]*X**g for g in range(L+1)))
    assert sp.expand((sp.eye(2)-X*Pm).det()-(1-t*X+d*X**2))==0
    N=2*(L+1); idx=lambda i,h: i*(L+1)+h
    B=sp.zeros(N,N)
    for i in range(2):
        for h in range(L+1):
            if h<L: B[idx(i,h),idx(i,h+1)]+=1
            for j in range(2): B[idx(i,h),idx(j,0)]+=p[i][j][h]
    C=sp.Matrix([[-m,n],[Y,t+m]])
    # T recursion
    T=[[ [sp.Integer(1 if i==j else 0)] for j in range(2)] for i in range(2)]
    for i in range(2):
        for j in range(2):
            for h in range(L+1): T[i][j].append(sp.expand(X*T[i][j][h]-p[i][j][h]))
    Q=[[T[i][j][L+1] for j in range(2)] for i in range(2)]
    ev=lambda poly,M: sum(((sp.Poly(poly,X).coeff_monomial(X**k))*M**k for k in range(sp.degree(poly,X)+1)), sp.zeros(2,2)) if poly!=0 else sp.zeros(2,2)
    Q11=sp.Poly(Q[0][0],X)
    hq,rem=sp.div(Q11,sp.Poly(X+m,X)); assert rem.as_expr()==n*(-m)**(L+1)
    eps=sp.Matrix([[0,1]]); e1r=sp.Matrix([[1,0]])
    rho=[eps*C**L, eps*C*ev(hq.as_expr(),C)+(-m)**(L+1)*e1r*C]
    sig=[sp.Matrix([n-1,t-1]), sp.Matrix([0,1])]
    R=sp.zeros(N,2); S=sp.zeros(2,N)
    for i in range(2):
        for h in range(L+1):
            R[idx(i,h),:]=sum((rho[j]*ev(T[i][j][h],C) for j in range(2)), sp.zeros(1,2))
            S[:,idx(i,h)]=C**(L-h)*sig[i]
    assert B*R==R*C, "BR"
    assert S*B==C*S, "SB"
    assert S*R==C**(2*L+1), "SR"
    W=B**(2*L)*(R*S-B**(2*L+1)); assert W==sp.zeros(N,N), "W"
    # primitivity
    Bk=B**(3*L+3); assert all(x>0 for x in Bk)
    return r,L,N
for (t,m,n,Y) in [(1,1,3,3),(3,1,2,5),(1,2,2,1),(2,1,1,2),(4,3,2,2),(1,1,2,7),(5,2,3,1)]:
    d=-(n*Y+m*m+t*m); D=t*t-4*d
    if math.isqrt(D)**2==D: print("square",t,m,n,Y); continue
    print((t,m,n,Y), build(t,m,n,Y))

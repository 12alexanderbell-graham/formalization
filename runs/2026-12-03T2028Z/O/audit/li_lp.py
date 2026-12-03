import itertools, numpy as np
from scipy.optimize import linprog
def downsets(n):
    N=1<<n
    # recursive: process sets in increasing popcount order; include S only if all S\{x} included
    order=sorted(range(N), key=lambda s: bin(s).count('1'))
    res=[]
    def rec(idx, cur):
        if idx==N: res.append(frozenset(cur)); return
        s=order[idx]
        rec(idx+1, cur)
        if all((s & ~(1<<x)) in cur for x in range(n) if s>>x&1):
            cur.add(s); rec(idx+1,cur); cur.remove(s)
    rec(0,set()); return res
worst=0; worstcase=None
for n in range(1,6):
    N=1<<n
    D=downsets(n); print(n,len(D),flush=True)
    pc=[bin(s).count('1') for s in range(N)]
    for A in D:
        if not A: continue
        Al=list(A)
        cov=set(a|b for a in Al for b in Al)
        bad=[H for H in range(N) if not any((H & ~c)==0 for c in cov)]
        for p in np.linspace(0.01,0.99,50):
            mu=sum(p**pc[s]*(1-p)**(n-pc[s]) for s in Al)
            if mu<=0.5: continue
            if not bad: continue
            c=[(p/2)**pc[s] for s in range(N)]
            Aub=[[-1.0 if (s & ~H)==0 else 0.0 for s in range(N)] for H in bad]
            r=linprog(c,A_ub=Aub,b_ub=[-1.0]*len(bad),bounds=[(0,None)]*N,method='highs')
            if r.fun>worst: worst=r.fun; worstcase=(n,sorted(Al),p,mu)
    print('n',n,'worst so far',worst,worstcase,flush=True)

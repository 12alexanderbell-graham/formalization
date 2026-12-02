# Run 2026-12-02T1828Z: float scan (scipy), not evidence. See the run README, sections Bottleneck and Next.
import numpy as np
from scipy.integrate import solve_ivp
import sys
beta=float(sys.argv[1]); c=float(sys.argv[2]); L=float(sys.argv[3]) if len(sys.argv)>3 else 10
def rhs(t,y): f,p,q=y; return [p,q,-f*q-beta*(1-p*p)]
def blow(t,y): return abs(y[1])-50
blow.terminal=True
def end(s):
    sol=solve_ivp(rhs,[0,L],[c,0,s],rtol=1e-10,atol=1e-12,events=blow,dense_output=True)
    return sol
prev=None
ss=np.linspace(-6,6,1201)
vals=[]
for s in ss:
    sol=end(s); 
    pe=sol.y[1,-1]; te=sol.t[-1]
    v = (pe-1) if te>=L-1e-9 else (np.sign(pe)*50)
    vals.append(v)
vals=np.array(vals)
for i in range(len(ss)-1):
    if np.sign(vals[i]-0)!=np.sign(vals[i+1]-0) and abs(vals[i])<49 and abs(vals[i+1])<49:
        from scipy.optimize import brentq
        g=lambda s:end(s).y[1,-1]-1
        try:
            r=brentq(g,ss[i],ss[i+1],xtol=1e-13)
        except Exception as e: continue
        sol=end(r); t=np.linspace(0,L,4001); Y=sol.sol(t)
        print("root s=%.10f minq=%.4f minp=%.4f maxp=%.4f q_end=%.2e"%(r,Y[2].min(),Y[1].min(),Y[1].max(),Y[2,-1]))

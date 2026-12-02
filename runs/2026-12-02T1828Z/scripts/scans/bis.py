# Run 2026-12-02T1828Z: float scan (scipy), not evidence. See the run README, sections Bottleneck and Next.
import numpy as np
from scipy.integrate import solve_ivp
import sys
beta=float(sys.argv[1]); c=float(sys.argv[2]); a=float(sys.argv[3]); b=float(sys.argv[4])
def rhs(t,y): f,p,q=y; return [p,q,-f*q-beta*(1-p*p)]
def blow(t,y): return abs(y[1])-20
blow.terminal=True
def run(s): return solve_ivp(rhs,[0,60],[c,0,s],rtol=1e-12,atol=1e-14,events=blow,dense_output=True)
def cls(s): return np.sign(run(s).y[1,-1])
ca,cb=cls(a),cls(b); assert ca!=cb,(ca,cb)
for i in range(60):
    m=(a+b)/2
    if cls(m)==ca: a=m
    else: b=m
s=(a+b)/2; sol=run(s); print("s*=%.15f tend=%.2f"%(s,sol.t[-1]))
for t in np.arange(0,sol.t[-1],0.5):
    y=sol.sol(t); print("%5.2f f=%8.4f p=%8.4f q=%8.4f"%(t,*y))

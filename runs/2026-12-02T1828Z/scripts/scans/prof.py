# Run 2026-12-02T1828Z: float scan (scipy), not evidence. See the run README, sections Bottleneck and Next.
import numpy as np
from scipy.integrate import solve_ivp
from scipy.optimize import brentq
import sys
beta=float(sys.argv[1]); c=float(sys.argv[2]); a=float(sys.argv[3]); b=float(sys.argv[4])
def rhs(t,y): f,p,q=y; return [p,q,-f*q-beta*(1-p*p)]
def blow(t,y): return abs(y[1])-20
blow.terminal=True
def life(s):
    sol=solve_ivp(rhs,[0,40],[c,0,s],rtol=1e-12,atol=1e-13,events=blow,dense_output=True); return sol
# bisection on life maximizing: classify by minp after the first dip? use golden search for max tend
from scipy.optimize import minimize_scalar
r=minimize_scalar(lambda s:-life(s).t[-1],bounds=(a,b),method='bounded',options={'xatol':1e-14})
s=r.x; sol=life(s); print("s*=%.14f tend=%.3f"%(s,sol.t[-1]))
for t in np.arange(0,sol.t[-1],0.5):
    y=sol.sol(t); print("%5.2f f=%8.4f p=%8.4f q=%8.4f"%(t,*y))

# Run 2026-12-02T1828Z: float scan (scipy), not evidence. See the run README, sections Bottleneck and Next.
import numpy as np
from scipy.integrate import solve_ivp
import sys
beta=float(sys.argv[1]); c=float(sys.argv[2])
def rhs(t,y): f,p,q=y; return [p,q,-f*q-beta*(1-p*p)]
def blow(t,y): return abs(y[1])-20
blow.terminal=True
for s in np.linspace(float(sys.argv[3]),float(sys.argv[4]),int(sys.argv[5])):
    sol=solve_ivp(rhs,[0,30],[c,0,s],rtol=1e-11,atol=1e-12,events=blow,dense_output=True)
    t=sol.t[-1]
    T=np.linspace(0,t,3000); Y=sol.sol(T)
    # count sign changes of p-1
    sc=np.sum(np.diff(np.sign(Y[1]-1))!=0)
    print("s=%.5f tend=%.2f p_end=%.4f minp=%.3f maxp=%.3f crossings(p=1)=%d"%(s,t,Y[1,-1],Y[1].min(),Y[1].max(),sc))

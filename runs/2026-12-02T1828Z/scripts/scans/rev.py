# Run 2026-12-02T1828Z: float scan (scipy), not evidence. See the run README, sections Bottleneck and Next.
import numpy as np
from scipy.integrate import solve_ivp
B=-0.1988; Q0=-0.005158
import sys
c=float(sys.argv[1]); w=float(sys.argv[2]); L=float(sys.argv[3])
rhs=lambda t,y:[y[1],y[2],-y[0]*y[2]-B*(1-y[1]**2)]
s=solve_ivp(rhs,[0,L],[c,w,Q0],rtol=1e-12,atol=1e-14,dense_output=True)
for t in [0,0.5,1,2,3,4,5,6,8,10,12,15,20,25,30,40][:]:
    if t<=s.t[-1]:
        y=s.sol(t); print("%5.1f f=%9.5f p=%9.6f q=%10.6f 1-p=%.3e q/(1-p)=%.3f"%(t,*y,1-y[1],y[2]/(1-y[1]+1e-300)))

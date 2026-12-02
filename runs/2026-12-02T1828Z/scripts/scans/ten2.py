# Run 2026-12-02T1828Z: float scan (scipy), not evidence. See the run README, sections Bottleneck and Next.
import numpy as np
from scipy.integrate import solve_ivp
B=-0.1
rhs=lambda t,y:[y[1],y[2],-y[0]*y[2]-B*(1-y[1]**2)]
for s0 in [0.4,0.6,0.8,1.0,1.5,2.0,3.0,5.0]:
    s=solve_ivp(rhs,[0,40],[0,0,s0],rtol=1e-11,atol=1e-13,dense_output=True)
    T=np.linspace(0,s.t[-1],8001); Y=s.sol(T)
    # find last time p crosses 1
    above=Y[1]>1
    print("q0=%.2f tend=%.1f maxp=%.3f p(40)=%.5f q(40)=%.2e minp=%.3f"%(s0,s.t[-1],Y[1].max(),Y[1,-1],Y[2,-1],Y[1].min()))

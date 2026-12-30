"""Compare hulls with and without collinear intermediate vertices through z <= 3*10^7."""
import importlib.util, time
from pathlib import Path
import mpmath as mp
spec=importlib.util.spec_from_file_location('mf', Path('paper3/scripts/make_figure2.py'))
mf=importlib.util.module_from_spec(spec); spec.loader.exec_module(mf)
mp.mp.dps=55
t0=time.time(); st=mf.build_states(30_000_000)
X=[mp.exp(mp.sqrt(s['u'])) for s in st]; Y=[s['rho'] for s in st]
print('built',len(st),round(time.time()-t0,1),flush=True)
def hull(strict):
 h=[]
 for k in range(len(X)):
  while len(h)>=2:
   i,j=h[-2],h[-1]
   lhs=(Y[j]-Y[i])*(X[k]-X[j]); rhs=(Y[k]-Y[j])*(X[j]-X[i])
   if (lhs<rhs) if strict else (lhs<=rhs): h.pop()
   else: break
  h.append(k)
 return h
a=hull(False); print('non-strict',len(a),round(time.time()-t0,1),flush=True)
b=hull(True); print('strict',len(b),'difference',len(b)-len(a),'elapsed',round(time.time()-t0,1),flush=True)
print('extra_count',len(set(b)-set(a)))

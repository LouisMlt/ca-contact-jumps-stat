"""Scan adjacent CA event coordinates for exact or near ties.

Writes nothing and prints the minimum absolute/relative separations through z <= 3*10^7.
"""
import importlib.util, time
from pathlib import Path
import mpmath as mp
spec=importlib.util.spec_from_file_location('mf', Path('paper3/scripts/make_figure2.py'))
mf=importlib.util.module_from_spec(spec); spec.loader.exec_module(mf)
mp.mp.dps=55
t0=time.time(); st=mf.build_states(30_000_000)
print('states',len(st),'build',round(time.time()-t0,1),flush=True)
mins=[]
for tol in ['1e-40','1e-30','1e-20','1e-10','1e-6','1e-3']:
    t=mp.mpf(tol); mins.append((tol,0))
exact=0; minrel=(mp.inf,None); minabs=(mp.inf,None)
for i in range(1,len(st)):
    dz=st[i]['z']-st[i-1]['z']
    if dz==0: exact+=1
    if dz<minabs[0]: minabs=(dz,i)
    if st[i]['z']>0:
        rel=dz/st[i]['z']
        if rel<minrel[0]: minrel=(rel,i)
    for k,(tol,_) in enumerate(mins):
        if dz < mp.mpf(tol): mins[k]=(tol,mins[k][1]+1)
print('exact_equal_adjacent',exact)
print('min_abs',mp.nstr(minabs[0],20),'at',minabs[1], 'states', st[minabs[1]-1]['prime'],st[minabs[1]-1]['b'], st[minabs[1]]['prime'],st[minabs[1]]['b'], 'z',mp.nstr(st[minabs[1]]['z'],20))
print('min_rel',mp.nstr(minrel[0],20),'at',minrel[1])
print('counts_below',mins)
print('elapsed',round(time.time()-t0,1))

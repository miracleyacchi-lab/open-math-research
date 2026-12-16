"""Compare a Narrow28 and an Upper35 graph. This reads manifests only.
Call: python3 dualgraph.py <Narrow graph> <Upper35 graph> <upper assembly directory>.
"""
from pathlib import Path as P
import sys
def need(ok,why):
 if not ok:raise ValueError(why)
def table(p):
 rows=[row.split('  ')for row in p.read_text().splitlines()]
 need(all(y.endswith('.olean') and len(x)==64 for x,y in rows),'malformed checksum')
 t={y.removesuffix('.olean'):x for x,y in rows}
 need(len(t)==len(rows),'duplicate object')
 return t
def graph(p,narrow):
 h=table(p/'PROJECT_OBJECT_SHA256')
 topo=(p/'PROJECT_ORDER').read_text().split()
 need(len(topo)==len(h) and set(topo)==set(h),'not a permutation')
 raw=[row.split('\t')for row in (p/'PROJECT_IMPORTS.tsv').read_text().splitlines()]
 edges={row[0]:(set(row[1].split(',')) if narrow else set(row[1:]))&set(h)for row in raw}
 need(len(raw)==len(edges) and set(edges)==set(h),'duplicated or missing import list')
 seen=set()
 for m in topo:
  need(edges[m]<=seen,'non-topological order '+m)
  seen.add(m)
 return h,edges,topo
def main():
 a,b,c=map(P,sys.argv[1:4])
 nh,ne,no=graph(a,True)
 wh,we,wo=graph(b,False)
 ua=table(c/'ALL_UPPER35_BINARY_SHA256')
 shared=set(wh)&set(nh)
 need((len(nh),len(wh),len(ua),len(shared))==(159,271,163,100),'unexpected module count')
 need(not set(ua)&set(nh) and all(wh[k]==ua[k]for k in ua),'Upper35 object conflict')
 for m in shared:
  need(ne[m]==we[m],'project imports differ '+m)
  need(nh[m]==wh[m],'project objects differ '+m)
 pen=[m for m in wo if m not in nh and m not in ua]
 need(len(pen)==8 and all(m.startswith('Pencil')for m in pen),'unexpected remainder')
 print('PASS 159 narrow, 271 wide. All 100 shared compiled object hashes and project imports coincide.')
 print('Union:',len(nh|wh),'project modules,',sum(map(len,(ne|we).values())),'project edges.')
 print('Of 271 wide: 163 Upper35, 100 shared with narrow, 8 only in the prior Pencil family.')
 for m in pen:print(wh[m]+'  '+m+'.olean')
 print('This is a graph/identity audit, not proof replay.')
if __name__=='__main__':main()

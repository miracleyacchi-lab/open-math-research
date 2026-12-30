#!/usr/bin/env python3
"""Exact original JDirect small-root-priority DAG partition; no Lean.
Provisional mode uses only already-observed census edges and explicitly cannot
produce runnable stage metadata; sealed mode requires actual literal compare
seal and generated-family graph. No assumed imported names.
"""
from pathlib import Path
import argparse,collections,csv,hashlib,importlib.util,json
SHA=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
ROOTS=['FACombo.j13','FACombo.grid_13_13_31_96','FAReal1317.grid_span_13_13_30_94']

def plan(R,out,mode,sealed_graph=None,sealed_graph_sha=None,identity=None,identity_sha=None):
 G=R/'h3-dot-fa-graft2039';P=G/'jdirect-low-three-raw-prep2039-v5';D=G/'jdirect-low-three-roots93-94-96-raw-census2039-v5';S=G/'jdirect-low-three-source-plan2039-v5';I=S/'metadata';pp=G/'uniform-graft-stage-planner-source2039-v1/plan_uniform_exact_dag2039.py'
 assert SHA(P/'RAW-PREP.json')=='62e07273e66130c788bb85b6de1038d12b13fffa17c3134f6c6c260fbbfe7ad7' and SHA(D/'raw.log')=='21181926810a4bcd5c13b7ea23d9c2a85777f29e0ae1cf1fe66788308d9a8f73' and SHA(I/'providers.relative.tsv')=='a6e013975e6c1d5b203320a42c401f15b6a5a6ea22441547b27ed5f08193a262'
 q=json.loads((P/'RAW-PREP.json').read_text());N=q['selected'];A={n:set() for n in N}; assert len(N)==1603 and len(set(r['norm'] for r in N.values()))==1603 and all(r['kind'] in ('theorem','def') for r in N.values())
 for l in (D/'raw.log').read_text().splitlines():
  f=l.split('\t')
  if f[0]=='EDGE' and f[1] in N and f[2] in N and f[1]!=f[2]:A[f[1]].add(f[2])
  assert f[0]!='FAMILY'
 spec=importlib.util.spec_from_file_location('exact_planner',pp);m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m)
 if mode=='sealed':
  assert sealed_graph and sealed_graph_sha and identity and identity_sha and SHA(sealed_graph)==sealed_graph_sha and SHA(identity)==identity_sha
  ident=json.loads(identity.read_text());assert ident['selected_raw_graph_sha256']==sealed_graph_sha and ident['terminal_identity_mismatches']==ident['terminal_identity_pending']==ident['pending_project_names']==ident['reached_original_conflicts']==0 and ident['new_selected_count']==1603 and ident['generated_count']==0 and ident['existing_F_literal_count']==4 and ident['existing_other_literal_count']==11 and ident['remaining_external_count_PENDING_ACTUAL_IMPORT']==905
  N2,gen,A2=m.graph_from_text(sealed_graph.read_text());assert not gen and A2==A and {n:{**r,'provider':str(Path(r['provider']).resolve())} for n,r in N2.items()}==N
  N=N2 # Preserve exact literal routes from actual generated graph for builder.
 else:assert mode=='provisional' and sealed_graph is None and identity is None
 inventory={}
 for z in csv.DictReader((I/'providers.relative.tsv').read_text().splitlines(),delimiter='\t'):
  p=(R/z['object_relative']).resolve();assert p.is_relative_to(R) and p not in inventory and SHA(p)==z['sha256'] and p.stat().st_size==int(z['bytes']);inventory[p]=z
 pb={r['provider']:int(inventory[Path(r['provider']).resolve()]['bytes']) for r in N.values()}; assert set(ROOTS)==set(q['root_names']) and set.union(*(m.closure([n],A) for n in ROOTS))==set(N)
 prev=set();stages=[];summary=[];norms=set();stage_count=0;cohorts=[]
 for root in ROOTS:
  c=m.closure([root],A,prev);old=len(prev);assert root in c
  sub={n:N[n] for n in c};adj={n:A[n]&c for n in c}
  st=m.partition(sub,{},adj,[root],pb,200,50_000_000,64)
  for z in st:
   selected=set(z['selected']);assert m.closure(z['roots'],A,prev)==selected and all(A[n]<=prev|selected for n in selected)
   stage_count+=1;z['stage']=stage_count;z['prior_new_names']=len(prev);z['normalized_names_reused_across_earlier_stages']=len(norms&{N[n]['norm'] for n in selected});assert z['normalized_names_reused_across_earlier_stages']==0 and not selected&prev
   z['cohort_root']=root;prev|=selected;norms|={N[n]['norm'] for n in selected};stages.append(z)
  cohorts.append({'root':root,'new_selected':len(prev)-old,'stages':len(st),'final_stage':stage_count})
 assert prev==set(N) and len(stages)<=64
 out.mkdir(parents=True,exist_ok=False)
 for z in stages:
  j=z['stage'];r={k:v for k,v in z.items() if k not in ('selected','generated','providers')};r['selected_count']=len(z['selected']);r['generated_count']=0;r['provider_count']=len(z['providers']);r['prior_stage_numbers']=list(range(1,j));r['status']=('SOURCE ONLY exact actual raw graph/identity gates, actual strict/K/type preflight still mandatory' if mode=='sealed' else 'PROVISIONAL ONLY, NOT RUNNABLE: actual terminal identity and generated graph pending')
  summary.append(r)
  if mode=='sealed':
   d=out/f'stage-{j:03}';d.mkdir()
   for fn,src in [('roots.txt','roots'),('expected-new.txt','selected'),('generated-extras.txt','generated'),('providers.absolute.txt','providers')]: (d/fn).write_text(''.join(n+'\n' for n in z[src]))
   (d/'providers.relative.sha256').write_text(''.join(f"{inventory[Path(p).resolve()]['sha256']}  {inventory[Path(p).resolve()]['object_relative']}\n" for p in z['providers']))
   (d/'stage-plan.json').write_text(json.dumps(r,indent=2,sort_keys=True)+'\n');(d/'STAGE-SOURCE.sha256').write_text(''.join(f'{SHA(p)}  {p.name}\n' for p in sorted(d.iterdir())))
  else:
   # Diagnostic/provisional root restriction only, not runnable stage files.
   r['selected_names']=z['selected'];r['providers_for_planning']=z['providers']
 report={'status':('SOURCE ONLY actual terminal/family raw graph audited; no actual external preflight or checked stage yet' if mode=='sealed' else 'PROVISIONAL ONLY raw census graph partition. Must compare all 11 DP terminal declarations, generate exact families, independently seal and actual import-preflight each stage. NO runnable stage sources.'),'mode':mode,'graph_sha256':sealed_graph_sha,'inventory_sha256':SHA(I/'providers.relative.tsv'),'roots_sha256':SHA(I/'roots93-94-96.txt'),'terminal_identity_report_sha256':identity_sha,'planner_sha256':SHA(pp),'raw_census_sha256':SHA(D/'raw.log'),'selected_count':len(N),'generated_count':0,'stage_count':len(stages),'max_names':200,'max_provider_bytes':50_000_000,'cohorts':cohorts,'plans':summary}
 (out/('PLAN.json' if mode=='sealed' else 'PROVISIONAL-PLAN.json')).write_text(json.dumps(report,indent=2,sort_keys=True)+'\n');files=sorted(p for p in out.rglob('*') if p.is_file());(out/'SOURCE.sha256').write_text(''.join(f'{SHA(p)}  {p.relative_to(out)}\n' for p in files));print(json.dumps({'status':report['status'],'cohorts':cohorts,'stages':[{'n':z['stage'],'selected':len(z['selected']),'provider_bytes':z['provider_bytes'],'root':z['cohort_root']} for z in stages]},indent=2))

def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('--workspace',type=Path,required=True);p.add_argument('--output',type=Path,required=True);p.add_argument('--phase',choices=['provisional','sealed'],required=True);p.add_argument('--graph',type=Path);p.add_argument('--graph-sha256');p.add_argument('--identity',type=Path);p.add_argument('--identity-sha256');a=p.parse_args();plan(a.workspace.resolve(),a.output.resolve(),a.phase,a.graph,a.graph_sha256,a.identity,a.identity_sha256)
if __name__=='__main__':main()

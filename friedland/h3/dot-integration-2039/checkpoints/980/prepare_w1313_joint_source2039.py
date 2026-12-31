#!/usr/bin/env python3
"""SOURCE ONLY W13x13 original strict/K/type/typeK evidence intake.
No Lean, kernel/import invocation, proof replay, numerical rank evaluation or extraction.
Audit is read-only. Prepare requires explicit immutable root-list approval.
"""
from pathlib import Path
import argparse,hashlib,json,re,shutil,subprocess,sys
H=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
BASE='h3-dot-fa-graft2039/r192-r207-joint-selected-inventory2039-v1/RECIPE.json'
BASE_SHA='c06ee86cdf104f9b730b1cb13ed05d9c3858d66473a1784c00d106bef731db9e'
STAGE='h3-dot-integration-verified/fa-r192-r207-joint-selected-stage001-2039-v1'
STAGE_MAN='UNIFORM-STAGE-ACCEPTED.sha256'
STAGE_MAN_SHA='cc3f6162594b967dbcacc94ce4d5245db036e1b32ad4a4b32302b9914e93f0d5'
STAGE_MOD='SelectedActualFAR192R207Stage0012039.olean'
STAGE_OBJ_SHA='c8a4c1d81024148356addfc0e5abd5688d5106685df038be6b3a7ec390daa36d'
PLAN='FA-W1313-IncidenceSourcePlan2039.json'; PLAN_SHA='ed1f79129161e4ec0f662ca7dc0572d64380d0e138144a04ae2e004eda1fd6df'
DAG='FA-W1313-IncidenceDAGSourceManifest2039.json';DAG_SHA='6db9e78de615b44dc038b81d13e4ca23da6765d8cc7766c9d59286722a4bdf61'
EXPECTED={110:44,111:45,113:48,114:49,115:51,116:52,117:54,118:55,120:58,121:60,122:62,125:68,127:72,128:74,129:77}
TOOL='h3-dot-fa-graft2039/prepare_uniform_selected_graft2039-v4-immutable-pure-roots.py'; TOOL_SHA='39d5157015b2c34245fe1b0721de3020e958f4647ebefb97e963b84f2faa8938'
FLOOR=1717986918

def checked(p,h):
 assert p.is_file() and H(p)==h,(str(p),'SHA mismatch');return p

def verify_manifest(p,h,workspace):
 checked(p,h); result={}
 for line in p.read_text().splitlines():
  m=re.fullmatch(r'([0-9a-f]{64})  (.+)',line);assert m,(p,line)
  hh,n=m.groups();q=(p.parent/n).resolve();assert q.is_relative_to(workspace) and n not in result and q!=p.resolve()
  checked(q,hh);result[n]=hh
 return result

def root_record(R,r,pins=None):
 F=R/'h3-dot-fa-lead';c=EXPECTED[r];mod=f'FAV24R{r}IncidenceGrid2039';chk='Check'+mod
 p=F/(mod+'.PASS'); t=F/(chk+'.PASS')
 assert p.is_file() and t.is_file(), ('not accepted: missing PASS',r)
 pm=H(p) if pins is None else pins['main_pass_sha256'];tm=H(t) if pins is None else pins['type_pass_sha256']
 x=verify_manifest(p,pm,R);y=verify_manifest(t,tm,R)
 assert set(x)=={mod+s for s in ('.lean','.olean','.strict.log','.strict.stats','.K.log','.K.stats')},r
 assert set(y)=={chk+s for s in ('.lean','.olean','.stats','.log','.K.log','.K.stats')},r
 dag=json.loads(checked(F/DAG,DAG_SHA).read_text());assert x[mod+'.lean']==dag[mod]['sourceSHA'] and y[chk+'.lean']==dag[mod]['typeSHA'],r
 fqn=f'RectangularH3.FA2039S.R{r}Incidence2039.grid_r{r}'
 # Exact existing numeric endpoint source formula: no geometry or residual membership evaluation here.
 assert c==min(12*12-1,r*24//(169-r))
 log=(F/(chk+'.log')).read_text(); mainlog=(F/(mod+'.strict.log')).read_text()
 for s in [log,mainlog]:
  assert not re.search(r'error:|sorryAx|Lean\.ofReduceBool',s),r
  assert re.search(rf"'{re.escape(fqn)}' depends on axioms:\s*\[propext,\s*Classical.choice,\s*Quot.sound\]",s,re.S),(r,'std3 root')
 assert re.search(rf'^grid_r{r} : RectangularH3\.GridSpan 13 13 {c} {r}$',log,re.M),(r,'exact type')
 for n in [mod,chk]:
  assert f'replaying {n}' in (F/(n+'.K.log')).read_text().splitlines(),r
 # The four actual accepted exit statuses must agree with both PASS manifests.
 for n in [mod+'.strict.stats',mod+'.K.stats',chk+'.stats',chk+'.K.stats']:
  field=(F/n).read_text().split();assert len(field)>=4 and field[1]=='0',(r,n,field)
 obj=x[mod+'.olean'];assert pins is None or obj==pins['object_sha256']
 evidence={str((F/n).relative_to(R)):hh for n,hh in {**x,**y}.items()}
 evidence.update({str(p.relative_to(R)):pm,str(t.relative_to(R)):tm})
 return {'root_module':mod,'root_fqn':fqn,'root_type':f'RectangularH3.GridSpan 13 13 {c} {r}','root_source':str((F/(mod+'.lean')).relative_to(R)),'root_source_sha256':x[mod+'.lean'],'root_object':str((F/(mod+'.olean')).relative_to(R)),'root_object_sha256':obj,'actual_root_status':'strict0_K0_exact_type0_typeK0','root_evidence':evidence}

def audit(R):
 F=R/'h3-dot-fa-lead';j=json.loads(checked(F/PLAN,PLAN_SHA).read_text());checked(F/DAG,DAG_SHA)
 assert {z['r']:z['c'] for z in j['schedules']}==EXPECTED
 records=[]; pending=[];bad=[]
 for r in sorted(EXPECTED):
  n=f'FAV24R{r}IncidenceGrid2039'
  if not ((F/(n+'.PASS')).is_file() and (F/('Check'+n+'.PASS')).is_file()):pending.append(r);continue
  try:
   q=root_record(R,r);records.append({'rank':r,'c':EXPECTED[r],'object_sha256':q['root_object_sha256'],'main_pass_sha256':H(F/(n+'.PASS')),'type_pass_sha256':H(F/('Check'+n+'.PASS'))})
  except Exception as e:bad.append({'rank':r,'reason':str(e)})
 return {'scope':'source-only read-only manifest audit; original rank roots only, not selected graft or scope closure','plan_sha256':PLAN_SHA,'dag_sha256':DAG_SHA,'accepted':records,'pending':pending,'invalid':bad}

def prepare(R,a):
 W=a.output.resolve();assert W.is_relative_to(R) and not W.exists();assert a.authorization=='parent-approved-exact-original-w1313-roots-source-only'
 data=json.loads(checked(a.roots_json,a.roots_json_sha256).read_text());assert data['plan_sha256']==PLAN_SHA and data['dag_sha256']==DAG_SHA
 records=data['accepted'];assert records and len(records)==len({q['rank'] for q in records}) and all(q['rank'] in EXPECTED for q in records) and not data.get('invalid')
 F=R/'h3-dot-fa-lead';checked(F/PLAN,PLAN_SHA);checked(F/DAG,DAG_SHA);roots=[]
 for q in records:
  assert q['c']==EXPECTED[q['rank']];roots.append(root_record(R,q['rank'],q))
 J=json.loads(checked(R/BASE,BASE_SHA).read_text());assert len(J['accepted_terminal_stages'])==21 and sum(x['actual_own_names'] for x in J['accepted_terminal_stages'])==4583
 d=R/STAGE;r=verify_manifest(d/STAGE_MAN,STAGE_MAN_SHA,R);assert r[STAGE_MOD]==STAGE_OBJ_SHA
 assert set((d/'stage.status.txt').read_text().splitlines())=={'strict_exit=0','K_exit=0','exact_type_exit=0','exact_type_K_exit=0','raw_identity_exit=0'}
 names=[n for n in (d/'expected-new.txt').read_text().splitlines()+(d/'generated-extras.txt').read_text().splitlines() if n];assert len(names)==len(set(names))==208
 J['accepted_terminal_stages'].append({'label':'R192R207Stage001','stage_dir':STAGE,'manifest':STAGE_MAN,'manifest_sha256':STAGE_MAN_SHA,'object':STAGE_MOD,'expected':'expected-new.txt','generated':'generated-extras.txt','actual_own_names':208,'actual_object_sha256':STAGE_OBJ_SHA})
 assert len(J['accepted_terminal_stages'])==22 and sum(x['actual_own_names'] for x in J['accepted_terminal_stages'])==4791
 J['roots']=roots;J['accepted_original_terminal_names_excluding_F']=4791;J['max_provider_bytes']=100_000_000
 J['status']='W1313 original actual root joint source/header inventory only; exact selected base R219 stages and R192/R207 selected 208, no proof replay.'
 J['w1313_source_plan_sha256']=PLAN_SHA;J['w1313_source_dag_sha256']=DAG_SHA;J['w1313_approved_roots_sha256']=a.roots_json_sha256
 assert shutil.disk_usage(R).free>=FLOOR+8*1024*1024, 'Source inventory disk gate'
 W.mkdir();recipe=W/'RECIPE.json';recipe.write_text(json.dumps(J,indent=2)+'\n');tool=checked(R/TOOL,TOOL_SHA)
 subprocess.run([sys.executable,str(tool),str(R),str(recipe),str(W/'inventory')],check=True)
 I=W/'inventory';C=json.loads((I/'provider-census.json').read_text());assert C['accepted_terminal_names']==4791 and len(C['accepted_terminal_stages'])==22
 assert C['roots']==[x['root_fqn'] for x in roots] and C['provider_bytes']<=100_000_000
 assert C['total_provider_count']<=160,'Provider-count source gate; do not broaden automatically'
 local={};dag=json.loads((F/DAG).read_text())
 for n,q in C['local_source_modules'].items():
  d=(R/q['source']).parent;m=d/(n+'.PASS')
  if not m.is_file():assert n=='SignedSeat2039';m=d/(n+'.checksums')
  z=verify_manifest(m,H(m),R);assert z[n+'.lean']==q['source_sha256'] and z[n+'.olean']==q['object_sha256']
  if n in {r['root_module'] for r in roots}:assert dag[n]['sourceSHA']==q['source_sha256']
  local[n]={'manifest':str(m.relative_to(R)),'sha256':H(m),'source_sha256':q['source_sha256'],'object_sha256':q['object_sha256']}
 (I/'LOCAL-ACTUAL-PROVIDER-MANIFESTS.json').write_text(json.dumps(local,indent=2)+'\n')
 (I/'SOURCE.sha256').write_text(''.join(f'{H(f)}  {f.name}\n' for f in sorted(I.iterdir()) if f.is_file()))
 (W/'SOURCE.sha256').write_text(''.join(f'{H(f)}  {f.relative_to(W)}\n' for f in sorted(W.rglob('*')) if f.is_file()))
 assert shutil.disk_usage(R).free>=FLOOR
 print('SOURCE ONLY actual inventory roots',len(roots),'providers',C['total_provider_count'],'bytes',C['provider_bytes'],'terminal names',4791,'inventory seal',H(I/'SOURCE.sha256'),'outer',H(W/'SOURCE.sha256'))

def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('--workspace',type=Path,required=True);sub=p.add_subparsers(dest='phase',required=True);sub.add_parser('audit');q=sub.add_parser('prepare');q.add_argument('--roots-json',type=Path,required=True);q.add_argument('--roots-json-sha256',required=True);q.add_argument('--output',type=Path,required=True);q.add_argument('--authorization',required=True,choices=['parent-approved-exact-original-w1313-roots-source-only']);a=p.parse_args();R=a.workspace.resolve()
 if a.phase=='audit':print(json.dumps(audit(R),indent=2))
 else:prepare(R,a)
if __name__=='__main__':main()

#!/usr/bin/env python3
"""Source-only exact R192+R207 dual-root provider preparation; fail closed unless both already actual strict/K/type PASS. No Lean/import/proof replay/rank or elimination."""
from pathlib import Path
import argparse,hashlib,json,shutil,subprocess,sys
H=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
p=argparse.ArgumentParser(description=__doc__);p.add_argument('--workspace',type=Path,required=True);p.add_argument('--r207-object-sha256',required=True);p.add_argument('--r207-main-pass-sha256',required=True);p.add_argument('--r207-type-pass-sha256',required=True);p.add_argument('--output',type=Path,required=True);p.add_argument('--authorization',choices=['parent-confirmed-both-original-roots-actual-source-only'],required=True);a=p.parse_args()
R=a.workspace.resolve();G=R/'h3-dot-fa-graft2039';F=R/'h3-dot-fa-lead';V=R/'h3-dot-integration-verified';W=a.output.resolve();assert W.is_relative_to(R) and not W.exists()
def verify(m,pin):
 assert H(m)==pin;rs={}
 for l in m.read_text().splitlines():
  h,n=l.split('  ',1);f=(m.parent/n).resolve();assert f.is_relative_to(R) and n not in rs and H(f)==h;rs[n]=h
 return rs
base=G/'r219-width-dupe-gridbase-source-plan2039-v1/RECIPE.json';assert H(base)=='acb4b1da02d94c158aec01e38febbcc9cc61dcb6a7b4ae5e0c3b6fb079d72555';J=json.loads(base.read_text())
manifest=G/'r219-selected-four-stage-restore-manifest2039-v1/EXACT-R219-FOUR-STAGE-RESTORE.json';assert H(manifest)=='b0d8dc5a94af181d513307d4ea694b482b72a7ae0b445c94b497ee23a78a23b1';K=json.loads(manifest.read_text());assert K['total_unique_actual_names']==439
for s in K['stages']:
 d=R/s['dest'];r=verify(d/s['manifest'],s['manifest_sha256']);assert r[s['module']+'.olean']==s['object_sha256']
 assert set((d/'stage.status.txt').read_text().splitlines())=={'strict_exit=0','K_exit=0','exact_type_exit=0','exact_type_K_exit=0','raw_identity_exit=0'}
 J['accepted_terminal_stages'].append({'label':f"R219Stage{s['stage']:03}",'stage_dir':s['dest'],'manifest':s['manifest'],'manifest_sha256':s['manifest_sha256'],'object':s['module']+'.olean','expected':'expected-new.txt','generated':'generated-extras.txt','actual_own_names':s['own_names'],'actual_object_sha256':s['object_sha256']})
assert len(J['accepted_terminal_stages'])==21 and sum(s['actual_own_names'] for s in J['accepted_terminal_stages'])==4583
source_manifest=F/'FA-R192-R207-IncidenceDAGSourceManifest2039.json';assert H(source_manifest)=='c04391d6bd8a8579b39ffa03666d4ae8c5ddfc92a655cbebbd38e08e94f74626';original_plan=F/'FA-R192-R207-IncidenceSourcePlan2039.json';assert H(original_plan)=='30a4e853abd85a9c29ecc257b159ed56e75f2909af7ae2c22cc505f206e2eeb0';source_doc=json.loads(source_manifest.read_text())
roots=[]
for r,c,source,obj,mpin,tpin in [(192,75,'f1e067d9bab1a1e00a231f0834089fd45d02483df32e452db59c15f2bd741616','08596655de2320398763cbacd3d898d5a2f96505ae423064dc683838be3a816a','9aee067469d47349f149a9725a53b80466e745ecd4906cba5fcdb1cfd34d9fb1','eb44c6ea4c2a9fb32d4761c159deccfb48ff5f5d01ff286c147dda606f3fe716'),(207,100,'100755387e777539bfd156d1058e7b151cbefcd93707ab6012ea5075bf3e86e8',a.r207_object_sha256,a.r207_main_pass_sha256,a.r207_type_pass_sha256)]:
 mod=f'FAV24R{r}IncidenceFinalLocalFill2039';name=f'RectangularH3.FA2039S.R{r}Incidence2039.grid_r{r}';m=F/(mod+'.PASS');tm=F/('Check'+mod+'.PASS');x=verify(m,mpin);y=verify(tm,tpin)
 assert x[mod+'.olean']==obj and x[mod+'.lean']==source and source_doc[mod]['sourceSHA']==source and source_doc[mod]['typeSHA']==y['Check'+mod+'.lean']
 log=(F/('Check'+mod+'.log')).read_text()
 assert f'grid_r{r} : RectangularH3.GridSpan 13 21 {c} {r}' in log
 assert name+"' depends on axioms: [propext, Classical.choice, Quot.sound]" in log
 assert f'replaying {mod}' in (F/(mod+'.K.log')).read_text().splitlines() and f'replaying Check{mod}' in (F/('Check'+mod+'.K.log')).read_text().splitlines()
 roots.append({'root_module':mod,'root_fqn':name,'root_type':f'RectangularH3.GridSpan 13 21 {c} {r}','root_source':str((F/(mod+'.lean')).relative_to(R)),'root_source_sha256':source,'root_object':str((F/(mod+'.olean')).relative_to(R)),'root_object_sha256':obj,'actual_root_status':'strict0_K0_exact_type0_typeK0','root_evidence':{**{str((F/n).relative_to(R)):h for n,h in {**x,**y}.items()},str(m.relative_to(R)):mpin,str(tm.relative_to(R)):tpin}})
J['roots']=roots;J['accepted_original_terminal_names_excluding_F']=4583;J['max_provider_bytes']=100_000_000;J['status']='Actual original R192 and R207 exact unconditional roots from new nonuniform incidence route; source/header inventory only, prior 439 actual R219 selected terminal names, no old original Rank/owner proof replay.'
J['joint_source_manifest_sha256']=H(source_manifest);J['joint_source_plan_sha256']=H(original_plan)
assert shutil.disk_usage(R).free>=1717986918+16*1024*1024;W.mkdir();recipe=W/'RECIPE.json';recipe.write_text(json.dumps(J,indent=2)+'\n')
inventory=W/'inventory';tool=G/'prepare_uniform_selected_graft2039-v4-immutable-pure-roots.py';assert H(tool)=='39d5157015b2c34245fe1b0721de3020e958f4647ebefb97e963b84f2faa8938'
subprocess.run([sys.executable,str(tool),str(R),str(recipe),str(inventory)],check=True)
I=json.loads((inventory/'provider-census.json').read_text());assert I['local_count']==77 and I['original_count']==60 and I['accepted_terminal_names']==4583 and I['total_provider_count']==137
local={}
for n,q in I['local_source_modules'].items():
 d=(R/q['source']).parent;m=d/(n+'.PASS')
 if not m.exists():assert n=='SignedSeat2039';m=d/(n+'.checksums')
 rs=verify(m,H(m));assert rs[n+'.lean']==q['source_sha256'] and rs[n+'.olean']==q['object_sha256']
 if n.startswith(('FAV24R192','FAV24R207')):
  t=d/('Check'+n+'.PASS');typ=verify(t,H(t));assert source_doc[n]['sourceSHA']==q['source_sha256'] and source_doc[n]['typeSHA']==typ['Check'+n+'.lean']
 local[n]={'manifest':str(m.relative_to(R)),'sha256':H(m),'source_sha256':q['source_sha256'],'object_sha256':q['object_sha256']}
(inventory/'LOCAL-ACTUAL-PROVIDER-MANIFESTS.json').write_text(json.dumps(local,indent=2)+'\n')
(inventory/'SOURCE.sha256').write_text(''.join(f'{H(f)}  {f.name}\n' for f in sorted(inventory.iterdir()) if f.is_file()))
(W/'SOURCE.sha256').write_text(''.join(f'{H(f)}  {f.relative_to(W)}\n' for f in sorted(W.rglob('*')) if f.is_file()))
print('SOURCE ONLY joint inventory',I['total_provider_count'],I['provider_bytes'],'manifest',H(inventory/'SOURCE.sha256'),'outer manifest',H(W/'SOURCE.sha256'))

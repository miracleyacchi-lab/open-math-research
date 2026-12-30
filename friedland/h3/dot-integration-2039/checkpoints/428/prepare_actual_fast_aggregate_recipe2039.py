#!/usr/bin/env python3
"""SOURCE metadata only exact original FastCheckV3 soundness roots.
Existing scalar/group and DirectDelta accepted terminals, no original proof
or frozen data evaluation. No raw or Lean in this preparation.
"""
import argparse,json,hashlib,runpy
from pathlib import Path
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
pa=argparse.ArgumentParser();pa.add_argument('--workspace',type=Path,required=True);pa.add_argument('--recipe',type=Path,required=True);pa.add_argument('--authorization',choices=['parent-approved-actual-fast-aggregate-source-header'],required=True);a=pa.parse_args();R=a.workspace.resolve();G=R/'h3-dot-fa-graft2039';D=R/'h3-dot-fa-lead';out=a.recipe;assert out.resolve().is_relative_to(R) and not out.exists()
p=G/'direct-delta-V18-actual-source-header-intake-recipe2039-v1.json';assert sha(p)=='303e9f0e79f4fdc4bbe1aee62c77c3a1e1c5e6c6729fea70314e0a0cda06976e';J=json.loads(p.read_text())
# Exact actual previous direct selected stage (50 new names).
W=R/'h3-dot-integration-verified/fa-direct-delta-selected-stage001-2039-v1'
m=W/'UNIFORM-STAGE-ACCEPTED.sha256';mh='18544836c7c7d6bf28cab38ce5b3758475b9ee2155629b6333ea33c44210a879';assert sha(m)==mh
rows={}
for l in m.read_text().splitlines():
 h,n=l.split('  ',1);f=(W/n).resolve();assert f.is_relative_to(W.resolve()) and n not in rows and sha(f)==h;rows[n]=h
assert set((W/'stage.status.txt').read_text().splitlines())=={'strict_exit=0','K_exit=0','exact_type_exit=0','exact_type_K_exit=0','raw_identity_exit=0'}
obj='SelectedActualFADirectDeltaStage0012039.olean';assert rows[obj]=='a60a96d5e39a4e984e198a0493b11014282eda5f45da2888e474c3d3bd4d9c39'
names=(W/'expected-new.txt').read_text().splitlines()+(W/'generated-extras.txt').read_text().splitlines();assert len(set(names))==50
J['accepted_terminal_stages'].append({'label':'DirectDelta001','stage_dir':str(W.relative_to(R)),'manifest':m.name,'manifest_sha256':mh,'object':obj,'expected':'expected-new.txt','generated':'generated-extras.txt','actual_own_names':50,'actual_object_sha256':rows[obj]})
# The only demanded actual original new roots, no old GridSpan/proof repeat.
receipt=runpy.run_path(str(G/'final-scalar-v16-intake-source2039-v1/prepare_actual_scalar_v16_recipe2039.py'))['original_receipt']
mod='FAV24ScalarFastCheckV32039'
specs=[('RectangularH3.FA2039S.ScalarPacketTable2039.Row.fastCheck_sound','∀ (T : Array Donor) (F : Row), Row.fastCheck T F = true → Row.valid T F'),('RectangularH3.FA2039S.ScalarPacketTable2039.GroupTable.Row.fastCheck_sound','∀ (T : Array GroupTable.Donor) (F : Row), GroupTable.Row.fastCheck T F = true → GroupTable.Row.valid T F')]
roots=[]
for fqn,typ in specs:
 x=receipt(D,mod,fqn,typ)
 assert x['root_object_sha256']=='0a76203086bcf92b5841690373a86fdeca6031d14f2d14e51b2b916ba8362e5c' and x['root_source_sha256']=='f9a148c2c85df17fc63820537ce287fa4df55406ddf3fc4d531b73bdb372564c'
 x['root_object']=str((D/(mod+'.olean')).relative_to(R));x['root_source']=str((D/(mod+'.lean')).relative_to(R));x['root_evidence']={str((D/k).relative_to(R)):v for k,v in x.pop('local_evidence').items()};roots.append(x)
log=(D/('Check'+mod+'.log')).read_text()
assert all(fqn in log for fqn,_ in specs) and 'Row.fastCheck T F = true → Row.valid T F' in log and 'GroupTable.Row.fastCheck T F = true → GroupTable.Row.valid T F' in log
# Source and actual proof receipts of the two new support modules already
# pass in standalone original environment; no additional demanded roots.
support=[]
for mod,h in [('FAV24ScalarFastSeatsV32039','e958da3ba75fc17ce0c57ed66b2842dee1dabaa9e0b32b955d9d9e483da94372'),('FAV24ScalarPacketTotals2039',None)]:
 p=D/(mod+'.PASS');assert p.is_file();entries={}
 for l in p.read_text().splitlines():
  x,n=l.split('  ',1);assert sha(D/n)==x;entries[n]=x
 assert (D/(mod+'.K.log')).read_text().strip()=='replaying '+mod
 assert all((D/(mod+ext)).read_text().split()[1]=='0' for ext in ['.strict.stats','.K.stats'])
 if h:assert entries[mod+'.olean']==h
 support.append({'module':mod,'pass_sha256':sha(p),'object_sha256':entries[mod+'.olean'],'source_sha256':entries[mod+'.lean']})
J['roots']=roots;J['max_provider_bytes']=100_000_000;J['accepted_original_terminal_names_excluding_F']=3949;J['actual_new_support_receipts_NOT_EXTRA_DEMANDED_ROOTS']=support;J['status']='ACTUAL original FastCheckV3 two scalar/group sound roots strict/K/type; SOURCE/HEADER exact delta after all earlier selected terminals. Only new aggregate soundness dependency closure, no original GridSpan or prior pure proof replay, no data evaluation.'
out.write_text(json.dumps(J,indent=2,ensure_ascii=False)+'\n');print(out,sha(out),support)

#!/usr/bin/env python3
"""SOURCE ONLY until scalar/group five selected stages actually accepted.
Reuses every accepted original declaration as terminal for actual DirectV18
root; never reruns base/group raw census or existing proof. No Lean execution.
"""
import argparse,json,hashlib,runpy,re
from pathlib import Path
sha=lambda b:hashlib.sha256(b).hexdigest()
def sealed(p,h):
 b=p.read_bytes();assert sha(b)==h,(p,'SHA');return b
def main():
 ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--workspace',type=Path,required=True);ap.add_argument('--base-stages',type=Path,required=True);ap.add_argument('--base-stages-sha256',required=True);ap.add_argument('--output',type=Path,required=True);ap.add_argument('--authorization',choices=['all-five-base-stages-actual-and-parent-approved-direct-delta-intake'],required=True);n=ap.parse_args();R=n.workspace.resolve();G=R/'h3-dot-fa-graft2039';D=R/'h3-dot-fa-lead';assert n.output.resolve().is_relative_to(R) and not n.output.exists()
 base=G/'uniform-selected-base-recipe2039-v1/ACTUAL-FINAL-SCALAR-GROUP-V16-RECIPE2039.json';J=json.loads(sealed(base,'c2fc3348909f8ca743d204ebf73f1fcb1e9e4ea0223f04285ca96f6de55003e8'));stages=json.loads(sealed(n.base_stages,n.base_stages_sha256));assert len(stages)==5
 own=set();plan=G/'uniform-final-scalar-group-V16-stage-plan-cap200-2039-v1';assert sha((plan/'SOURCE.sha256').read_bytes())=='eb50d9b6e1b7850c605a64cd85148a8dbbc973ad23d6a39d078416f6866c7fa6'
 for i,x in enumerate(stages,1):
  module=f'SelectedActualFAUniformStage{i:03}2039';assert x['module']==module and x['manifest']=='UNIFORM-STAGE-ACCEPTED.sha256';W=(R/x['dir']).resolve();assert W.is_relative_to(R);manifest=W/x['manifest'];m={}
  for line in sealed(manifest,x['manifest_sha256']).decode().splitlines():
   h,name=line.split('  ',1);p=(W/name).resolve();assert p.is_relative_to(W) and name not in m;sealed(p,h);m[name]=h
  assert {'strict_exit=0','K_exit=0','exact_type_exit=0','exact_type_K_exit=0','raw_identity_exit=0'}<=set((W/'stage.status.txt').read_text().splitlines());assert module+'.olean' in m
  expected=(W/'expected-new.txt').read_text().splitlines();generated=(W/'generated-extras.txt').read_text().splitlines();assert len(set(expected+generated))==len(expected+generated);assert not own&set(expected+generated);own|=set(expected+generated)
  S=plan/f'stage-{i:03}';assert (W/'expected-new.txt').read_bytes()==(S/'expected-new.txt').read_bytes() and (W/'generated-extras.txt').read_bytes()==(S/'generated-extras.txt').read_bytes()
  J['accepted_terminal_stages'].append({'label':f'Uniform{i:03}','stage_dir':x['dir'],'manifest':x['manifest'],'manifest_sha256':x['manifest_sha256'],'object':module+'.olean','expected':'expected-new.txt','generated':'generated-extras.txt','actual_own_names':len(expected)+len(generated),'actual_object_sha256':m[module+'.olean']})
 assert len(own)==966
 # Exact direct final actual roots only; first direct Bool row not accepted
 # yet, so no fictitious all_valid root or reevaluation of base/group rows.
 receipt=runpy.run_path(str(G/'final-scalar-v16-intake-source2039-v1/prepare_actual_scalar_v16_recipe2039.py'))['original_receipt'];roots=[]
 specs=[('FAV24ScalarDirectTableBridgeV182039','RectangularH3.FA2039S.ScalarPacketTable2039.DirectTable.grid_of_direct_row','∀ (T : Array Donor) (F : ScalarPacketTable2039.Row), Row.valid T F → GridSpan F.a F.b F.c F.r','3539bc245077dbcd425150ed1dd83123b7718e977bc63640040ab3763aa8af85'),('FAV24ScalarDirectTableV22039','RectangularH3.FA2039S.ScalarPacketTable2039.DirectTable.Row.check_sound','∀ (T : Array Donor) (F : ScalarPacketTable2039.Row), Row.check T F = true → Row.valid T F','c799230c748033dd4c6df4d5869f2aa1d1071c45d0c6a0bbbc3e9fd08d075319')]
 for mod,fqn,typ,h in specs:
  x=receipt(D,mod,fqn,typ);assert x['root_object_sha256']==h;x['root_object']=str((D/(mod+'.olean')).relative_to(R));x['root_source']=str((D/(mod+'.lean')).relative_to(R));x['root_evidence']={str((D/k).relative_to(R)):v for k,v in x.pop('local_evidence').items()};roots.append(x)
 assert 'GridSpan F.a F.b F.c F.r' in (D/'CheckFAV24ScalarDirectTableBridgeV182039.log').read_text()
 map=D/'FA-DirectPlanV16-BridgeV18-immutable-source-DAG.json';mh='3811d2126970de562c9a28758eb9e58ff707fe72b62f3f8b03fb758c45eace4d';sealed(map,mh);J['immutable_module_maps'].append({'path':str(map.relative_to(R)),'sha256':mh})
 J['status']='ACTUAL original direct V18 row GridSpan and pure check_sound; all five earlier scalar/group selected stages exact strict/K/type/raw accepted as terminals. Source/header intake recipe only; no direct selected raw or new proof yet.';J['roots']=roots;J['accepted_original_uniform_terminal_names_excluding_F']=3899;J['prior_uniform_stage_plan_sha256']='eb50d9b6e1b7850c605a64cd85148a8dbbc973ad23d6a39d078416f6866c7fa6';J['prior_uniform_stage_list_sha256']=n.base_stages_sha256;J['max_provider_bytes']=100_000_000
 n.output.write_text(json.dumps(J,indent=2)+'\n');print(n.output,sha(n.output.read_bytes()),'direct demanded roots',len(roots),'prior uniform terminal names',len(own))
if __name__=='__main__':main()

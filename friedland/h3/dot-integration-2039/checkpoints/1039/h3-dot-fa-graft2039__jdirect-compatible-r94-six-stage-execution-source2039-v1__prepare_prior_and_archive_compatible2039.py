#!/usr/bin/env python3
import argparse,json,hashlib,zipfile
from pathlib import Path
p=argparse.ArgumentParser();p.add_argument('--workspace',type=Path,required=True);p.add_argument('--stage',type=int,choices=[4,5,6,7,8,9],required=True);p.add_argument('--mode',choices=['prior','archive'],required=True);p.add_argument('--prior',type=Path,required=True);a=p.parse_args();R=a.workspace.resolve();G=R/'h3-dot-fa-graft2039';I=R/'h3-dot-integration-verified';H=lambda b:hashlib.sha256(b).hexdigest()
counts={4:199,5:200,6:200,7:200,8:200,9:167}
def evidence(i):
 s=f'{i:03}';W=I/f'fa-jdirect-compatible-r94-stage{s}-2039-v1';m=W/'UNIFORM-STAGE-ACCEPTED.sha256'
 assert m.is_file();h=H(m.read_bytes())
 for line in m.read_text().splitlines():
  hh,n=line.split('  ',1);f=(W/n).resolve();assert f.is_relative_to(W) and H(f.read_bytes())==hh
 assert set((W/'stage.status.txt').read_text().splitlines())=={'strict_exit=0','K_exit=0','exact_type_exit=0','exact_type_K_exit=0','raw_identity_exit=0'}
 assert len((W/'expected-new.txt').read_text().splitlines())==counts[i]
 cfg=json.loads((W/'RUN-PLAN.json').read_text());assert cfg['owner_receipt_sha256']=='474e419450a13786afa5d97c041ed177fd8238833db997da8f839bc25da5d557' and cfg['series']=='JDirectCompat'
 assert f'COMPARE_TOTAL\t{counts[i]}\tmismatches=0' in (W/'selected.raw-identity.log').read_text().splitlines()
 return W,{'dir':str(W.relative_to(R)),'module':f'SelectedActualFAJDirectCompatStage{s}2039','manifest':m.name,'manifest_sha256':h}
if a.mode=='prior':
 assert a.prior.resolve().is_relative_to(R) and not a.prior.exists()
 rs=[evidence(i)[1] for i in range(4,a.stage)]
 a.prior.write_text(json.dumps(rs,indent=2)+'\n')
 print('exact prior same-group stages',len(rs),H(a.prior.read_bytes()))
else:
 W,r=evidence(a.stage);Z=G/f'H3_Dot_FA_JDirectCompatibleR94Stage{a.stage:03}Actual2039.zip';assert not Z.exists()
 files=sorted(W.glob('*'))+[a.prior.resolve()];assert all(f.is_file() for f in files)
 with zipfile.ZipFile(Z,'x',compression=zipfile.ZIP_DEFLATED,compresslevel=9) as z:
  for f in files:z.write(f,str(f.relative_to(R)))
 with zipfile.ZipFile(Z) as z:
  assert z.testzip() is None and len(z.namelist())==len(files)
  for f in files:assert z.read(str(f.relative_to(R)))==f.read_bytes()
 obj=W/(r['module']+'.olean')
 print('ACTUAL_CUSTODY',a.stage,r['manifest_sha256'],H(obj.read_bytes()),Z.name,Z.stat().st_size,H(Z.read_bytes()),len(files))

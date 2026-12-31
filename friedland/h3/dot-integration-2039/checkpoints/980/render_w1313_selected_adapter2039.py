#!/usr/bin/env python3
"""SOURCE ONLY. Renders precise guarded row adapters for roots actually selected,
strict/K/exact-type/type-K/raw-identity checked. No Lean or proof work here.
"""
from pathlib import Path
import argparse,hashlib,json,re,sys
H=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
def check(p,h): assert p.is_file() and H(p)==h,(p,'SHA');return p
def read_manifest(p,h,R):
    check(p,h);out={}
    for l in p.read_text().splitlines():
        m=re.fullmatch(r'([0-9a-f]{64})  (.+)',l);assert m;hh,n=m.groups();q=(p.parent/n).resolve();assert q.is_relative_to(R) and n not in out and q!=p.resolve();check(q,hh);out[n]=hh
    return out
p=argparse.ArgumentParser(description=__doc__);p.add_argument('--workspace',type=Path,required=True);p.add_argument('--approved-roots',type=Path,required=True);p.add_argument('--approved-roots-sha256',required=True);p.add_argument('--accepted-stages',type=Path,required=True,help='List of exact dir,module,manifest,manifest_sha256 records in stage order');p.add_argument('--accepted-stages-sha256',required=True);p.add_argument('--output',type=Path,required=True);p.add_argument('--authorization',required=True,choices=['parent-approved-actual-selected-w1313-adapter-source-only']);a=p.parse_args();R=a.workspace.resolve();W=a.output.resolve();assert W.is_relative_to(R) and not W.exists();D=Path(__file__).resolve().parent
J=json.loads(check(a.approved_roots,a.approved_roots_sha256).read_text());records=J['accepted'];assert records and not J['invalid'];ranks={q['rank'] for q in records};assert len(ranks)==len(records)
S=json.loads(check(a.accepted_stages,a.accepted_stages_sha256).read_text());assert S;mods=[];covered=set();seen=set();actual=[]
for i,z in enumerate(S,1):
    d=(R/z['dir']).resolve();assert d.is_relative_to(R);mod=f'SelectedActualFAW1313Stage{i:03}2039';assert z['module']==mod
    m=read_manifest(d/z['manifest'],z['manifest_sha256'],R);assert mod+'.olean' in m and mod+'ExactTypeAudit.olean' in m
    assert {'selected.type.log','selected.raw-identity.log','expected-new.txt','generated-extras.txt','stage.status.txt','imports.txt'}<=m.keys()
    assert set((d/'stage.status.txt').read_text().splitlines())=={'strict_exit=0','K_exit=0','exact_type_exit=0','exact_type_K_exit=0','raw_identity_exit=0'}
    own=set((d/'expected-new.txt').read_text().splitlines()+(d/'generated-extras.txt').read_text().splitlines());assert not own & seen;seen|=own
    imp=(d/'imports.txt').read_text().splitlines();assert set(mods)<=set(imp);mods.append(mod)
    log=(d/'selected.type.log').read_text(); raw=(d/'selected.raw-identity.log').read_text()
    # Demanded roots must have actual independent exact-type/raw identity audit.
    for r in ranks:
        name=f'RectangularH3.FA2039S.R{r}Incidence2039.grid_r{r}'
        if name in own:
            assert r not in covered and f'ROOT EXACT RAW LEVEL/TYPE/VALUE PASS {name}' in log
            assert f'AXIOMS {name} #[propext, Classical.choice, Quot.sound]' in log
            covered.add(r);actual.append({'rank':r,'stage':mod,'source_stage_manifest_sha256':z['manifest_sha256']})
assert covered==ranks,('Uncertified selected root; do not emit adapter',sorted(ranks-covered))
ss=json.loads((D/'SelectedRootSnippets_SOURCE_ONLY.json').read_text());assert ranks<=set(int(k) for k in ss)
base=(D/'FA1313IncidenceSelected2039.lean.in').read_text();base=base.replace('-- @SELECTED_IMPORTS@ (replace ONLY by exact terminal selected stage import(s))','import '+mods[-1]);base=base.replace('-- @ACCEPTED_ROOT_SNIPPETS@','\n\n'.join(ss[str(r)] for r in sorted(ranks)))
assert '@ACCEPTED_ROOT_SNIPPETS@' not in base and '@SELECTED_IMPORTS@' not in base
checksrc='import FA1313IncidenceSelected2039\nopen RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd\nopen RectangularH3.DotFiniteNarrow2039.FA1313IncidenceSelected2039\n'+''.join(f'#check cover{r}2039\n#print axioms cover{r}2039\n#check band{r}2039\n#print axioms band{r}2039\n' for r in sorted(ranks))
W.mkdir();(W/'FA1313IncidenceConditional2039.lean').write_bytes((D/'FA1313IncidenceConditional2039.lean').read_bytes());(W/'FA1313IncidenceSelected2039.lean').write_text(base);(W/'CheckFA1313IncidenceSelected2039.lean').write_text(checksrc);(W/'ADAPTER-SCOPE.json').write_text(json.dumps({'status':'SOURCE ONLY no adapter checked, no width closure','selected_import':mods[-1],'actual_roots':actual,'ranks':sorted(ranks),'approved_roots_sha256':a.approved_roots_sha256,'accepted_stages_sha256':a.accepted_stages_sha256},indent=2)+'\n');(W/'SOURCE.sha256').write_text(''.join(f'{H(x)}  {x.name}\n' for x in sorted(W.iterdir()) if x.is_file()))
print('SOURCE ONLY guarded singleton adapter source',len(ranks),'roots',H(W/'SOURCE.sha256'))

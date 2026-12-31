#!/usr/bin/env python3
"""SOURCE ONLY. Combine immutable Lean bodies with intra-package imports
removed and an explicitly pinned latest actual F-root module/type.
No Lean invocation, no candidate geometry, no unsupported row cut.
"""
import argparse,hashlib,json,re
from pathlib import Path
H=lambda b:hashlib.sha256(b).hexdigest()
def seal(p,h):
 b=p.read_bytes();assert H(b)==h,(p,'SHA');return b
def verify_manifest(p,h):
 base=p.parent.resolve();m={}
 for l in seal(p,h).decode().splitlines():
  hh,n=l.split('  ',1);q=(base/n).resolve();assert q.is_relative_to(base) and n not in m;seal(q,hh);m[n]=hh
 return m
p=argparse.ArgumentParser();p.add_argument('--workspace',type=Path,required=True);p.add_argument('--adapter',type=Path,required=True);p.add_argument('--adapter-manifest-sha256',required=True);p.add_argument('--latest-F-root',type=Path,required=True,help='parent-approved exact JSON module, FQN, FB scope, source/object/type receipt pins');p.add_argument('--latest-F-root-sha256',required=True);p.add_argument('--output',type=Path,required=True);p.add_argument('--authorization',choices=['parent-approved-source-only-F38-combined'],required=True);a=p.parse_args()
R=a.workspace.resolve();B=R/'h3-dot-fa-graft2039';A=a.adapter.resolve();W=a.output.resolve();assert A.is_relative_to(R) and W.is_relative_to(R) and not W.exists()
Q=B/'w1313-current-F-partial-source2039-v1';m=verify_manifest(Q/'SOURCE.sha256','3d488a0a05a1433fa2732ab414be7007206e250d3c1dfa84a856ef6c39d60c8f')
v=verify_manifest(A/'SOURCE.sha256',a.adapter_manifest_sha256);j=json.loads((A/'ADAPTER-SCOPE.json').read_text())
rs=[110,111,113,114,115,116,117,118,120,121,122,125,127,128,129];assert j['ranks']==rs and len(j['actual_roots'])==15 and len(j['selected_imports'])==8
assert j['approved_roots_sha256']=='faffe8e12d2795703b65942640db6c7e57b50de2dba2c64265cf2df91c50310d'
latest=json.loads(seal(a.latest_F_root,a.latest_F_root_sha256))
mod=latest['module'];fqn=latest['theorem_fqn'];fb=latest['FB_scope'];fa=latest['FA_scope']
assert fa=='PostDPFAMinus132113222039'
assert all(re.fullmatch(r'[A-Za-z0-9_.]+',x) for x in [mod,fqn,fb])
assert latest['actual_status']=='strict0_K0_exact_type0_typeK0'
assert latest['exact_type']==f'finite1275 ↔ Box193 {fa} ∧ Box193 {fb}'
for rel,h in latest['evidence'].items():
 x=(R/rel).resolve();assert x.is_relative_to(R);seal(x,h)
assert latest['evidence'], 'actual receipt pins mandatory'
finalname=latest['new_F_theorem_name'];assert re.fullmatch(r'[A-Za-z0-9_]+',finalname)
oldname='finite1275_postDP_rows124125_width13211322_1313rows_partial_trim2039'
srcs=[A/'FA1313IncidenceConditional2039.lean',A/'FA1313IncidenceSelected2039.lean',Q/'FA1313CurrentFPartialTrimBase2039.lean',Q/'FA1313CurrentFPartialTrimFinal2039.lean.in']
extras=latest.get('extra_covers',[])
assert not extras or [x['rank'] for x in extras]==[123,124]
if extras:
 E=B/'w1313-F-optional123124-conditional-source2039-v1'
 verify_manifest(E/'SOURCE.sha256','fa2f4909e2bd99e626bfdc4c9d41a16f662e210cb5e57730caa34ab3125739ba')
 srcs.extend([E/'FA1313CurrentFPartialTrimOptional1231242039.lean',E/'FA1313CurrentFPartialTrimOptional123124Actual2039.lean.in'])
 for x in extras:
  r=x['rank'];assert x['actual_status']=='strict0_K0_exact_type0_typeK0'
  kind=x.get('cover_kind','exact_guarded')
  assert kind in ('exact_guarded','actual_rank_band_123124')
  if kind=='exact_guarded':
   assert x['exact_type']==f'ExactGridRowCover2039 PostDPFA2039 ⟨13,13,{r}⟩'
   x['cover_term']=x['cover_fqn']
  else:
   assert x['exact_type']=='∀ r : Nat, 123 ≤ r → r ≤ 124 → ExactGridRowCover2039 PostDPFA2039 ⟨13,13,r⟩'
   x['cover_term']=f"({x['cover_fqn']} {r} (by decide) (by decide))"
  assert re.fullmatch(r'[A-Za-z0-9_.]+',x['module']) and re.fullmatch(r'[A-Za-z0-9_.]+',x['cover_fqn'])
  assert x['evidence']
  for rel,h in x['evidence'].items():
   pp=(R/rel).resolve();assert pp.is_relative_to(R);seal(pp,h)
 extra_name=latest['new_F40_theorem_name'];assert re.fullmatch(r'[A-Za-z0-9_]+',extra_name)
 old_extra_name='finite1275_postDP_rows124125_width13211322_1313rows_partialPlus123124_trim2039'

internal={'FA1313IncidenceConditional2039','FA1313IncidenceSelected2039','FA1313CurrentFPartialTrimBase2039','FA1313CurrentFPartialTrimFinal2039','FA1313CurrentFPartialTrimOptional1231242039'};imp=[];bodies=[]
for f in srcs:
 lines=f.read_text().splitlines();new=[]
 for l in lines:
  if l.startswith('import '):
   for m in l[7:].split():
    if m=='FA13211322FB124125FinalTrim2039':m=mod
    if m not in internal and m not in imp:imp.append(m)
  else:new.append(l)
 bodies.append('\n'.join(new))
for x in extras:
 if x['module'] not in imp:imp.append(x['module'])
assert set(n for n in imp if n.startswith('SelectedActualFAW1313Stage'))==set(j['selected_imports'])
assert not any('IncidenceGrid2039' in n for n in imp)
main='\n'.join('import '+m for m in imp)+'\n\n'+'\n\n'.join(bodies)+'\n'
# Update only exact latest F theorem and FB scope in the two proof consumers;
# FA guard and all row-cover machinery stay literal. This is not accepting any
# new FB theorem; its actual acceptance receipt is required above.
main=main.replace('finite1275_postDP_rows124125_width13211322_trim2039.trans',fqn+'.trans').replace('PostDPFBMinusRows1241252039',fb).replace(oldname,finalname)
if extras:
 main=main.replace('@ACTUAL_COVER123_FQN@',extras[0]['cover_term']).replace('@ACTUAL_COVER124_FQN@',extras[1]['cover_term']).replace(old_extra_name,extra_name)
assert '@ACCEPTED_ROOT_SNIPPETS@' not in main and '@SELECTED_IMPORTS@' not in main and '@ACTUAL_COVER' not in main
audit=(Q/'FA1313CurrentFPartialTrimFinalType2039.lean.in').read_text().replace('PostDPFBMinusRows1241252039',fb).replace(oldname,finalname)+'\nopen RectangularH3.DotFiniteNarrow2039.FA1313IncidenceSelected2039\n'
cr=[44,45,48,49,51,52,54,55,58,60,62,68,72,74,77]
for r,c in zip(rs,cr):
 f=f'RectangularH3.FA2039S.R{r}Incidence2039.grid_r{r}'
 audit+=f'example : GridSpan 13 13 {c} {r} := {f}\nexample : ExactGridRowCover2039 PostDPFA2039 ⟨13,13,{r}⟩ := cover{r}2039\nexample : RankBandProof2039 PostDPFA2039 13 13 := band{r}2039\n#check @{f}\n#print axioms {f}\n#print axioms cover{r}2039\n#print axioms band{r}2039\n'
audit+=f'example : {latest["exact_type"]} := {fqn}\n#print axioms {fqn}\n'
if extras:
 for x in extras:
  r=x['rank'];f=x['cover_fqn'];term=x['cover_term'];audit+=f'example : ExactGridRowCover2039 PostDPFA2039 ⟨13,13,{r}⟩ := {term}\n#print axioms {f}\n'
 audit+=f'example : finite1275 ↔ Box193 PostDPFAMinus13211322And1313PartialPlus1231242039 ∧ Box193 {fb} := {extra_name}\n#print axioms {extra_name}\n'
W.mkdir();(W/'FA1313CurrentFPartialTrimFinal2039.lean').write_text(main);(W/'FA1313CurrentFPartialTrimFinal2039Type.lean').write_text(audit)
(W/'COMBINED-SOURCE-PROVENANCE.json').write_text(json.dumps({'status':'SOURCE ONLY until strict/K and exact type/typeK','latest_F_root_sha256':a.latest_F_root_sha256,'latest_F_root':latest,'adapter_manifest_sha256':a.adapter_manifest_sha256,'accepted_stages_sha256':j['accepted_stages_sha256'],'source_body_sha256':{str(f.relative_to(R)):H(f.read_bytes()) for f in srcs},'imports':imp,'selected_roots':j['actual_roots'],'removed_literal_window_positions':40 if extras else 38,'still_open_window_positions':[94,98,112,119,126] if extras else [94,98,112,119,123,124,126]},indent=2)+'\n')
(W/'SOURCE.sha256').write_text(''.join(f'{H(f.read_bytes())}  {f.name}\n' for f in sorted(W.iterdir()) if f.is_file()))
print('SOURCE ONLY combined F exact partial',H((W/'SOURCE.sha256').read_bytes()))

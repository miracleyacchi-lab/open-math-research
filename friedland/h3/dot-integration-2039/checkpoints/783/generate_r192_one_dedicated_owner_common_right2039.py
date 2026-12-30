#!/usr/bin/env python3
"""Source-only exact one previously unformed original r192 dedicated owner.
Reuse accepted Owner000 selection and common packed radial right/base fields.
Only new owner-specific supplied-certificate products/quotients, no repeated
radial/selection arithmetic, no elimination or rank/seed search. No Lean.
"""
from pathlib import Path
import argparse,hashlib,json,gzip,re,shutil
SHA=lambda p:hashlib.sha256(p.read_bytes()).hexdigest(); P=1009; L=32; E=81; W=162; A=13; B=21; NS='FACombo.R5.R5ActualR1922039'; PREFIX='R5ActualR192'; CAP=512*1024; DISK=1717986918; RESERVE=16*1024*1024
ALLOWED=set(range(1,19))|set(range(30,49));assert len(ALLOWED)==37
EXTRACT_PIN='2eeb69826ca3cbe6a1de364fb9f96b4a5a9f093f4354aad9770091d300ebdc4d';AUDIT_PIN='5c8a88bec8c0e2f678277d626a3cb09b9b3eaa364d26ffaebdf393e20bd72789';RAW='803ef9b75bc7b3f6d6c312b2fe09c12827ada7e46f4e8a93a4fa5b8d238f685f';GZ='499ce8f563b141dad40baacd1e076a7649b5b9da2480cd1298617bdf49fb7e76'
PRIOR={'projected':'53fe694507871fe09813197ff47a486e89041dc21b19332ca669509c6594df9c','rref':'f8750fc166b68f2327e9491a689f297168d1983511c9b347e7e213c846bc8d95','pure-b1':'f9b071fd21fe72cc88f9e8c54a95a4a493bc714f9e1a3a80710c7324835938d2','pure-b2':'aa76d289da3ca8e0991447ce68d7116f60ee0a009618ee4783e63a40ccf0e314','pure-valid':'8cfbe95de750a8b3c3a14b924652fe20dfbb781d5d4ea8be586b985fd69c1702','join':'b03672afb8ba6f97faac2f58c2a31e79d8f8e8d385409f36e0855367834d17a3'}
UPIN='91130110c5bfe11e6f67158427f40de61e47cb8c40c21f48466e31a2529bfe0e';CHARTPIN='f7013a77cdd807aa2832493eb53bd253110b79a724cfbe0783cd989934274423';CRDIR='R5-r207-Owner001CommonRightSource-2039';CRPIN='65c6d27e12a3c3a76532b23cfc0ec0bdae68797323813621e8c786401e38e486';CRTYPEPIN='513074331a5412504ee89c7016eb053b580f3fc5afc1d2c653fbaad9e4e0e1d6'

def verify(m,h):
 assert SHA(m)==h;d=m.parent.resolve();rs={}
 for line in m.read_text().splitlines():
  s,n=line.split('  ',1);f=(d/n).resolve();assert f.is_relative_to(d) and f!=m.resolve() and n not in rs and SHA(f)==s;rs[n]=s
 return rs

def pack(v,b=P):
 q=0
 for x in reversed(v):assert 0<=int(x)<b;q=q*b+int(x)
 return q

def array(v):return '#['+','.join(str(x) for x in v)+']'
def module(n):return PREFIX+n+'2039'
def packedmod(n):return 'R5Packedr192_'+n+'2039'
def fqn(n):return NS+'.'+n

def audit(m,checks):return '\n'.join(['import '+m]+['#check @'+n for n in checks]+['#print axioms '+n for n in checks])+'\n'

def literal_fields(src):
 lines=src.read_text().splitlines();ans={}
 for nm in ['right','wideRight','base','quotientBase']:
  line=next(x.strip() for x in lines if x.strip().startswith(nm+':='));rhs=line.split(':=',1)[1];ans[nm]=json.loads(rhs[1:]) if rhs.startswith('#[') else int(rhs)
 return ans

def gate(R):
 mem=int(re.search(r'^MemAvailable:\s+(\d+)',Path('/proc/meminfo').read_text(),re.M).group(1));free=shutil.disk_usage(R).free;assert mem>=2097152 and free>=DISK+RESERVE+2*CAP;return mem,free

def load(R):
 G=R/'h3-dot-fa-graft2039';I=G/'r192-fixed-seed-extraction2039-v1';J=G/'r192-fixed-seed-independent-products2039-v1';verify(I/'EXTRACT-ACCEPTED.sha256',EXTRACT_PIN);verify(J/'PRODUCT-AUDIT-ACCEPTED.sha256',AUDIT_PIN);q=json.loads((J/'PRODUCT-AUDIT-RECEIPT.json').read_text());assert q['input_manifest_sha256']==EXTRACT_PIN and q['compressed_sha256']==GZ and q['raw_sha256']==RAW;cert=I/'certificate.json.gz';assert SHA(cert)==GZ
 with gzip.open(cert,'rb') as f:raw=f.read(16*1024*1024+1)
 assert len(raw)==5961397 and hashlib.sha256(raw).hexdigest()==RAW;z=json.loads(raw);assert z['key']==[13,21,75,192,81] and z['prime']==P and z['seed']==z['pass']==1 and len(z['arms'])==81
 return z

def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('--workspace',type=Path,required=True);p.add_argument('--source-manifest-sha256',required=True);p.add_argument('--owner',type=int,required=True);p.add_argument('--authorization',choices=['parent-approved-r192-one-dedicated-owner-source-only']);p.add_argument('--plan-only',action='store_true');a=p.parse_args();i=a.owner;assert i in ALLOWED
 R=a.workspace.resolve();G=R/'h3-dot-fa-graft2039';V=R/'h3-dot-integration-verified';F=R/'h3-dot-fa-lead';S=Path(__file__).resolve().parent;name=f'Owner{i:03d}';O=G/f'r192-owner{i:03d}-common-right-source2039-v1';assert not O.exists() and not (G/f'r192-owner{i:03d}-lazy-source2039-v2').exists();verify(S/'SOURCE.sha256',a.source_manifest_sha256)
 for stage,h in PRIOR.items():verify(V/f'fa-r192-owner000-{stage}-2039-v1'/'R192-OWNER000-STAGE-ACCEPTED.sha256',h)
 verify(V/'fa-r192-owner-uniform-pilot-2039-v2'/'R192-OWNER-UNIFORM-ACCEPTED.sha256',UPIN);verify(V/'fa-r192-actual-physical-radial-join-2039-v2'/'R192-PHYSICAL-RADIAL-ACCEPTED.sha256',CHARTPIN);verify(F/CRDIR/'FAR5PackedRectCommonRight2039.PASS',CRPIN);verify(F/CRDIR/'CheckFAR5PackedRectCommonRight2039.PASS',CRTYPEPIN);assert SHA(F/CRDIR/'FAR5PackedRectCommonRight2039.olean')=='f286983c97e245a452a64693cc7a166951169e994f75e7481be488084b63109d'
 D0=V/'fa-r192-owner000-projected-2039-v1';PM0=packedmod('owner000Projected');assert SHA(D0/(PM0+'.olean'))=='53b753172fb6da8cd509ed761292d8edc7a23c88ee9bc2b2851344efc38c4843';orig0=V/'fa-r192-owner000-pure-b1-2039-v1'/'R5ActualR192Owner000PureData2039.lean';assert SHA(orig0)=='efa59c09466ecace2783a4641e6907fb6f3e3d4f3be3c1c398214b31be44651f'
 mf=json.loads((V/'fa-r192-owner000-join-2039-v1'/'RUN-PLAN.json').read_text());assert mf['prior_stage_manifest_pins']=={k:v for k,v in PRIOR.items() if k!='join'}
 z=load(R);sel=z['arms'][i]['rows'];assert len(sel)==32 and all(o['rows']==z['arms'][0]['rows'] for o in z['arms']);assert sel==[j for j in range(34) if j not in (12,33)]
 common=literal_fields(D0/(PM0+'.lean'));assert len(common['right'])==len(common['wideRight'])==W and common['base']==164766673 and common['quotientBase']==163297
 receipt={'scope':__doc__,'owner':i,'dedicated_only':True,'shared_only_owners_excluded':True,'common_selection_actual_owner000':sel,'all81_literal_selection_equal_readonly':True,'original_source_bundle':'8917ef1bcdb25748f13b47c2538e0851dc4d91e2bfbf75c4e295f1669e4438bb','actual_owner000_prior_stage_manifest_pins':PRIOR,'actual_common_right_pass_pin':CRPIN,'actual_common_right_type_pass_pin':CRTYPEPIN,'actual_uniform_manifest_pin':UPIN,'actual_chart_manifest_pin':CHARTPIN,'actual_extract_manifest_pin':EXTRACT_PIN,'actual_independent_product_manifest_pin':AUDIT_PIN,'input_raw_sha256':RAW,'source_cap_bytes':CAP,'extra_archive_reserve_bytes':CAP,'disk_floor_bytes':DISK,'reserve_bytes':RESERVE}
 if a.plan_only:
  assert a.authorization is None;mem,free=gate(R);receipt.update(mem_at_gate=mem,free_at_gate=free);print(json.dumps(receipt,indent=2));print('SOURCE-ONLY INPUT/SELECTION/DISK GATE PASS; no new product calculation or source emission');return
 assert a.authorization=='parent-approved-r192-one-dedicated-owner-source-only';mem,free=gate(R);receipt.update(mem_at_gate=mem,free_at_gate=free)
 # New owner-only data derivation. No repeated common radial product or selection proof.
 import numpy as np
 def M(x,shape):a0=np.asarray(x,dtype=np.int64).reshape(shape);assert np.all(a0>=0) and np.all(a0<P);return a0
 rr=z['radial'];arm=z['arms'][i];Fmat=M(rr['kernel'],(W,E));coords=list(zip(z['I_b'],z['I_a']));xx=z['Xactive'][i];yy=z['Yactive'][i]
 H=M([[yy[b] if row<A and u==row else xx[u] if row>=A and b==row-A else 0 for b,u in coords] for row in sel],(L,W));assert W*(P-1)**2<2**63;V0=H@Fmat;Q=V0%P;Rmat=M(arm['rref'],(L,E));IV=M(arm['inv'],(L,L));assert arm['rref']==z['dedicated'][i]['A'] and arm['inv']==z['dedicated'][i]['mix'] and 'paper' not in z['dedicated'][i];V1=IV@Q;assert np.array_equal(V1%P,Rmat)
 # Common right source values are READ from accepted Owner000, not re-encoded.
 def vals(v,mod,k,wide):
  m,n=v.shape;quo=v//P;rem=v%P;qb=k*(P-1)+1;base=max(k*(P-1)**2,P*(qb-1)+(P-1))+1;assert np.all(quo<qb)
  out={'rem':[pack(x) for x in rem],'quotient':[pack(x,qb) for x in quo],'wideRem':[pack(x,base) for x in rem],'wideQuotient':[pack(x,base) for x in quo],'base':base,'quotientBase':qb};assert len(wide)==k and all(sum(int(mod[row,j])*wide[j] for j in range(k))==P*out['wideQuotient'][row]+out['wideRem'][row] for row in range(m));return out
 pr=vals(V0,H,W,common['wideRight']);assert pr['base']==common['base'] and pr['quotientBase']==common['quotientBase']
 qb=L*(P-1)+1;base=max(L*(P-1)**2,P*(qb-1)+(P-1))+1;wide1=[pack(x,base) for x in Q];rf=vals(V1,IV,L,wide1);assert rf['base']==base and rf['quotientBase']==qb
 left=[pack(x) for x in H];leftMix=[pack(x) for x in IV]
 # Every main/source body preserved as literal text, exact six per-row scopes.
 PD=module(name+'PureData');PR=module(name+'PureRows');AA=packedmod(name.lower()+'Projected');BB=packedmod(name.lower()+'RREF');OO=module(name);files={}
 def save(m,lines,checks):
  files[m+'.lean']='\n'.join(lines)+'\n';files['Check'+m+'.lean']=audit(m,checks)
 pureheader=lambda im:['import '+x for x in im]+['namespace '+NS];foot=['end '+NS,'']
 data=pureheader(['R5ActualR192Owner000PureData2039'])+[f'def {name}LeftPack : Array Nat := '+array(left),f'''def {name}Nat : Fin 32→Fin 162→Nat :=
  FACombo.R5.originalArmNat2039 1009 13 (fun i=>(Xrows[{i}]!)[i]!) (fun j=>(Yrows[{i}]!)[j]!)
    (fun i=>Owner000SelForward[i.val]!) (fun j=>cellForward[j.val]!%13) (fun j=>cellForward[j.val]!/13)
#print axioms {name}Nat''']+foot
 save(PD,data,[fqn(name+'Nat')])
 lines=pureheader([PD]);chunks=[]
 for lo in range(0,L,6):
  c=min(6,L-lo);tag=f'{lo:03d}';row=f'{name}Row{tag}';chunks.append((lo,c,tag,row));lines += [f'def {row} (i:Fin {c}) : Fin 32 := ⟨{lo}+i.val,by have h:=i.isLt;omega⟩',f'theorem {name}PureWidth{tag} : ∀i:Fin {c},{name}LeftPack[({row} i).val]!<1009^162 := by decide +kernel',f'theorem {name}PureRead{tag} : ∀i:Fin {c},pureEncode192 1009 162 ({name}Nat ({row} i))={name}LeftPack[({row} i).val]! := by decide +kernel',f'#print axioms {name}PureWidth{tag}',f'#print axioms {name}PureRead{tag}']
 for nm,pred in [(name+'PureWidth',f'{name}LeftPack[i.val]!<1009^162'),(name+'PureRead',f'pureEncode192 1009 162 ({name}Nat i)={name}LeftPack[i.val]!')]:
  lines += [f'theorem {nm} : ∀i:Fin 32, {pred} := by','  intro i']
  for lo,c,tag,row in chunks:
   if lo+c<L:lines += [f'  by_cases hr:i.val<{lo+c}',f'  · let j:Fin {c}:=⟨i.val-{lo},by omega⟩',f'    have he:{row} j=i:=Fin.ext (by dsimp [{row},j];omega)',f'    simpa only [he] using {nm}{tag} j']
   else:lines += [f'  let j:Fin {c}:=⟨i.val-{lo},by have h:=i.isLt;omega⟩',f'  have he:{row} j=i:=Fin.ext (by dsimp [{row},j];omega)',f'  simpa only [he] using {nm}{tag} j']
  lines += ['#print axioms '+nm]
 save(PR,lines+foot,[fqn(name+'PureWidth'),fqn(name+'PureRead')])
 # All common fields reference exact accepted Owner000; no repeated common right literals.
 lines=['import FAR5PackedRectCommonRight2039','import '+PM0,'import '+PD,'namespace FACombo.R5','namespace '+AA,'def data : PackedRectLiteral2039 where',f'  left:={fqn(name+"LeftPack")}',f'  right:={PM0}.data.right','  rem:='+array(pr['rem']),'  quotient:='+array(pr['quotient']),f'  wideRight:={PM0}.data.wideRight','  wideRem:='+array(pr['wideRem']),'  wideQuotient:='+array(pr['wideQuotient']),f'  base:={PM0}.data.base',f'  quotientBase:={PM0}.data.quotientBase',f'''theorem data_valid : data.valid 32 81 162 1009 := by
  refine PackedRectLiteral2039.valid_of_common_right2039 data {PM0}.data 32 81 162 1009
    {PM0}.data_valid rfl rfl rfl rfl ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel''','theorem data_sound : data.L 32 162 1009 * data.R 81 162 1009 = data.result 32 81 1009 := data.sound 32 81 162 1009 data_valid','#print axioms data_valid','#print axioms data_sound','end '+AA,'end FACombo.R5','']
 save(AA,lines,['FACombo.R5.'+AA+'.data_valid','FACombo.R5.'+AA+'.data_sound'])
 lines=['import '+AA,'namespace FACombo.R5','namespace '+BB,'def data : PackedRectLiteral2039 where','  left:='+array(leftMix),f'  right:={AA}.data.rem','  rem:='+array(rf['rem']),'  quotient:='+array(rf['quotient']),'  wideRight:='+array(wide1),'  wideRem:='+array(rf['wideRem']),'  wideQuotient:='+array(rf['wideQuotient']),'  base:='+str(rf['base']),'  quotientBase:='+str(rf['quotientBase']),'theorem data_valid : data.valid 32 81 32 1009 := by decide +kernel','theorem data_sound : data.L 32 32 1009 * data.R 81 32 1009 = data.result 32 81 1009 := data.sound 32 81 32 1009 data_valid','#print axioms data_valid','#print axioms data_sound','end '+BB,'end FACombo.R5','']
 save(BB,lines,['FACombo.R5.'+BB+'.data_valid','FACombo.R5.'+BB+'.data_sound'])
 lines=['import R5ActualR192Owner0002039','import '+PR,'import '+AA,'import '+BB,'open Matrix','open RectangularH3.FBOriginalV24','namespace '+NS,'noncomputable section','local instance : Fact (Nat.Prime 1009) := ⟨prime192⟩',f'def {name}Selection : Fin 32↪Arm 13 21 := Owner000Selection',f'def {name}Physical := ownerPhysicalUniform192 {i} Owner000Sel Owner000Sel_ok',f'''theorem {name}Products : {name}Physical*radialW={AA}.data.result 32 81 1009 ∧
    {BB}.data.L 32 32 1009*({name}Physical*radialW)={BB}.data.result 32 81 1009 := by
  apply ownerTwoProducts_uniform192 {i} Owner000Sel Owner000Sel_ok {AA}.data {BB}.data
  · exact {name}PureWidth
  · exact {name}PureRead
  · rfl
  · rfl
  · exact {AA}.data_valid
  · exact {BB}.data_valid''',f'theorem {name}Projected : {name}Physical*radialW={AA}.data.result 32 81 1009 := {name}Products.1',f'def {name}Mix := {BB}.data.L 32 32 1009',f'def {name}PaperA := {BB}.data.result 32 81 1009',f'theorem {name}Mixed : {name}Mix*({name}Physical*radialW)={name}PaperA := {name}Products.2',f'#print axioms {name}Products',f'#print axioms {name}Projected',f'#print axioms {name}Mixed','end','end '+NS,'']
 save(OO,lines,[fqn(name+'Products'),fqn(name+'Projected'),fqn(name+'Mixed')]);assert len(files)==10
 receipt.update({'source_only':True,'new_only_shapes':[[32,162,81],[32,32,81]],'pure_row_chunk_lengths':[6,6,6,6,6,2],'compile_order':[PD,PR,AA,BB,OO],'common_right_literal_repeated':False,'same_source_row_selection_proof_repeated':False,'rref_right_references_projected_rem':True,'source_files':{n:hashlib.sha256(s.encode()).hexdigest() for n,s in files.items()}})
 files['SOURCE-BUNDLE-PLAN.json']=json.dumps(receipt,indent=2)+'\n';nbytes=sum(len(s.encode()) for s in files.values());assert nbytes<=CAP;mem,free=gate(R);O.mkdir()
 try:
  for n,s in sorted(files.items()):assert not (O/n).exists();(O/n).write_text(s)
  out=O/'SOURCE.sha256';out.write_text(''.join(f'{SHA(f)}  {f.name}\n' for f in sorted(O.iterdir()) if f.is_file() and f!=out));assert shutil.disk_usage(R).free>=DISK+RESERVE+CAP;print('SOURCE ONLY',name,'files',len(files),'bytes',nbytes,'manifest',SHA(out),flush=True)
 except BaseException:
  out=O/'SOURCE-BLOCKED.sha256';out.write_text(''.join(f'{SHA(f)}  {f.name}\n' for f in sorted(O.iterdir()) if f.is_file() and f!=out));raise
if __name__=='__main__':main()

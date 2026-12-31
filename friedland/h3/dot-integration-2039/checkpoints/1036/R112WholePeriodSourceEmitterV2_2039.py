#!/usr/bin/env python3
"""SOURCE ONLY R112 whole-period physical linkage emitter.
Uses already sealed R112 candidate packed data, owner joins, actual generic
whole-left-inverse theorem source (must be separately accepted), and original
Repeat plan. Pure integer row checks + actual symbolic field identities.
No rank, product computation, seed, elimination or Lean execution.
"""
from pathlib import Path
import argparse,json,os
from R112PhysicalOwnerSourceEmitter2039 import (
  read_inputs,read_product,Writer,arr,mod,packedmod as packmod,hdr,FOOT,NS,
  TRANSCRIPT_SHA,REPLAY_SHA,MANIFEST_SHA)
from R112PackedValidEmitterV2_2039 import bounded_rows

def fieldhdr(im):
 return ['import '+x for x in im]+['open Matrix','open RectangularH3.FBOriginalV24',
    'namespace '+NS,'noncomputable section','local instance : Fact (Nat.Prime 1009) := ⟨prime112⟩']
def fieldend():return ['end','end '+NS,'']
def name(i):return f'Owner{i:03d}'

def emit_period(w,z,M,packdir,ti,step,group):
 assert ti in (0,1)
 T=M['tests'][ti];n,k,q=T['n'],T['k'],T['q'];m,s=k*24,q*33
 assert (n,k,q,m,s)==[(19,11,8,264,264),(17,10,7,240,231)][ti]
 F=f'Period{ti}';de=list(range(k));sh=list(range(k,n))
 oa=M['ownerCharts']
 AB=read_product(M,packdir,T['wholeAB'],(m,57,s))
 IV=read_product(M,packdir,T['wholeLeftInverse'],(s,m,s))
 APack=[read_product(M,packdir,oa[i]['rref'],(24,24,57))['rem'] for i in de]
 BPack=[oa[i]['kernelPack'] for i in sh]
 G=T['gammaRows'];assert len(G)==k and all(len(v)==q for v in G)
 # Only data reads, no products or recomputed inverse.
 assert len(APack)==k and all(len(v)==24 for v in APack)
 assert len(BPack)==q and all(len(v)==57 for v in BPack)
 arrays={'APack':APack,'BPack':BPack,'Gamma':G,'ABLeftPack':AB['left'],'ABRightPack':AB['right'],
         'ABRemPack':AB['rem'],'InvRightPack':IV['right'],'InvRemPack':IV['rem']}
 pure=mod(F+'PureWholeData')
 t=hdr([mod('PureRadialData')])
 for f,v in arrays.items():
  ty='Array (Array Nat)' if f in ('APack','BPack','Gamma') else 'Array Nat'
  t += [f'def {F}{f} : {ty} := '+arr(v)]
 t += [f'''def {F}RightNat (i:Fin 57) (j:Fin {s}) : Nat :=
  (({F}BPack[j.val/33]!)[i.val]! / 1009^(j.val%33))%1009
def {F}WeightNat (i:Fin {m}) (j:Fin {s}) : Nat :=
  ((({F}Gamma[i.val/24]!)[j.val/33]!)*(({F}ABRemPack[i.val]! / 1009^j.val)%1009))%1009
def {F}IdNat (i j:Fin {s}) : Nat := if i=j then 1 else 0''']
 w.lean(pure,t+FOOT);w.audit(pure,[NS+'.'+F+v for v in ['RightNat','WeightNat','IdNat']])
 # Pure packed read checks, one low-digit row encoding per row. No field
 # matrices enter these checks. Exact row-cover pattern as actual R192.
 left=bounded_rows(w,pure,PR+F+'ABLeft',m,[(F+'LeftRead',
       f'{F}ABLeftPack[@i.val]! = ({F}APack[@i.val/24]!)[@i.val%24]!')],max(step,12),group)
 right=bounded_rows(w,pure,PR+F+'ABRight',57,[(F+'RightWidth',f'{F}ABRightPack[@i.val]!<1009^{s}'),
       (F+'RightRead',f'pureEncode112 1009 {s} ({F}RightNat @i)={F}ABRightPack[@i.val]!')],step,group)
 weight=bounded_rows(w,pure,PR+F+'Weight',m,[(F+'WeightWidth',f'{F}InvRightPack[@i.val]!<1009^{s}'),
       (F+'WeightRead',f'pureEncode112 1009 {s} ({F}WeightNat @i)={F}InvRightPack[@i.val]!')],step,group)
 ident=bounded_rows(w,pure,PR+F+'Identity',s,[(F+'IdWidth',f'{F}InvRemPack[@i.val]!<1009^{s}'),
       (F+'IdRead',f'pureEncode112 1009 {s} ({F}IdNat @i)={F}InvRemPack[@i.val]!')],max(step,8),group)

 # Exact same actual owners, same designated original labels as accepted
 # ActualMarkData.ownerMarks. Using copies of sealed row packs for only the
 # dedicated RREF and shared kernel fields allows cheap Nat/field reads.
 owners=mod(F+'Owners')
 t=fieldhdr([mod(name(i)) for i in range(n)]+[pure,'Mathlib.Tactic.FinCases'])
 t += [f'def {F}Marks : (Fin {q}⊕Fin {k})↪Fin 112:=markData.ownerMarks (by decide)',
    f'def {F}G : FACombo.ZRows {k} {q}:=fun i j=>Int.ofNat (({F}Gamma[i.val]!)[j.val]!)',
    f'def {F}Owners : OwnerArmTable2039 (L:=24) (d:=33) radialChart radialW (sharedMarks {F}Marks) (dedicatedMarks {F}Marks) where']
 def get(field,idx,suf):
  vals=[name(i)+suf for i in idx]
  t.append(f'  {field}:=fun i=>(#[{",".join(vals)}]).getD i.val {vals[0]}')
 for f,suf in [('sharedSelection','Selection'),('split','Sp'),('inverse','Inv'),('sharedRREF','Reduced')]:get(f,sh,suf)
 t += [f'  sharedKernel:=fun j=>ownerKernelUniform112 ({F}BPack[j.val]!)']
 for f,suf in [('sharedProduct','RREF'),('sharedPivot','Pivot'),('sharedKernelPivot','KernelPivot'),('sharedKernelFree','KernelFree')]:
  t += [f'  {f}:=by','    intro i','    fin_cases i']+[f'    · exact {name(j)}{suf}' for j in sh]
 for f,suf in [('dedicatedSelection','Selection'),('dedicatedMix','Mix')]:get(f,de,suf)
 t += [f'  dedicatedRREF:=fun i=>natRectMatrix 1009 (fun u t=>radixDigit 1009 (({F}APack[i.val]!)[u.val]!) t)',
        '  dedicatedProduct:=by','    intro i','    fin_cases i']+[f'    · exact {name(j)}Mixed' for j in de]
 t += [f'#print axioms {F}Owners']
 w.lean(owners,t+fieldend());w.audit(owners,[NS+'.'+v for v in [F+'Marks',F+'G',F+'Owners']])

 PA=packmod(T['wholeAB']);PI=packmod(T['wholeLeftInverse'])
 part=mod(F+'Part')
 t=fieldhdr([owners,left,right,weight,ident,PA,PI,'FAR5WholeLeftInverseR1122039'])
 t += [f'''theorem {F}hL:0<24:=by decide
theorem {F}hd:0<33:=by decide
theorem {F}ABLeftPack_eq : {F}ABLeftPack={PA}.data.left:=rfl
theorem {F}ABRightPack_eq : {F}ABRightPack={PA}.data.right:=rfl
theorem {F}ABRemPack_eq : {F}ABRemPack={PA}.data.rem:=rfl
theorem {F}InvRightPack_eq : {F}InvRightPack={PI}.data.right:=rfl
theorem {F}InvRemPack_eq : {F}InvRemPack={PI}.data.rem:=rfl

theorem {F}Left :
    wholeFactorLeftR1122039 {F}Owners {F}hL={PA}.data.L {m} 57 1009 := by
  ext i t
  change ((((({F}APack[i.val/24]!)[i.val%24]! / 1009^t.val)%1009:Nat):ZMod 1009)) =
    ((({PA}.data.left[i.val]! / 1009^t.val)%1009:Nat):ZMod 1009)
  rw [←{F}ABLeftPack_eq,{F}LeftRead i]

theorem {F}RightNat_eq :
    wholeFactorRightR1122039 {F}Owners {F}hd=natRectMatrix 1009 {F}RightNat := by
  ext i j
  rfl

theorem {F}Right :
    wholeFactorRightR1122039 {F}Owners {F}hd={PA}.data.R {s} 57 1009 := by
  rw [{F}RightNat_eq]
  apply actualNatMatrixRead2039 (by decide)
  · intro i j
    exact Nat.mod_lt _ (by decide)
  · intro i
    rw [←{F}ABRightPack_eq]
    exact {F}RightWidth i
  · intro i
    rw [←{F}ABRightPack_eq,←pureEncode_eq]
    exact {F}RightRead i

theorem {F}AB :
    wholeFactorLeftR1122039 {F}Owners {F}hL*wholeFactorRightR1122039 {F}Owners {F}hd=
      {PA}.data.result {m} {s} 1009 := by
  rw [{F}Left,{F}Right]
  exact {PA}.data_sound

theorem {F}WeightNat_eq :
    weightedWholeR1122039 {F}hL {F}hd (gamma (p:=1009) {F}G) ({PA}.data.result {m} {s} 1009)=
      natRectMatrix 1009 {F}WeightNat := by
  ext i j
  change ((Int.ofNat (({F}Gamma[i.val/24]!)[j.val/33]!):Int):ZMod 1009) *
    ((({PA}.data.rem[i.val]! / 1009^j.val)%1009:Nat):ZMod 1009)=
      (({F}WeightNat i j:Nat):ZMod 1009)
  rw [←{F}ABRemPack_eq]
  simp [{F}WeightNat,ZMod.natCast_mod]

theorem {F}Weighted :
    weightedWholeR1122039 {F}hL {F}hd (gamma (p:=1009) {F}G) ({PA}.data.result {m} {s} 1009)=
      {PI}.data.R {s} {m} 1009 := by
  rw [{F}WeightNat_eq]
  apply actualNatMatrixRead2039 (by decide)
  · intro i j
    exact Nat.mod_lt _ (by decide)
  · intro i
    rw [←{F}InvRightPack_eq]
    exact {F}WeightWidth i
  · intro i
    rw [←{F}InvRightPack_eq,←pureEncode_eq]
    exact {F}WeightRead i

theorem {F}Identity :
    {PI}.data.result {s} {s} 1009=1 := by
  have hRead : natRectMatrix 1009 {F}IdNat = {PI}.data.result {s} {s} 1009 := by
    apply actualNatMatrixRead2039 (by decide)
    · intro i j
      by_cases he:i=j <;> simp [{F}IdNat,he]
    · intro i
      rw [←{F}InvRemPack_eq]
      exact {F}IdWidth i
    · intro i
      rw [←{F}InvRemPack_eq,←pureEncode_eq]
      exact {F}IdRead i
  have hOne : natRectMatrix 1009 {F}IdNat = (1:Matrix (Fin {s}) (Fin {s}) (ZMod 1009)) := by
    ext i j
    rw [Matrix.one_apply]
    change (((if i=j then 1 else 0:Nat):ZMod 1009))=if i=j then 1 else 0
    split <;> simp
  exact hRead.symm.trans hOne

theorem {F}LeftInverse :
    {PI}.data.L {s} {m} 1009*
      weightedWholeR1122039 {F}hL {F}hd (gamma (p:=1009) {F}G) ({PA}.data.result {m} {s} 1009)=1 := by
  rw [{F}Weighted,{PI}.data_sound]
  exact {F}Identity

theorem {F}Part : FACombo.Part 13 13 112 {n} {k} :=
  part_of_actual_whole_leftInverseR1122039 {F}Owners radialW_eq {F}G {F}hL {F}hd
    ({PA}.data.result {m} {s} 1009) ({PI}.data.L {s} {m} 1009) {F}AB {F}LeftInverse

#print axioms {F}Left
#print axioms {F}Right
#print axioms {F}AB
#print axioms {F}Weighted
#print axioms {F}Identity
#print axioms {F}LeftInverse
#print axioms {F}Part''']
 w.lean(part,t+fieldend());w.audit(part,[NS+'.'+F+v for v in ['Left','Right','AB','Weighted','Identity','LeftInverse','Part']])
 return {'period':ti,'shape':[n,k,q,m,s],'ownerCount':n,'source_only':True,'partModule':part}

def emit_grid(w):
 nm=mod('Grid')
 t=hdr([mod('Period0Part'),mod('Period1Part'),'FAR5R112TwoPeriods2039'])
 t+=['theorem grid_r112_actual2039 : RectangularH3.GridSpan 13 13 47 112 :=',
     '  grid_r112_of_parts2039 Period0Part Period1Part','#print axioms grid_r112_actual2039']
 w.lean(nm,t+FOOT);w.audit(nm,[NS+'.grid_r112_actual2039'])
 return {'source_only':True,'gridModule':nm}

def main():
 ap=argparse.ArgumentParser()
 ap.add_argument('transcript',type=Path);ap.add_argument('replay',type=Path);ap.add_argument('packdir',type=Path);ap.add_argument('freshOutput',type=Path)
 ap.add_argument('--period',choices=['0','1','grid'],required=True)
 ap.add_argument('--step',type=int,default=4);ap.add_argument('--group',type=int,default=4)
 a=ap.parse_args()
 if os.environ.get('H3_R112_PERIOD_SOURCE_APPROVED')!='1':raise SystemExit('NO RUN WITHOUT EXPLICIT PARENT APPROVAL')
 z,M=read_inputs(a.transcript,a.replay,a.packdir)
 assert 1<=a.step<=12 and 1<=a.group<=12
 a.freshOutput.mkdir(parents=False,exist_ok=False)
 w=Writer(a.freshOutput)
 res=emit_grid(w) if a.period=='grid' else emit_period(w,z,M,a.packdir,int(a.period),a.step,a.group)
 manifest={'status':'source-only exact original whole period; no actual Part/GridSpan','inputSHA':TRANSCRIPT_SHA,'replaySHA':REPLAY_SHA,'packedManifestSHA':MANIFEST_SHA,'result':res,'files':w.files}
 (w.out/'source_manifest.json').write_text(json.dumps(manifest,indent=2)+'\n')
 print(json.dumps({'status':manifest['status'],'files':len(w.files),'sourceBytes':w.size,'result':res},indent=2))
if __name__=='__main__': main()

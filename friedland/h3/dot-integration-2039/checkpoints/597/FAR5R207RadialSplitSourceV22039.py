#!/usr/bin/env python3
"""SOURCE ONLY changed proof partition after physical radial V1 memory
failure. No rank/product recomputation. Actual mark literals copied
byte-identically; pure Nat check rows, small independently verifiable
chunks and symbolic conversion to the same true selected radial matrix."""
from pathlib import Path
from hashlib import sha256
import argparse,json,os

def h(p):return sha256(p.read_bytes()).hexdigest()
def main():
    p=argparse.ArgumentParser();p.add_argument('original',type=Path);p.add_argument('fresh',type=Path);a=p.parse_args()
    if os.environ.get('H3_R207_RADIAL_SPLIT_SOURCE_APPROVED')!='1':raise SystemExit('explicit parent source approval')
    assert h(a.original)=='791b01493f4a3e43d1b4b7b35fb254abbbc932acbc33d1529ce40db2d559cce1'
    src=a.original.read_text().splitlines()
    a.fresh.mkdir(exist_ok=False)
    NS='R5ActualR2072039';pre='R5ActualR207';p0=1000003
    def mod(t):return pre+t+'2039'
    def write(n,lines):(a.fresh/(n+'.lean')).write_text('\n'.join(lines)+'\n')
    def hdr(imports,inst=True):
        x=['import '+i for i in imports]+['open Matrix','open RectangularH3.FBOriginalV24','namespace FACombo.R5',f'namespace {NS}','noncomputable section']
        if inst:x+=['local instance : Fact (Nat.Prime 1000003) := ⟨prime207⟩']
        return x
    foot=['end','end '+NS,'end FACombo.R5','']
    write(mod('Prime'),['import Mathlib.Tactic.NormNum.Prime','namespace FACombo.R5.R5ActualR2072039','theorem prime207 : Nat.Prime 1000003 := by norm_num','#print axioms prime207','end FACombo.R5.R5ActualR2072039',''])
    # Exactly copied original literal label/cell/selection/split and active
    # X/Y/Fpack/markData/radialW. No packed product object imported yet.
    data=src[src.index(next(l for l in src if l.startswith('def labelIndex '))):src.index(next(l for l in src if l.startswith('def radialInv ')))]
    radialW=next(l for l in src if l.startswith('def radialW '))
    write(mod('RadialDataV2'),hdr([mod('Prime'),'FAR5ActualMarkDataV22039','FAR5LiteralIndexCertificatesV32039','FAR5PackedActualRowIdentificationV22039'])+data+[radialW,'#print axioms markData','#print axioms radialSp']+foot)
    R='R5Packedr207_radialRREF2039'
    S=hdr([mod('RadialDataV2'),R,'FAR5ActualRadialRREFTable2039'])
    S += [next(l for l in src if l.startswith('def radialInv ')),next(l for l in src if l.startswith('def radialReduced ')),
      '''/-- Direct original active physical product, pure natural arithmetic.
The same actual cell/label restrictions are read via literal equiv. -/
def radialNat (i:Fin 66) (j:Fin 132) : Nat :=
  (((Xrows[radialSelection.forward[i.val]!]!)[cellIndex.forward[j.val]!%13]! *
    (Yrows[radialSelection.forward[i.val]!]!)[cellIndex.forward[j.val]!/13]!) % 1000003)

theorem radialNat_eq :
    markData.selectedRadial (p:=1000003) radialSel=natRectMatrix 1000003 radialNat := by
  ext i j
  change ((Int.ofNat ((Xrows[radialSelection.forward[i.val]!]!)[cellIndex.forward[j.val]!%13]!):Int):ZMod 1000003) *
    ((Int.ofNat ((Yrows[radialSelection.forward[i.val]!]!)[cellIndex.forward[j.val]!/13]!):Int):ZMod 1000003)=
    ((radialNat i j:Nat):ZMod 1000003)
  simp [radialNat,ZMod.natCast_mod]

def rawR (i:Fin 66) (j:Nat) : Nat :=
  (R5Packedr207_radialRREF2039.data.rem[i.val]! / 1000003^j)%1000003

def rawF (i:Nat) (j:Fin 66) : Nat :=
  (Fpack[i]! / 1000003^j.val)%1000003

def rawPivot (i j:Fin 66) : Prop :=
  rawR i radialSplit.forward[j.val]! = if i=j then 1 else 0

def rawKernelPivot (i j:Fin 66) : Prop :=
  (rawF radialSplit.forward[i.val]! j + rawR i radialSplit.forward[66+j.val]!)%1000003=0

def rawKernelFree (i j:Fin 66) : Prop :=
  rawF radialSplit.forward[66+i.val]! j=if i=j then 1 else 0

instance (i j:Fin 66) : Decidable (rawPivot i j) := by unfold rawPivot;infer_instance
instance (i j:Fin 66) : Decidable (rawKernelPivot i j) := by unfold rawKernelPivot;infer_instance
instance (i j:Fin 66) : Decidable (rawKernelFree i j) := by unfold rawKernelFree;infer_instance

#print axioms radialNat_eq''']
    write(mod('RadialNatDefs'),S+foot)
    # Use 6-row isolated chunks to avoid the whole-matrix interpreter
    # reduction that failed in V1. Each check uses pure Nat only.
    width=6;chunks=[]
    for lo in range(0,66,width):
        count=min(width,66-lo);N=f'RadialNatChunk{lo:02d}';chunks.append((N,lo,count))
        S=hdr([mod('RadialNatDefs')])
        S += [f'def row{lo:02d} (i:Fin {count}):Fin 66:=⟨{lo}+i.val,by have h:=i.isLt;omega⟩',
             f'theorem rowWidth{lo:02d} : ∀i:Fin {count},{R}.data.right[(row{lo:02d} i).val]!<1000003^132 := by decide +kernel',
             f'theorem rowPhysical{lo:02d} : ∀i:Fin {count},encodeActualRow2039 1000003 132 (radialNat (row{lo:02d} i))={R}.data.right[(row{lo:02d} i).val]! := by decide +kernel',
             f'theorem pivotCheck{lo:02d} : ∀i:Fin {count},∀j:Fin 66,rawPivot (row{lo:02d} i) j := by decide +kernel',
             f'theorem kernelPivotCheck{lo:02d} : ∀i:Fin {count},∀j:Fin 66,rawKernelPivot (row{lo:02d} i) j := by decide +kernel',
             f'theorem kernelFreeCheck{lo:02d} : ∀i:Fin {count},∀j:Fin 66,rawKernelFree (row{lo:02d} i) j := by decide +kernel']
        S+=['#print axioms '+f'{x}{lo:02d}' for x in ['rowWidth','rowPhysical','pivotCheck','kernelPivotCheck','kernelFreeCheck']]
        write(mod(N),S+foot)
    S=hdr([mod(N) for N,_,_ in chunks]+['Mathlib.Tactic.FinCases'])
    def full(name,typ,chunk):
        S.extend([f'theorem {name} : {typ} := by','  intro i','  fin_cases i'])
        for N,lo,c in chunks:
            S.extend(f'  · exact {chunk}{lo:02d} {j}' for j in range(c))
    full('radialRowWidth',f'∀i:Fin 66,{R}.data.right[i.val]!<1000003^132','rowWidth')
    full('radialRowPhysical',f'∀i:Fin 66,encodeActualRow2039 1000003 132 (radialNat i)={R}.data.right[i.val]!','rowPhysical')
    full('radialPivotNat','∀i j:Fin 66,rawPivot i j','pivotCheck')
    full('radialKernelPivotNat','∀i j:Fin 66,rawKernelPivot i j','kernelPivotCheck')
    full('radialKernelFreeNat','∀i j:Fin 66,rawKernelFree i j','kernelFreeCheck')
    S+=['''theorem radialPhysical : markData.selectedRadial (p:=1000003) radialSel=R5Packedr207_radialRREF2039.data.R 132 66 1000003 := by
  rw [radialNat_eq]
  exact actualNatMatrixRead2039 (by decide) radialNat _ (fun i j=>Nat.mod_lt _ (by decide)) radialRowWidth radialRowPhysical

theorem radialProduct : radialInv*markData.selectedRadial (p:=1000003) radialSel=radialReduced := by
  rw [radialPhysical]
  exact R5Packedr207_radialRREF2039.data_sound

theorem radialIdentity : ∀i j,radialReduced i (radialSp (.inl j))=if i=j then 1 else 0 := by
  intro i j
  change ((rawR i radialSplit.forward[j.val]!:Nat):ZMod 1000003) = if i=j then 1 else 0
  have h:=radialPivotNat i j
  unfold rawPivot at h
  rw [h]
  split <;> simp

theorem radialKernelPivot : ∀i j,radialW (radialSp (.inl i)) j= -radialReduced i (radialSp (.inr j)) := by
  intro i j
  change ((rawF radialSplit.forward[i.val]! j:Nat):ZMod 1000003) =
    -((rawR i radialSplit.forward[66+j.val]!:Nat):ZMod 1000003)
  have h:=radialKernelPivotNat i j
  unfold rawKernelPivot at h
  have hz:=congrArg (fun v:Nat=>(v:ZMod 1000003)) h
  simp only [ZMod.natCast_mod,Nat.cast_add,Nat.cast_zero] at hz
  exact eq_neg_of_add_eq_zero_left hz

theorem radialKernelFree : ∀i j,radialW (radialSp (.inr i)) j=if i=j then 1 else 0 := by
  intro i j
  change ((rawF radialSplit.forward[66+i.val]! j:Nat):ZMod 1000003) = if i=j then 1 else 0
  have h:=radialKernelFreeNat i j
  unfold rawKernelFree at h
  rw [h]
  split <;> simp''']
    S += [next(l for l in src if l.startswith('def radialChart')),next(l for l in src if l.startswith('theorem radialW_eq')),'#print axioms radialW_eq']
    write(mod('Radial'),S+foot)
    meta={f.name:h(f) for f in a.fresh.glob('*.lean')}
    (a.fresh/'manifest.json').write_text(json.dumps({'status':'SOURCE ONLY changed physical radial proof partition after memory failure. Same original data and same final original FQNs. 11 independent six-row buckets, true pure natural products, not rank. All pending.','priorSHA':h(a.original),'modules':meta},indent=2)+'\n')
if __name__=='__main__':main()

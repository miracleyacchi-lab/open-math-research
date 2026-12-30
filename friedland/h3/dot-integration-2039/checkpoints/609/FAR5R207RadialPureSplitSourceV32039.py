#!/usr/bin/env python3
"""SOURCE ONLY second, genuinely distinct radial strategy after DataV2
resource failure: pure minimal index/data checks (no geometry, prime, field,
or packed pilot import until final join). One inverse/bound field per module.
Selected row/label/pivot split actually identity in pinned transcript.
No new products/rank; arrays copied as exact literal text."""
from pathlib import Path
from hashlib import sha256
import argparse,json,os,re

def h(p):return sha256(p.read_bytes()).hexdigest()
def main():
    p=argparse.ArgumentParser();p.add_argument('original',type=Path);p.add_argument('packed',type=Path);p.add_argument('fresh',type=Path);a=p.parse_args()
    if os.environ.get('H3_R207_RADIAL_PURE_SOURCE_APPROVED')!='1':raise SystemExit('explicit parent source-only approval')
    assert h(a.original)=='791b01493f4a3e43d1b4b7b35fb254abbbc932acbc33d1529ce40db2a6bef705190ffd564ac6e442'
    M=a.packed/'manifest.json';assert h(M)=='6b1c9d2e1717893ed25e90d7b4f2e5da016ca14314fa3d3f2a66d204fa32d026'
    D=json.loads(M.read_text())
    assert D['radialSelection']==list(range(66)) and D['radialPivot']+D['radialFree']==list(range(132))
    P=a.packed/'R5Packedr207_radialRREF2039.lean';assert h(P)=='c3a8b4b09feda1d83625ea1cf43fc978174ead8d98da4e24553cda658ff9419d'
    source=P.read_text().splitlines();orig=a.original.read_text().splitlines()
    a.fresh.mkdir(exist_ok=False)
    NS='FACombo.R5.R5ActualR2072039';prefix='R5ActualR207'
    def mod(x):return prefix+x+'2039'
    def write(n,ls):(a.fresh/(n+'.lean')).write_text('\n'.join(ls)+'\n')
    def hdr(imports):return ['import '+x for x in imports]+['namespace '+NS]
    foot=['end '+NS,'']
    # copy literal actual cell arrays from original exact source declaration
    cl=next(l for l in orig if l.startswith('def cellIndex '))
    s=re.fullmatch(r'def cellIndex : IndexEmbeddingData2039 := ⟨(\#\[[^\]]*\]),(\#\[[^\]]*\])⟩',cl)
    assert s
    # verify source arrays match exact manifest values, no search/rank
    f,b=s.groups();assert json.loads(f[1:])==D['cellForward'] and json.loads(b[1:])==D['cellInverse']
    S=hdr(['Mathlib.Data.Fin.Tuple.Basic','Lean.Elab.Tactic.Omega'])
    S += ['def cellForward : Array Nat := '+f,'def cellBackward : Array Nat := '+b,
          '''theorem readNatChunk207 (P:Nat→Prop) (lo len v:Nat)
    (h:∀ j:Fin len,P (lo+j.val)) (hl:lo≤v) (hr:v<lo+len) : P v := by
  let j:Fin len:=⟨v-lo,by omega⟩
  have he:lo+j.val=v:=by dsimp [j];omega
  simpa only [he] using h j
#print axioms readNatChunk207''']
    write(mod('PureCellData'),S+foot)
    field=[('ForwardBound','cellForward[v]!<273'),('ForwardInverse','cellBackward[cellForward[v]!]! = v'),
           ('BackwardBound','cellBackward[v]!<273'),('BackwardInverse','cellForward[cellBackward[v]!]! = v')]
    for N,pred in field:
        S=hdr([mod('PureCellData')]);chunks=[]
        for lo in range(0,273,24):
            c=min(24,273-lo);chunks.append((lo,c))
            pp=pred.replace('v',f'({lo}+j.val)')
            S += [f'theorem cell{N}{lo:03d} : ∀j:Fin {c},{pp} := by decide +kernel']
        S += [f'theorem cell{N} (i:Fin 273) : {pred.replace("v","i.val")} := by']
        for lo,c in chunks:
            if lo+c<273:
                S += [f'  by_cases hr:i.val<{lo+c}',
                      f'  · exact readNatChunk207 (fun v=>{pred}) {lo} {c} i.val cell{N}{lo:03d} (by omega) hr']
            else:S += [f'  exact readNatChunk207 (fun v=>{pred}) {lo} {c} i.val cell{N}{lo:03d} (by omega) i.isLt']
        S += [f'#print axioms cell{N}']
        write(mod('PureCell'+N),S+foot)
    def litfield(n):
        x=next(l for l in source if l.strip().startswith(n+':='))
        return x.strip().split(':=',1)[1]
    S=hdr([mod('PureCellData')])
    for n in ['Xrows','Yrows','Fpack']:S.append(next(l for l in orig if l.startswith('def '+n+' ')))
    S+=['def radialRightPack : Array Nat := '+litfield('right'),'def radialRREFPack : Array Nat := '+litfield('rem'),
        '''def pureEncode207 (B:Nat) : (n:Nat)→(Fin n→Nat)→Nat
  | 0,_=>0
  | n+1,v=>v 0+B*pureEncode207 B n (fun j=>v j.succ)

def radialNat (i:Fin 66) (j:Fin 132) : Nat :=
  (((Xrows[i.val]!)[cellForward[j.val]!%13]! *
    (Yrows[i.val]!)[cellForward[j.val]!/13]!) % 1000003)

def rawR (i:Fin 66) (j:Nat) : Nat :=
  (radialRREFPack[i.val]! / 1000003^j)%1000003

def rawF (i:Nat) (j:Fin 66) : Nat :=
  (Fpack[i]! / 1000003^j.val)%1000003

def rawPivot (i j:Fin 66) : Prop := rawR i j.val=if i=j then 1 else 0
def rawKernelPivot (i j:Fin 66) : Prop := (rawF i.val j + rawR i (66+j.val))%1000003=0
def rawKernelFree (i j:Fin 66) : Prop := rawF (66+i.val) j=if i=j then 1 else 0

instance (i j:Fin 66) : Decidable (rawPivot i j) := by unfold rawPivot;infer_instance
instance (i j:Fin 66) : Decidable (rawKernelPivot i j) := by unfold rawKernelPivot;infer_instance
instance (i j:Fin 66) : Decidable (rawKernelFree i j) := by unfold rawKernelFree;infer_instance''',
    '#print axioms radialNat']
    write(mod('PureRadialData'),S+foot)
    chunks=[]
    for lo in range(0,66,6):
        c=min(6,66-lo);N=f'PureRadialChunk{lo:02d}';chunks.append((N,lo,c))
        S=hdr([mod('PureRadialData')])
        S += [f'def row{lo:02d} (i:Fin {c}) : Fin 66:=⟨{lo}+i.val,by have h:=i.isLt;omega⟩',
              f'theorem rowWidth{lo:02d} : ∀i:Fin {c},radialRightPack[(row{lo:02d} i).val]!<1000003^132 := by decide +kernel',
              f'theorem rowPhysical{lo:02d} : ∀i:Fin {c},pureEncode207 1000003 132 (radialNat (row{lo:02d} i))=radialRightPack[(row{lo:02d} i).val]! := by decide +kernel',
              f'theorem pivotCheck{lo:02d} : ∀i:Fin {c},∀j:Fin 66,rawPivot (row{lo:02d} i) j := by decide +kernel',
              f'theorem kernelPivotCheck{lo:02d} : ∀i:Fin {c},∀j:Fin 66,rawKernelPivot (row{lo:02d} i) j := by decide +kernel',
              f'theorem kernelFreeCheck{lo:02d} : ∀i:Fin {c},∀j:Fin 66,rawKernelFree (row{lo:02d} i) j := by decide +kernel']
        S += ['#print axioms '+f'{x}{lo:02d}' for x in ['rowWidth','rowPhysical','pivotCheck','kernelPivotCheck','kernelFreeCheck']]
        write(mod(N),S+foot)
    S=hdr([mod(N) for N,_,_ in chunks])
    def allread(name,typ,ch):
        S.extend([f'theorem {name} : {typ} := by','  intro i'])
        for N,lo,c in chunks:
            if lo+c<66:
                S.extend([f'  by_cases hr:i.val<{lo+c}',f'  · let j:Fin {c}:=⟨i.val-{lo},by omega⟩',
                          f'    have he:row{lo:02d} j=i:=Fin.ext (by dsimp [row{lo:02d},j];omega)',
                          f'    simpa only [he] using {ch}{lo:02d} j'])
            else:
                S.extend([f'  let j:Fin {c}:=⟨i.val-{lo},by have h:=i.isLt;omega⟩',
                          f'  have he:row{lo:02d} j=i:=Fin.ext (by dsimp [row{lo:02d},j];omega)',
                          f'  simpa only [he] using {ch}{lo:02d} j'])
        S.append('#print axioms '+name)
    allread('radialRowWidth','∀i:Fin 66,radialRightPack[i.val]!<1000003^132','rowWidth')
    allread('radialRowPhysical','∀i:Fin 66,pureEncode207 1000003 132 (radialNat i)=radialRightPack[i.val]!','rowPhysical')
    allread('radialPivotNat','∀i j:Fin 66,rawPivot i j','pivotCheck')
    allread('radialKernelPivotNat','∀i j:Fin 66,rawKernelPivot i j','kernelPivotCheck')
    allread('radialKernelFreeNat','∀i j:Fin 66,rawKernelFree i j','kernelFreeCheck')
    write(mod('PureRadialValid'),S+foot)
    # Join actual source data once without any recursive dependent checks.
    S=['import '+mod('PureRadialValid')]+['import '+mod('PureCell'+n) for n,_ in field]+[
      'import R5ActualR207Prime2039','import FAR5ActualRadialRREFTable2039','import FAR5LiteralIndexCertificatesV32039',
      'import FAR5PackedActualRowIdentificationV22039','import R5Packedr207_radialRREF2039',
      'open Matrix','open RectangularH3.FBOriginalV24','namespace '+NS,'noncomputable section',
      'local instance : Fact (Nat.Prime 1000003) := ⟨prime207⟩']
    S += ['''def cellIndex : IndexEmbeddingData2039 := ⟨cellForward,cellBackward⟩
theorem cellIndex_ok : cellIndex.equivValid 273 273 :=
  ⟨⟨cellForwardBound,cellForwardInverse⟩,cellBackwardBound,cellBackwardInverse⟩

def markData : ActualMarkData2039 (a:=13)(b:=21)(r:=207)(n0:=66)(W0:=132)(out:=141) where
  labels:=finSumFinEquiv
  cells:=cellIndex.cellEquiv (by decide) cellIndex_ok
  activeX:=fun i j=>Int.ofNat ((Xrows[i.val]!)[j.val]!)
  activeY:=fun i j=>Int.ofNat ((Yrows[i.val]!)[j.val]!)

def radialSel : Fin 66≃Fin 66:=Equiv.refl _
def radialSp : Fin 66⊕Fin 66≃Fin 132:=finSumFinEquiv

theorem pureEncode_eq (B n:Nat) (v:Fin n→Nat) :
    pureEncode207 B n v=encodeActualRow2039 B n v := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pureEncode207,encodeActualRow2039,ih]

theorem radialRightPack_eq : radialRightPack=R5Packedr207_radialRREF2039.data.right:=rfl
theorem radialRREFPack_eq : radialRREFPack=R5Packedr207_radialRREF2039.data.rem:=rfl

theorem radialNat_eq :
    markData.selectedRadial (p:=1000003) radialSel=natRectMatrix 1000003 radialNat := by
  ext i j
  change ((Int.ofNat ((Xrows[i.val]!)[cellForward[j.val]!%13]!):Int):ZMod 1000003) *
    ((Int.ofNat ((Yrows[i.val]!)[cellForward[j.val]!/13]!):Int):ZMod 1000003)=
    ((radialNat i j:Nat):ZMod 1000003)
  simp [radialNat,ZMod.natCast_mod]''',
      next(l for l in orig if l.startswith('def radialInv ')),next(l for l in orig if l.startswith('def radialReduced ')),next(l for l in orig if l.startswith('def radialW ')),
      '''theorem radialPhysical : markData.selectedRadial (p:=1000003) radialSel=R5Packedr207_radialRREF2039.data.R 132 66 1000003 := by
  rw [radialNat_eq]
  apply actualNatMatrixRead2039 (by decide)
  · intro i j
    exact Nat.mod_lt _ (by decide)
  · intro i
    rw [←radialRightPack_eq]
    exact radialRowWidth i
  · intro i
    rw [←radialRightPack_eq,←pureEncode_eq]
    exact radialRowPhysical i

theorem radialProduct : radialInv*markData.selectedRadial (p:=1000003) radialSel=radialReduced := by
  rw [radialPhysical]
  exact R5Packedr207_radialRREF2039.data_sound

theorem radialIdentity : ∀i j,radialReduced i (radialSp (.inl j))=if i=j then 1 else 0 := by
  intro i j
  have h:=radialPivotNat i j
  unfold rawPivot rawR at h
  rw [radialRREFPack_eq] at h
  change (((R5Packedr207_radialRREF2039.data.rem[i.val]! / 1000003^j.val)%1000003 : Nat):ZMod 1000003)=if i=j then 1 else 0
  rw [h]
  split <;> simp

theorem radialKernelPivot : ∀i j,radialW (radialSp (.inl i)) j= -radialReduced i (radialSp (.inr j)) := by
  intro i j
  have h:=radialKernelPivotNat i j
  unfold rawKernelPivot rawR at h
  rw [radialRREFPack_eq] at h
  change ((rawF i.val j:Nat):ZMod 1000003)=
    -((((R5Packedr207_radialRREF2039.data.rem[i.val]! / 1000003^(66+j.val))%1000003 : Nat):ZMod 1000003))
  have hz:=congrArg (fun v:Nat=>(v:ZMod 1000003)) h
  simp only [ZMod.natCast_mod,Nat.cast_add,Nat.cast_zero] at hz
  exact eq_neg_of_add_eq_zero_left hz

theorem radialKernelFree : ∀i j,radialW (radialSp (.inr i)) j=if i=j then 1 else 0 := by
  intro i j
  change ((rawF (66+i.val) j:Nat):ZMod 1000003)=if i=j then 1 else 0
  have h:=radialKernelFreeNat i j
  unfold rawKernelFree at h
  rw [h]
  split <;> simp''',
      next(l for l in orig if l.startswith('def radialChart')),next(l for l in orig if l.startswith('theorem radialW_eq')),
      '#print axioms radialW_eq','end','end '+NS,'']
    write(mod('Radial'),S)
    z={'status':'SOURCE ONLY distinct minimal pure-data and four cell fields (no geometry or prime/field import in checks). Identity labels/selection/pivot split exact pinned original; actual geometry uses canonical identity, every packed product read explicitly connects. Exact original literal lines copied. No rank/Lean.','priorSHA':h(a.original),'dataManifestSHA':h(M),'productSourceSHA':h(P),'modules':{f.name:h(f) for f in a.fresh.glob('*.lean')}}
    (a.fresh/'manifest.json').write_text(json.dumps(z,indent=2)+'\n')
if __name__=='__main__':main()

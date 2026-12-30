#!/usr/bin/env python3
"""SOURCE ONLY. Emit fixed physical literal Lean data from *supplied* exact
packed transcript manifest, no elimination or rank computation. Do not run
before explicit parent approval of r207 packed data generated from the
pinned original transcript. This is the literal source generator, not a
proof result. Product data validity checked separately by kernel."""
from pathlib import Path
import argparse,hashlib,json,os

def sha(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def arr(v):
    if isinstance(v,list):return '#['+','.join(arr(x) for x in v)+']'
    assert isinstance(v,(int,str))
    return str(v)
def inverse(f,n):
    B=[0]*n
    assert len(set(f))==len(f) and all(0<=x<n for x in f)
    for i,x in enumerate(f):B[x]=i
    return B
def idx(name,f,n,eq=False):
    b=inverse(f,n)
    assert not eq or len(f)==n
    flag='equivValid' if eq else 'valid'
    return [f'def {name} : IndexEmbeddingData2039 := ⟨{arr(f)},{arr(b)}⟩',
            f'theorem {name}_ok : {name}.{flag} {len(f)} {n} := by decide +kernel']
def write(p,ls):
    p.write_text('\n'.join(ls)+'\n')
def productNS(key,n):return f'R5Packed{key}_{n}2039'
def emit(src,out):
    data=json.loads((src/'manifest.json').read_text())
    key='r207'
    assert data['key']==[13,21,100,207,66] and data['prime']==1000003
    a,b,c,r,e=map(int,data['key']);p=data['prime'];l=a+b-2;d=e-l;n0=e;W0=2*e;outCount=r-e
    nOwner=len(data['ownerCharts']);assert nOwner==33
    products={x['name']:x for x in data['products']}
    assert len(products)==len(data['products'])
    for x in products.values():
        assert sha(src/x['json'])==x['jsonSHA'] and sha(src/x['source'])==x['sourceSHA']
    NS='R5ActualR2072039'
    def mod(name):return 'R5ActualR207'+name+'2039'
    def hdr(imports,first=False):
        h=['import '+i for i in imports]+['open Matrix','open RectangularH3.FBOriginalV24','namespace FACombo.R5',f'namespace {NS}','noncomputable section']
        if first:h+=['theorem prime207 : Nat.Prime 1000003 := by decide +kernel']
        return h+['local instance : Fact (Nat.Prime 1000003) := ⟨prime207⟩']
    def footer():return ['end','end '+NS,'end FACombo.R5','']
    R0=productNS(key,'radialRREF')
    S=hdr(['FAR5ActualRadialRREFTable2039','FAR5LiteralIndexCertificatesV32039','FAR5PackedActualZModReadV22039',R0],first=True)
    S+=idx('labelIndex',list(range(r)),r,True)
    S+=idx('cellIndex',data['cellForward'],a*b,True)
    S+=idx('radialSelection',data['radialSelection'],n0,True)
    S+=idx('radialSplit',data['radialPivot']+data['radialFree'],W0,True)
    S+=[f'def Xrows : Array (Array Nat) := {arr(data["activeX"])}',f'def Yrows : Array (Array Nat) := {arr(data["activeY"])}',
        f'def Fpack : Array Nat := {arr(data["radialKernelPack"])}',
        f'def markData : ActualMarkData2039 (a:={a})(b:={b})(r:={r})(n0:={n0})(W0:={W0})(out:={outCount}) where',
        '  labels:=labelIndex.sumEquiv labelIndex_ok','  cells:=cellIndex.cellEquiv (by decide) cellIndex_ok',
        '  activeX:=fun i j=>Int.ofNat ((Xrows[i.val]!)[j.val]!)',
        '  activeY:=fun i j=>Int.ofNat ((Yrows[i.val]!)[j.val]!)',
        f'def radialSel := radialSelection.equiv {n0} {n0} radialSelection_ok',
        f'def radialSp : Fin {n0}⊕Fin {e}≃Fin {W0} := radialSplit.sumEquiv radialSplit_ok',
        f'def radialInv := {R0}.data.L {n0} {n0} {p}',
        f'def radialReduced := {R0}.data.result {n0} {W0} {p}',
        f'def radialW : Matrix (Fin {W0}) (Fin {e}) (ZMod {p}) := natRectMatrix {p} (fun i j=>radixDigit {p} Fpack[i.val]! j)',
        f'theorem radialPhysical : markData.selectedRadial (p:={p}) radialSel={R0}.data.R {W0} {n0} {p} := by',
        '  apply actualZModMatrixRead2039',
        '  · decide +kernel',
        '  · decide +kernel',
        f'theorem radialProduct : radialInv*markData.selectedRadial (p:={p}) radialSel=radialReduced := by',
        '  rw [radialPhysical]',
        f'  exact {R0}.data_sound',
        'theorem radialIdentity : ∀i j,radialReduced i (radialSp (.inl j))=if i=j then 1 else 0 := by decide +kernel',
        'theorem radialKernelPivot : ∀i j,radialW (radialSp (.inl i)) j= -radialReduced i (radialSp (.inr j)) := by decide +kernel',
        'theorem radialKernelFree : ∀i j,radialW (radialSp (.inr i)) j=if i=j then 1 else 0 := by decide +kernel',
        f'def radialChart:=markData.radialChartFromRREF (p:={p}) radialSel radialSp radialInv radialReduced radialProduct radialIdentity',
        'theorem radialW_eq : radialChart.W=radialW := markData.radialChartFromRREF_W radialSel radialSp radialInv radialReduced radialW radialProduct radialIdentity radialKernelPivot radialKernelFree',
        '#print axioms radialW_eq']+footer()
    write(out/(mod('Radial')+'.lean'),S)
    # Each owner uses the same radial object, original selected physical rows.
    for i,D in enumerate(data['ownerCharts']):
        assert D['owner']==i
        n=f'Owner{i:03}'
        A=productNS(key,D['projected']);B=productNS(key,D['rref'])
        C=productNS(key,D['dedicated']) if D['dedicated'] else None
        S=hdr([mod('Radial'),'FAR5ActualArmTableDatR6MinBCMStageBlockRREFAssoc2039',A,B]+([C] if C and C!=B else []))
        S+=idx(n+'Sel',D['rows'],a+b)
        S+=idx(n+'Split',D['pivot']+D['free'],e,True)
        S+=[f'def {n}Selection : Fin {l}↪Arm {a} {b} := ({n}Sel.embedding {l} {a+b} {n}Sel_ok).trans (finSumFinEquiv.symm.toEmbedding)',
           f'def {n}Sp : Fin {l}⊕Fin {d}≃Fin {e} := {n}Split.sumEquiv {n}Split_ok',
           f'def {n}KPack : Array Nat := {arr(D["kernelPack"])}',
           f'def {n}Kernel : Matrix (Fin {e}) (Fin {d}) (ZMod {p}) := natRectMatrix {p} (fun i j=>radixDigit {p} {n}KPack[i.val]! j)',
           f'def {n}Physical:=selectedArmTable2039 radialChart (markData.active {i}) {n}Selection',
           f'def {n}Inv := {B}.data.L {l} {l} {p}',
           f'def {n}Reduced := {B}.data.result {l} {e} {p}',
           f'theorem {n}PhysicalRead : {n}Physical={A}.data.L {l} {W0} {p} := by',
           '  apply actualZModMatrixRead2039','  · decide +kernel','  · decide +kernel',
           f'theorem {n}WRead : radialW={A}.data.R {e} {W0} {p} := by',
           f'  have he:Fpack={A}.data.right:=by decide +kernel',
           '  unfold radialW PackedRectLiteral2039.R',
           '  rw [he]',
           f'theorem {n}Projected : {n}Physical*radialW={A}.data.result {l} {e} {p} := by',
           f'  rw [{n}PhysicalRead,{n}WRead]','  exact '+A+'.data_sound',
           f'theorem {n}ReducedRight : {B}.data.R {e} {l} {p}={A}.data.result {l} {e} {p} := by',
           f'  have he:{B}.data.right={A}.data.rem:=by decide +kernel',
           '  unfold PackedRectLiteral2039.R PackedRectLiteral2039.result','  rw [he]',
           f'theorem {n}RREF : {n}Inv*({n}Physical*radialW)={n}Reduced := by',
           f'  rw [{n}Projected,←{n}ReducedRight]','  exact '+B+'.data_sound',
           f'theorem {n}Pivot : ∀u v,{n}Reduced u ({n}Sp (.inl v))=if u=v then 1 else 0 := by decide +kernel',
           f'theorem {n}KernelPivot : ∀u v,{n}Kernel ({n}Sp (.inl u)) v= -{n}Reduced u ({n}Sp (.inr v)) := by decide +kernel',
           f'theorem {n}KernelFree : ∀u v,{n}Kernel ({n}Sp (.inr u)) v=if u=v then 1 else 0 := by decide +kernel']
        if C:
            S += [f'def {n}Mix := {C}.data.L {l} {l} {p}',f'def {n}PaperA := {C}.data.result {l} {e} {p}',
               f'theorem {n}MixRight : {C}.data.R {e} {l} {p}={A}.data.result {l} {e} {p} := by',
               f'  have he:{C}.data.right={A}.data.rem:=by decide +kernel',
               '  unfold PackedRectLiteral2039.R PackedRectLiteral2039.result','  rw [he]',
               f'theorem {n}Mixed : {n}Mix*({n}Physical*radialW)={n}PaperA := by',
               f'  rw [{n}Projected,←{n}MixRight]',f'  exact {C}.data_sound','#print axioms '+n+'Mixed']
        S+=['#print axioms '+n+'RREF','#print axioms '+n+'KernelPivot','#print axioms '+n+'KernelFree']+footer()
        write(out/(mod(n)+'.lean'),S)
    # The two original period instances must assemble these accepted exact
    # per-owner proofs into OwnerArmTable2039 and true BandedStageData,
    # then apply part_of_actual_packed_tables2039. No Part is asserted
    # here until the actual generated owner/physical reads are verified.
    (out/'source_manifest.json').write_text(json.dumps({'status':'source-only literal radial and same-common-chart owner modules; final per-period assembly pending','inputSHA':sha(src/'manifest.json'),'modules':{f.name:sha(f) for f in out.glob('*.lean')}},indent=2)+'\n')

def main():
    ap=argparse.ArgumentParser();ap.add_argument('input',type=Path);ap.add_argument('freshOutput',type=Path)
    ns=ap.parse_args()
    if os.environ.get('H3_R207_ASSEMBLY_SOURCE_APPROVED')!='1':raise SystemExit('NO RUN WITHOUT EXPLICIT PARENT SINGLE KEY APPROVAL')
    ns.freshOutput.mkdir(parents=False,exist_ok=False)
    emit(ns.input,ns.freshOutput)
if __name__=='__main__':main()

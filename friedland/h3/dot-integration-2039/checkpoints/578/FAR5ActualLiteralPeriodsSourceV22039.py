#!/usr/bin/env python3
"""SOURCE ONLY fixed r207 original period assembly, from supplied literal
data manifest, no computation of ranks or seeds. The generated modules
depend on actual product and physical row proof objects; no assumption
of the asserted Part. Source only until strict/K/type each stage."""
from pathlib import Path
import argparse,json,os,hashlib
from FAR5ActualLiteralAssemblySourceV22039 import arr,sha,write,productNS

def emit(src,out):
    M=json.loads((src/'manifest.json').read_text());assert M['key']==[13,21,100,207,66] and M['prime']==1000003
    a,b,c,r,e=M['key'];p=M['prime'];d=e-(a+b-2);L=a+b-2
    NS='R5ActualR2072039';key='r207'
    def mod(n):return 'R5ActualR207'+n+'2039'
    def own(i):return f'Owner{i:03}'
    def prod(n):return productNS(key,n)+'.data'
    def hdr(imports):
        return ['import '+i for i in imports]+['open Matrix','open RectangularH3.FBOriginalV24','namespace FACombo.R5',f'namespace {NS}','noncomputable section','local instance : Fact (Nat.Prime 1000003) := ⟨prime207⟩']
    foot=['end','end '+NS,'end FACombo.R5','']
    for ti,T in enumerate(M['tests']):
        k,q,n=T['k'],T['q'],T['n'];stages=T['stages'];nt=len(stages);P=f'Period{ti}'
        assert [(n,k,q) for n,k,q in [(n,k,q)]]==[[(33,17,16),(9,5,4)][ti]]
        owners=list(range(k+q));sh=owners[k:];de=owners[:k]
        # Reuse the verified physical row proof objects; no new kernel
        # computation of their original product validity.
        S=hdr([mod(own(i)) for i in owners]+['Mathlib.Tactic.FinCases'])
        S+=[f'def {P}Marks : (Fin {q}⊕Fin {k})↪Fin {r}:=markData.ownerMarks (by decide)']
        S+=[f'def {P}Owners : OwnerArmTable2039 (L:={L})(d:={d}) radialChart radialW (sharedMarks {P}Marks) (dedicatedMarks {P}Marks) where']
        def get(name,idx,suffix):
            vals=[own(i)+suffix for i in idx]
            S.append(f'  {name}:=fun i=>(#[{",".join(vals)}]).getD i.val {vals[0]}')
        for key2,suf in [('sharedSelection','Selection'),('split','Sp'),('inverse','Inv'),('sharedRREF','Reduced'),('sharedKernel','Kernel')]:
            get(key2,sh,suf)
        for field,suf in [('sharedProduct','RREF'),('sharedPivot','Pivot'),('sharedKernelPivot','KernelPivot'),('sharedKernelFree','KernelFree')]:
            S += [f'  {field}:=by','    intro i','    fin_cases i']+[f'    · exact {own(j)}{suf}' for j in sh]
        for key2,suf in [('dedicatedSelection','Selection'),('dedicatedMix','Mix'),('dedicatedRREF','PaperA')]:get(key2,de,suf)
        S += ['  dedicatedProduct:=by','    intro i','    fin_cases i']+[f'    · exact {own(j)}Mixed' for j in de]
        S+=['#print axioms '+P+'Owners']+foot
        write(out/(mod(P+'Owners')+'.lean'),S)
        # Exact actual global staged pivot labels. Every new pivot has
        # true complete reverse location and prior rows refer to earlier
        # recorded pivot labels, not arbitrary previous spans.
        pp=[productNS(key,t['pivot']) for t in stages]
        S=hdr([mod(P+'Owners'),'FAR5LiteralBandedStageData2039','FAR5RawStageTableFactorRead2039']+pp)
        S+=[f'def {P}GData : Array (Array Nat) := {arr(T["gammaRows"])}',
            f'def {P}G : FACombo.ZRows {k} {q}:=fun i j=>Int.ofNat (({P}GData[i.val]!)[j.val]!)',
            f'def {P}Literal : LiteralBandedStageData2039 where',
            f'  lo:={arr([t["lo"] for t in stages])}',f'  len:={arr([t["len"] for t in stages])}',
            f'  original:={arr([t["original"] for t in stages])}',f'  prior:={arr([t["prior"] for t in stages])}',
            f'  pivots:=⟨{arr([t["new"] for t in stages])},{arr([v[0] for v in T["pivotInverse"]])},{arr([v[1] for v in T["pivotInverse"]])}⟩',
            '  coef:=#['+','.join(x+'.data' for x in pp)+']',
            '  defaultCoef:='+pp[0]+'.data',
            f'theorem {P}Valid : {P}Literal.Valid {nt} {k*L} {q*d} {p} where']
        for f in ['bound','pivotIndex','originalBound','priorBound','priorStage','priorLower','priorUpper','pivotInWindow','diagonal','zeroLeft']:
            S += ['  '+f+':=by decide +kernel']
        S += [f'def {P}S:={P}Literal.stageData {nt} {k*L} {q*d} {p} {P}Valid',
            f'def {P}rowA : Array Nat := {arr([t["owner"] for t in stages])}',
            f'def {P}row (t:Fin {nt}):Fin {k}:=⟨{P}rowA[t.val]!,by have h :∀j:Fin {nt},{P}rowA[j.val]!<{k}:=by decide +kernel; exact h t⟩',
            f'def {P}leftA : Array Nat := {arr([t["left"] for t in stages])}',
            f'def {P}rightA : Array Nat := {arr([t["right"] for t in stages])}',
            f'def {P}left (t:Fin {nt}) : Nat := {P}leftA[t.val]!',
            f'def {P}right (t:Fin {nt}) : Nat := {P}rightA[t.val]!',
            f'theorem {P}hL:0<{L}:=by decide',f'theorem {P}hd:0<{d}:=by decide',
            f'theorem {P}rowRead : ∀s v,((blockEquiv {k} {L} {P}hL).symm ({P}S.original s v)).1={P}row s := by decide +kernel',
            f'theorem {P}loRead : ∀s,{P}S.lo s={P}left s*{d} := by decide +kernel',
            f'theorem {P}hiRead : ∀s,{P}S.lo s+{P}S.len s={P}right s*{d} := by decide +kernel',
            f'theorem {P}rightBound : ∀s,{P}right s≤{q} := by decide +kernel',
            f'theorem {P}mask : ∀s j,gamma (p:={p}) {P}G ({P}row s) j≠0→{P}left s≤j.val ∧ j.val<{P}right s := by decide +kernel']
        full=f'{P}Owners {P}G {P}hL {P}hd {P}S {P}row {P}left {P}right {P}loRead {P}hiRead {P}rightBound'
        fr=f'{P}Owners {P}G {P}hd {P}S {P}row {P}left {P}right {P}loRead {P}hiRead {P}rightBound'
        S += [f'def {P}raw := rawStageTable2039 {full}',
            f'def {P}factorL := stageFactorLeft2039 {P}Owners {P}hL {P}S {P}row',
            f'def {P}factorR := stageFactorRight2039 {fr}',
            f'theorem {P}factors (t:Fin {nt}) : {P}raw t={P}factorL t*{P}factorR t := rawStageTable_factors2039 {full} t',
            '#print axioms '+P+'Valid','#print axioms '+P+'factors']+foot
        write(out/(mod(P+'Stages')+'.lean'),S)
        for j,t in enumerate(stages):
            pn=P+f'Stage{j:03}'
            phys=productNS(key,t['physical']);pivot=productNS(key,t['pivot'])
            W=t['len'];nr=len(t['new']);np=len(t['prior']);oc=t['origCount']
            S=hdr([mod(P+'Stages'),phys,pivot])
            S += [f'theorem {pn}Left : {P}factorL {j}={phys}.data.L {oc} {e} {p} := by',
                  '  apply actualZModMatrixRead2039','  · decide +kernel','  · decide +kernel',
                  f'theorem {pn}Right : {P}factorR {j}={phys}.data.R {W} {e} {p} := by',
                  '  apply actualZModMatrixRead2039','  · decide +kernel','  · decide +kernel',
                  f'theorem {pn}Raw : {P}raw {j}={phys}.data.result {oc} {W} {p} := by',
                  f'  rw [{P}factors,{pn}Left,{pn}Right]',f'  exact {phys}.data_sound',
                  f'theorem {pn}Input : {P}S.packedInput {j} ({phys}.data.result {oc} {W} {p})={pivot}.data.R {W} {oc+np} {p} := by',
                  '  apply actualZModMatrixRead2039','  · decide +kernel','  · decide +kernel',
                  f'theorem {pn}Coef : {P}S.packedCoef {j}={pivot}.data.L {nr} {oc+np} {p} := {P}Literal.packedCoef_read {nt} {k*L} {q*d} {p} {P}Valid {j}',
                  f'theorem {pn}Product : {P}S.packedCoef {j}*{P}S.packedInput {j} ({P}raw {j})={P}S.localU {j} := by',
                  f'  rw [{pn}Raw,{pn}Input,{pn}Coef]',f'  exact {pivot}.data_sound',
                  '#print axioms '+pn+'Product']+foot
            write(out/(mod(pn)+'.lean'),S)
        S=hdr([mod(P+f'Stage{j:03}') for j in range(nt)]+['Mathlib.Tactic.FinCases'])
        S += [f'theorem {P}Product (t:Fin {nt}) : {P}S.packedCoef t*{P}S.packedInput t ({P}raw t)={P}S.localU t := by',
            '  fin_cases t']+[f'  · exact {P}Stage{j:03}Product' for j in range(nt)]
        S += [f'theorem {P}Part : FACombo.Part {a} {b} {r} {n} {k} :=',
             f'  part_of_actual_packed_tables2039 {full} radialW_eq {P}rowRead {P}mask {P}Product',
             '#print axioms '+P+'Part']+foot
        write(out/(mod(P+'Part')+'.lean'),S)
    S=hdr([mod('Period0Part'),mod('Period1Part'),'FAR5OriginalTwoPeriodsV32039'])
    S+=['theorem grid_r207_actual2039 : RectangularH3.GridSpan 13 21 100 207 := grid_r207_2039 Period0Part Period1Part','#print axioms grid_r207_actual2039']+foot
    write(out/(mod('Grid')+'.lean'),S)
    (out/'source_manifest.json').write_text(json.dumps({'status':'Source-only actual literal two-period assembly; no proof result until all modules actual strict/K/type','inputSHA':sha(src/'manifest.json'),'modules':{f.name:sha(f) for f in out.glob('*.lean')}},indent=2)+'\n')
def main():
    ap=argparse.ArgumentParser();ap.add_argument('input',type=Path);ap.add_argument('freshOutput',type=Path);ns=ap.parse_args()
    if os.environ.get('H3_R207_ASSEMBLY_SOURCE_APPROVED')!='1':raise SystemExit('NO RUN WITHOUT EXPLICIT APPROVAL')
    ns.freshOutput.mkdir(parents=False,exist_ok=False);emit(ns.input,ns.freshOutput)
if __name__=='__main__':main()

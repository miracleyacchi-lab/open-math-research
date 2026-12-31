#!/usr/bin/env python3
"""SOURCE ONLY R112 packed validity proof emitter. No products recomputed.
Each module consumes exact immutable WholePacked JSON digits already generated
from the fixed seed. Uses the actual PackedRectLiteral2039 sound theorem,
splits pure Nat validity by bounded row groups, and shares common right only
where the original projected data are exactly identical. One product per run;
no Lean or proof acceptance. Never import the old monolithic source module.
"""
from pathlib import Path
import argparse,json,os
from R112PhysicalOwnerSourceEmitter2039 import (
    read_inputs,read_product,Writer,arr,packedmod as packmod,NS,hdr,FOOT,
    TRANSCRIPT_SHA,REPLAY_SHA,MANIFEST_SHA,P)
FB='RectangularH3.FBOriginalV24'

def bounded_rows(w,data_module,prefix,dim,problems,step,group):
    assert dim>0 and step>0 and group>0
    parts=[(lo,min(step,dim-lo),prefix+f'Row{lo:03d}') for lo in range(0,dim,step)]
    modules=[]
    for off in range(0,len(parts),group):
        batch=parts[off:off+group];nm=prefix+f'Chunk{batch[0][0]:03d}';modules.append(nm)
        s=hdr([data_module,'Lean.Elab.Tactic.Omega']);audit=[]
        for lo,c,row in batch:
            tag=f'{lo:03d}'
            s += [f'def {row} (i:Fin {c}) : Fin {dim}:=⟨{lo}+i.val,by have h:=i.isLt;omega⟩']
            for name,pred in problems:
                s += [f'theorem {name}{tag} : ∀i:Fin {c}, '+pred.replace('@i',f'({row} i)')+
                      ' := by decide +kernel',f'#print axioms {name}{tag}']
                audit.append(NS+'.'+name+tag)
        w.lean(nm,s+FOOT);w.audit(nm,audit)
    nm=prefix+'Valid';s=hdr(modules+['Lean.Elab.Tactic.Omega']);audit=[]
    for name,pred in problems:
        s += [f'theorem {name} : ∀i:Fin {dim}, '+pred.replace('@i','i')+' := by','  intro i']
        for lo,c,row in parts:
            th=name+f'{lo:03d}'
            if lo+c<dim:
                s += [f'  by_cases hr:i.val<{lo+c}',f'  · let j:Fin {c}:=⟨i.val-{lo},by omega⟩',
                      f'    have he:{row} j=i:=Fin.ext (by dsimp [{row},j];omega)',
                      f'    simpa only [he] using {th} j']
            else:
                s += [f'  let j:Fin {c}:=⟨i.val-{lo},by have h:=i.isLt;omega⟩',
                      f'  have he:{row} j=i:=Fin.ext (by dsimp [{row},j];omega)',
                      f'  simpa only [he] using {th} j']
        s += ['#print axioms '+name];audit.append(NS+'.'+name)
    w.lean(nm,s+FOOT);w.audit(nm,audit)
    return nm

def emit(w,M,packdir,name,step,group):
    rec=next(x for x in M['products'] if x['name']==name)
    m,k,n=rec['shape'];d=read_product(M,packdir,name,(m,k,n))
    assert all(len(d[f])==size for f,size in [('left',m),('right',k),('rem',m),('quotient',m),('wideRight',k),('wideRem',m),('wideQuotient',m)])
    nm=packmod(name);dm=nm+'Data';qualified='FACombo.R5.'+nm+'.data'
    P0='owner000Projected';common=(name.startswith('owner') and name.endswith('Projected') and name!=P0)
    ims=['FAR5PackedRectLiteralV52039']
    if common:
        d0=read_product(M,packdir,P0,(m,k,n))
        assert all(d[f]==d0[f] for f in ['right','wideRight','base','quotientBase'])
        ims.append(packmod(P0)+'Data')
    s=['import '+v for v in ims]+['namespace FACombo.R5','namespace '+nm,
        'def data : PackedRectLiteral2039 where']
    for f in ['left','right','rem','quotient','wideRight','wideRem','wideQuotient','base','quotientBase']:
        if common and f in ('right','wideRight','base','quotientBase'):v=packmod(P0)+'.data.'+f
        else:v=arr(d[f])
        s += ['  '+f+':='+v]
    s += ['#print axioms data','end '+nm,'end FACombo.R5','']
    w.lean(dm,s);w.audit(dm,[qualified])
    pfx='R112Packed'+name[0].upper()+name[1:]
    hc=pfx+'HC';hr=pfx+'HR';hq=pfx+'HQ';ht=pfx+'HT'
    qd='_root_.'+qualified;fb='_root_.'+FB
    rowpred=[(hr,f'{qd}.wideRem[@i.val]! = {fb}.spreadDigits {P} {qd}.base {n} {qd}.rem[@i.val]!'),
        (hq,f'{qd}.wideQuotient[@i.val]! = {fb}.spreadDigits {qd}.quotientBase {qd}.base {n} {qd}.quotient[@i.val]!'),
        (ht,f'{fb}.packedRowDot {P} {k} {qd}.left[@i.val]! (fun j:Fin {k}=>{qd}.wideRight[j.val]!) = {P}*{qd}.wideQuotient[@i.val]!+{qd}.wideRem[@i.val]!')]
    rv=bounded_rows(w,dm,pfx+'Out',m,rowpred,step,group)
    if not common:
        cv=bounded_rows(w,dm,pfx+'Right',k,[(hc,
            f'{qd}.wideRight[@i.val]! = {fb}.spreadDigits {P} {qd}.base {n} {qd}.right[@i.val]!')],step,group)
    qns='_root_.'+NS+'.'
    ims=[dm,rv]
    if common:ims += ['FAR5PackedRectCommonRight2039',packmod(P0)]
    else:ims += [cv]
    s=['import '+v for v in ims]+['namespace FACombo.R5','namespace '+nm,
        f'theorem data_valid : data.valid {m} {n} {k} {P} := by']
    if common:
        s += [f'  refine PackedRectLiteral2039.valid_of_common_right2039 data {packmod(P0)}.data {m} {n} {k} {P}',
          f'    {packmod(P0)}.data_valid rfl rfl rfl rfl ?_ {qns+hr} {qns+hq} {qns+ht}',
          '  decide +kernel']
    else:
        s += [f'  refine ⟨?_,?_,?_,?_,?_,?_,{qns+hc},{qns+hr},{qns+hq},{qns+ht}⟩']+['  · decide +kernel']*6
    s += [f'theorem data_sound : data.L {m} {k} {P} * data.R {n} {k} {P} = data.result {m} {n} {P} :=',
          f'  data.sound {m} {n} {k} {P} data_valid','#print axioms data_valid','#print axioms data_sound',
          'end '+nm,'end FACombo.R5','']
    w.lean(nm,s);w.audit(nm,['FACombo.R5.'+nm+'.data_valid','FACombo.R5.'+nm+'.data_sound'])
    return {'name':name,'shape':[m,k,n],'dataModule':dm,'proofModule':nm,
      'commonRightBase':P0 if common else None,'rowsPerChunk':step,
      'chunksPerModule':group,'status':'source-only exact original packed input; no product computed'}

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('transcript',type=Path);ap.add_argument('replay',type=Path);ap.add_argument('packdir',type=Path);ap.add_argument('freshOutput',type=Path)
    ap.add_argument('--product',required=True);ap.add_argument('--step',type=int);ap.add_argument('--group',type=int)
    a=ap.parse_args()
    if os.environ.get('H3_R112_PACKED_SOURCE_APPROVED')!='1':raise SystemExit('NO RUN WITHOUT EXPLICIT PARENT APPROVAL')
    _,M=read_inputs(a.transcript,a.replay,a.packdir)
    names={t['name']:t['shape'] for t in M['products']};assert a.product in names
    wide=max(names[a.product])>=240
    step=a.step if a.step is not None else (4 if wide else 6)
    group=a.group if a.group is not None else (4 if wide else 5)
    assert 1<=step<=24 and 1<=group<=16
    a.freshOutput.mkdir(parents=False,exist_ok=False)
    w=Writer(a.freshOutput)
    result=emit(w,M,a.packdir,a.product,step,group)
    manifest={'status':'source only, no actual Lean nor product recomputation','inputSHA':TRANSCRIPT_SHA,'replaySHA':REPLAY_SHA,'packedManifestSHA':MANIFEST_SHA,
       'result':result,'files':w.files,'productsPlan':names}
    (w.out/'source_manifest.json').write_text(json.dumps(manifest,indent=2)+'\n')
    print(json.dumps({'status':manifest['status'],'files':len(w.files),'sourceBytes':w.size,'result':result},indent=2))
if __name__=='__main__':main()

#!/usr/bin/env python3
"""Source-only intake for a SINGLE existing compact FA arithmetic shard.

Never executes Lean, validates any row, searches, or evaluates a width.
The accepted generic adapter independently rechecks a,b,r,cHigh; an incorrect
or missing proposed index cannot prove a row. New semantic checks must pass
strict + independent K in the actual selected environment, not just here.
"""
import argparse, hashlib, json, re
from pathlib import Path
sha = lambda b: hashlib.sha256(b).hexdigest()

def require_name(s):
    if not re.fullmatch(r'[A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)*', s):
        raise ValueError(f'Invalid Lean identifier: {s!r}')
    return s

def fixed_input(path, expected):
    data=path.read_bytes()
    if sha(data)!=expected: raise ValueError(f'SHA mismatch: {path.name}')
    return data

def verify_selected(obj, manifest, manifest_sha, status, type_status):
    # A future explicit selected replay acceptance manifest, not an original
    # physical module or SOURCE-only generator. All relative paths must be in
    # that same accepted directory. No filesystem modification.
    base=manifest.parent.resolve()
    files={}
    for line in fixed_input(manifest,manifest_sha).decode().splitlines():
        m=re.fullmatch(r'([a-f0-9]{64})  (.+)',line)
        if not m: raise ValueError('Invalid acceptance manifest entry')
        h,n=m.groups(); p=(base/n).resolve()
        if not p.is_relative_to(base) or p==manifest.resolve():
            raise ValueError('Rejected unsafe/self-referential manifest member')
        if p in files: raise ValueError("Duplicate acceptance manifest member")
        fixed_input(p,h); files[p]=h
    obj=obj.resolve()
    if obj not in files or obj.suffix!='.olean':
        raise ValueError('Selected target object not in exact accepted manifest')
    # Explicit target and type-audit status names supplied by the accepted
    # stage's custodian; never rely on an unrelated successful file.
    status=status.resolve(); type_status=type_status.resolve()
    for p in (status,type_status):
        if p not in files or not p.name.endswith('.status.txt'):
            raise ValueError('Actual target/type status not in acceptance manifest')
        if not {'strict_exit=0','K_exit=0'}.issubset(p.read_text().splitlines()):
            raise ValueError('Missing successful actual target/type strict/K status')
    if status==type_status:
        fields=set(status.read_text().splitlines())
        if not ({'import_audit_exit=0','import_audit_K_exit=0'}<=fields or
                {'exact_type_exit=0','exact_type_K_exit=0'}<=fields):
            raise ValueError('Shared stage status requires exact type/import-audit evidence')
    return {'selected_module':require_name(obj.stem),'object_sha256':files[obj],
            'accepted_manifest_sha256':manifest_sha,'checked_manifest_members':len(files),
            'target_status_sha256':files[status],'type_status_sha256':files[type_status]}

def main():
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument('--manifest',type=Path,required=True)
    a.add_argument('--manifest-sha256',required=True)
    a.add_argument('--output',type=Path,required=True)
    a.add_argument('--mode',choices=['lookup','new-selected','reuse-selected'],default='lookup')
    a.add_argument('--max-rows',type=int,default=16)
    a.add_argument('--selected-object',type=Path)
    a.add_argument('--selected-manifest',type=Path)
    a.add_argument('--selected-manifest-sha256')
    a.add_argument('--selected-status',type=Path)
    a.add_argument('--selected-type-status',type=Path)
    a.add_argument('--checker',choices=['check','fastCheck'],default='check')
    a.add_argument('--reuse-root')
    a.add_argument('--inhabited-root')
    n=a.parse_args()
    raw=fixed_input(n.manifest,n.manifest_sha256)
    m=json.loads(raw)
    basename=Path(m['source'])
    if basename.name!=m['source'] or basename.suffix!='.lean': raise ValueError('Malformed source file path')
    shard=require_name(basename.stem)
    source=fixed_input(n.manifest.parent/basename,m['source_sha256']).decode()
    # Only original explicitly preserved table keys, no arithmetic decisions.
    keys=m['row_keys']; count=m['row_count']
    if type(count)!=int or not (1<=count==len(keys)<=n.max_rows<=64): raise ValueError('Invalid bounded shard size')
    seen=set(); rows=[]
    for i,key in enumerate(keys):
        t=tuple(key[k] for k in ('a','b','c','r'))
        if any(type(x)!=int or x<0 for x in t): raise ValueError('Non-natural key')
        a0,b0,c0,r0=t
        if (a0,b0,r0) in seen: raise ValueError('Ambiguous duplicate lookup; use a different shard')
        seen.add((a0,b0,r0)); rows.append({'i':i,'a':a0,'b':b0,'c':c0,'r':r0})
    ns=shard+'SelectedPaid2039'
    module=ns if n.mode!='lookup' else shard+'Lookup2039'
    lines=['import FinitePostDPGenericGridProducer2039']
    selected=None
    if n.mode!='lookup':
        if not all([n.selected_object,n.selected_manifest,n.selected_manifest_sha256,n.selected_status,n.selected_type_status]):
            raise ValueError('Concrete source requires an explicitly sealed selected actual object')
        selected=verify_selected(n.selected_object,n.selected_manifest,n.selected_manifest_sha256,n.selected_status,n.selected_type_status)
        lines.append('import '+selected['selected_module'])
        # Accepted original schemas and named root signatures are inspected
        # from the preserved original sources. No projection/typeclass is
        # guessed when `reuse-selected` imports an already verified shard.
        family=re.match(r'^FAScalarBool(1451|869|76|329|809|41|6)Rows',shard)
        if not family: raise ValueError('Expected exact FA Boolean table source name')
        family=family.group(1)
        S='RectangularH3.FA2039S.ScalarPacketTable2039'
        tail = {'1451':'','869':'','76':'.GroupTable','329':'.GroupTable','41':'.GroupTable','809':'.DirectTable','6':'.ColorTable'}[family]
        owner=S+tail; rowtype=S+'.Row'
        root=owner+'.'+{'': 'grid_of_scalar_row','.GroupTable':'grid_of_group_row','.DirectTable':'grid_of_direct_row','.ColorTable':'grid_of_color_row'}[tail]
        if n.checker=='fastCheck' and tail not in ('','.GroupTable'):
            raise ValueError('No identified original fastCheck for this family')
        valid=owner+'.Row.valid'; check=owner+'.Row.'+n.checker; sound=check+'_sound'
    lines+=['','/-! SOURCE ONLY. Proposed lookup from an exact existing manifest.',
            'No candidate membership, row validation, GridSpan, or local .all asserted',
            'by this generator. Every actual proof still needs strict/type/K. -/',
            'open RectangularH3 RectangularH3.Backwards107',
            'open RectangularH3.DotFiniteCoverage2039 RectangularH3.DotFiniteNarrow2039',
            'namespace '+module,'',
            f'def lookup2039 (x : RankRow2039) : Option (Fin {count}) :=',
            '  match x.a, x.b, x.r with']
    for row in rows:
        lines.append(f"  | {row['a']}, {row['b']}, {row['r']} => some ⟨{row['i']}, by decide⟩")
    lines+=['  | _, _, _ => none','']
    if n.mode=='lookup':
        lines+=['universe u',f'def proposedPaidRecord2039 {{T : Type u}} {{B : Scope}}',
            '    (key : GridProducerKey2039 T) (valid : T → Prop)',
            '    (produce : ∀F,valid F→GridSpan (key.a F) (key.b F) (key.c F) (key.r F))',
            f'    (rows : Fin {count} → T) (all_valid : ∀i,valid (rows i)) : GridPaidSoundChecker2039 B :=',
            '  gridProducerRosterPaidRecord2039 key valid produce rows lookup2039 all_valid','']
    else:
        lines+=['set_option maxRecDepth 100000','set_option maxHeartbeats 15000000','']
        if n.mode=='new-selected':
            # New data check only for a shard never previously verified.
            # Array.get with proof avoids importing guessed Inhabited instance
            # metadata, which selected declarations may not register.
            donor_match=re.search(r'^def donors : Array \S+ := (#\[.*\])$',source,re.M)
            row_match=re.search(r'^def rows : Array \S+ := (#\[.*\])$',source,re.M)
            if not donor_match or not row_match: raise ValueError('Expected exact original one-line array source')
            lines+=[f'def donors : Array {owner}.Donor := {donor_match.group(1)}',
                    f'def rows : Array {rowtype} := {row_match.group(1)}',
                    f'def rowAt2039 (i : Fin {count}) : {rowtype} :=',
                    f'  rows[i.val]\'(by change i.val < {count}; exact i.isLt)',
                    f'def valid2039 (F : {rowtype}) : Prop := {valid} donors F',
                    f'def check2039 (F : {rowtype}) : Bool := {check} donors F',
                    f'theorem all_checked2039 : ∀i : Fin {count}, check2039 (rowAt2039 i)=true := by decide +kernel',
                    f'theorem all_valid2039 : ∀i : Fin {count}, valid2039 (rowAt2039 i) :=',
                    f'  fun i=>{sound} donors (rowAt2039 i) (all_checked2039 i)',
                    '']
            donors='donors'
        else:
            # Exactly previously verified row data and all_valid proof, now
            # present in a selected module. No repeat all_checked or decide.
            # Use only the actual original Inhabited declaration if needed;
            # it must be in the actual selected audited closure.
            reuse=require_name(n.reuse_root or '')
            inst=require_name(n.inhabited_root or '')
            donors=reuse+'.donors'
            lines+=[f'local instance : Inhabited {rowtype} := {inst}',
                    f'def rowAt2039 (i : Fin {count}) : {rowtype} := {reuse}.rows[i.val]!',
                    f'def valid2039 (F : {rowtype}) : Prop := {valid} {donors} F',
                    f'theorem all_valid2039 : ∀i : Fin {count}, valid2039 (rowAt2039 i) := {reuse}.all_valid','']
        lines+=[f'def key2039 : GridProducerKey2039 {rowtype} :=',
                f'  ⟨{rowtype}.a,{rowtype}.b,{rowtype}.c,{rowtype}.r⟩',
                f'def paidRecord2039 {{B : Scope}} : GridPaidSoundChecker2039 B :=',
                f'  gridProducerRosterPaidRecord2039 key2039 valid2039 ({root} {donors}) rowAt2039 lookup2039 all_valid2039',
                '#print axioms all_valid2039','#print axioms paidRecord2039','']
    if n.mode=='lookup': lines+=['#print axioms proposedPaidRecord2039']
    lines+=[f'end {module}','']
    data='\n'.join(lines).encode()
    n.output.mkdir(parents=True,exist_ok=False)
    file=n.output/(module+'.lean'); file.write_bytes(data)
    plan={'status':'SOURCE ONLY; no Lean or numerical checks/evaluation', 'mode':n.mode,
          'input_manifest':n.manifest.name,'input_manifest_sha256':n.manifest_sha256,
          'input_source':m['source'],'input_source_sha256':m['source_sha256'],
          'generator_sha256':sha(Path(__file__).read_bytes()), 'output_source':file.name,'output_source_sha256':sha(data),
          'row_keys_with_proposed_fin_index':rows,'selected_actual_object':selected,
          'required_original_roots':None if n.mode=='lookup' else {'row_type':rowtype,'donor_type':owner+'.Donor','producer':root,'valid':valid,'check':check,'check_sound':sound},
          'scope':'Lookup arbitrary proposal; accepted gridProducerRosterPaidRecord2039 rechecks original literal a,b,r,cHigh and requires actual physical valid→GridSpan + genuine all_valid. No local .all or true residual closure. If new-selected, actual all_checked/all_valid must be proved only for previously unverified pure shard; if reuse-selected, no validation replay.'}
    p=n.output/'INTAKE-SOURCE.json'; p.write_text(json.dumps(plan,indent=2,sort_keys=True)+'\n')
    manifest=''.join(f'{sha(x.read_bytes())}  {x.name}\n' for x in sorted(n.output.iterdir()) if x.is_file())
    (n.output/'INTAKE-SOURCE.sha256').write_text(manifest)
    print(file.name,sha(data),'rows',count,'mode',n.mode,'SOURCE ONLY')
if __name__=='__main__': main()

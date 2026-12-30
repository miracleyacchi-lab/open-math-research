#!/usr/bin/env python3
"""Source-only bounded DP witness extraction and local certificate template.

Never evaluates DP.fast, old tests, new geometry, or global candidate tables.
Only a chosen contiguous width group *within a short archive prefix* is used
as arbitrary proposed lookup data. Missing lookup entries imply no exclusion.
The emitted Lean `verified` theorem parameter remains an actual proof obligation;
oldSound and new paid/grid proof arguments cannot be filled from candidate ledgers.
"""
import argparse,csv,hashlib,json,re
from pathlib import Path
from zipfile import ZipFile

ARCHIVE_SHA="63054a508d4b6c085704f6506db0e7655d91a0ede83fdafd053957ac7640e9d8"
ENTRY="fa/FA-DP29-positive.tsv"
def sha(b:bytes)->str:return hashlib.sha256(b).hexdigest()
def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('archive',type=Path)
    ap.add_argument('fresh_output',type=Path)
    ap.add_argument('--group-index',type=int,default=1)
    ap.add_argument('--max-data-lines',type=int,default=12)
    args=ap.parse_args()
    if not (0<=args.group_index<8 and 1<=args.max_data_lines<=32):raise SystemExit('hard bounded prefix; no broad reads')
    if args.fresh_output.exists():raise SystemExit('fresh output only')
    # Hash only the small compressed original archive, NOT the expanded tables.
    if sha(args.archive.read_bytes())!=ARCHIVE_SHA:raise SystemExit('wrong source archive hash')
    groups=[];seen=0;ended=False;head=b''
    with ZipFile(args.archive) as z:
        with z.open(ENTRY) as f:
            head=f.readline();keys=head.decode('utf-8').rstrip('\n\r').split('\t')
            if keys!=['a','b','cHigh','r','E','L','cLow','gcd(a,r)','k','w']:raise SystemExit('unexpected data schema')
            for _ in range(args.max_data_lines):
                line=f.readline()
                if not line:
                    ended=True;break
                seen+=1
                fields=line.decode('utf-8').rstrip('\n\r').split('\t')
                if len(fields)!=len(keys) or any(not re.fullmatch(r'[0-9]+',x) for x in fields):raise SystemExit('non-Nat candidate field')
                row=dict(zip(keys,map(int,fields)));width=(row['a'],row['b'])
                if not groups or groups[-1][0]!=width:
                    if len(groups)>args.group_index:
                        ended=True;break # reached first following width; no broad read
                    groups.append((width,[]))
                groups[-1][1].append((row,sha(line)))
    if len(groups)<=args.group_index or not ended:raise SystemExit('target group not bounded/complete within prefix; do not extend scan automatically')
    (a,b),pairs=groups[args.group_index]
    rows=[row for row,_ in pairs]
    assert 13<=a<=24 and a<=b<=64 and rows and len(rows)<=args.max_data_lines
    if len({x['r'] for x in rows})!=len(rows):raise SystemExit('duplicate rank lookup in selected prefix')
    # Input sanity only; no DP/Hall/old/new proof evaluation.
    assert all(2<=x['k']<=4 and x['r']<=931 for x in rows)
    name=f'FAWidth{a}x{b}'
    ns=f'DotWidth{a}x{b}2039'
    data_name=f'{name}DPData2039'
    cert_name=f'{name}Certificate2039'
    data=f'''import FinitePostDPExecutableArithmetic2039

/-! SOURCE-ONLY candidate DP lookup extracted from a bounded contiguous prefix
    of an archived positive TSV. It is NOT a verified hit set or residual
    roster; dpHitNumeric2039 rechecks actual original semantics. -/
namespace RectangularH3.DotFiniteCoverage2039.{ns}

def dpLookup2039 : ExecutableDPWitness2039 := fun x =>
  if x.a={a} ∧ x.b={b} then (
    match x.r with
'''
    data+=''.join(f"    | {x['r']} => some ({x['k']},{x['w']})\n" for x in rows)
    data+='''    | _ => none)
  else none
'''+f'\nend RectangularH3.DotFiniteCoverage2039.{ns}\n'
    cert=f'''import {data_name}
import FinitePostDPOneWidthChunk2039
import FinitePostDPOldArithmetic2039

/-! SOURCE-ONLY exact local proof template. The extracted DP proposals are
    rechecked by the accepted actual checker; candidate old negatives and
    candidate new positives do not supply proofs. Every `verified` argument
    is the real local arithmetic `.all=true` obligation, NOT a theorem here. -/
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
open RectangularH3.Reduction980
namespace RectangularH3.DotFiniteNarrow2039.{ns}
open RectangularH3.DotFiniteCoverage2039
open RectangularH3.DotFiniteCoverage2039.{ns}

def chunkCheck2039 (oldCheck paidCheck : RankRow2039 → Bool) : Bool :=
  (executableResidualSlice2039 oldArithmeticNumeric2039 dpLookup2039 931 {a} {b}).all
    (fun x=>oldCheck x || paidCheck x)

/-- Proof record for just this width; use the actual local arithmetic proof
    only after all soundness ingredients are available. -/
def chunkShard2039 (oldCheck paidCheck : RankRow2039 → Bool)
    (verified : chunkCheck2039 oldCheck paidCheck=true) :
    WidthShard2039 oldArithmeticNumeric2039 oldCheck paidCheck dpLookup2039 931 :=
  oneWidthShard2039 oldArithmeticNumeric2039 oldCheck paidCheck dpLookup2039 931 {a} {b} verified

/-- Actual local GuardedCover, not a claim of full global FA coverage. -/
theorem chunkGuardedCover2039 (P : Scope) (oldCheck paidCheck : RankRow2039 → Bool)
    (oldSound : ∀ x, oldCheck x=true → ¬ExactRowGuard2039 PostDPFA2039 x)
    (paidSound : ∀ x, paidCheck x=true → P x.a x.b (smallRankHigh0225 x.a x.b x.r))
    (verified : chunkCheck2039 oldCheck paidCheck=true) :
    GuardedCover2039 (AtWidth2039 PostDPFA2039 {a} {b}) P :=
  guardedCover_of_oneWidthChunk2039 oldArithmeticNumeric2039 oldCheck paidCheck dpLookup2039 931 {a} {b}
    (fun _ raw w=>mem_executableSliceA2039 oldArithmeticNumeric2039 dpLookup2039 raw w
      (oldArithmeticNumeric_of_postFA2039 raw w)) oldSound paidSound verified

/-- Preferred direct-grid route for actual new conditional row proofs. -/
theorem chunkBox1932039 (oldCheck paidCheck : RankRow2039 → Bool)
    (oldSound : ∀ x, oldCheck x=true → ¬ExactRowGuard2039 PostDPFA2039 x)
    (paidSound : ∀ x, paidCheck x=true → ExactGridRowCover2039 PostDPFA2039 x)
    (verified : chunkCheck2039 oldCheck paidCheck=true) :
    Box193 (AtWidth2039 PostDPFA2039 {a} {b}) :=
  box193_of_oneWidthGridChunk2039 oldArithmeticNumeric2039 oldCheck paidCheck dpLookup2039 931 {a} {b}
    (fun _ raw w=>mem_executableSliceA2039 oldArithmeticNumeric2039 dpLookup2039 raw w
      (oldArithmeticNumeric_of_postFA2039 raw w)) oldSound paidSound verified

#print axioms chunkShard2039
#print axioms chunkGuardedCover2039
#print axioms chunkBox1932039
end RectangularH3.DotFiniteNarrow2039.{ns}
'''
    meta={'status':'SOURCE-ONLY bounded lookup from archive prefix. No actual DP or old/new arithmetic evaluation; no accepted local certificate or true residual count. Missing lookup has no nonhit implication. Actual verified/soundness hypotheses remain explicit.', 'archive_sha256':ARCHIVE_SHA,'member':ENTRY,'header_sha256':sha(head),'read_data_lines':seen,'max_data_lines':args.max_data_lines,'group_index':args.group_index,'width':[a,b],'lookup_rows':[{**r,'line_sha256':s} for r,s in pairs]}
    args.fresh_output.mkdir()
    (args.fresh_output/(data_name+'.lean')).write_text(data,encoding='utf-8')
    (args.fresh_output/(cert_name+'.lean')).write_text(cert,encoding='utf-8')
    (args.fresh_output/'candidate_lookup_source.json').write_text(json.dumps(meta,indent=2)+'\n')
    (args.fresh_output/'SOURCE.sha256').write_text(''.join(f'{sha(p.read_bytes())}  {p.name}\n' for p in sorted(args.fresh_output.iterdir()) if p.is_file()))
    print(json.dumps({'width':[a,b],'candidate_rows_read':len(rows),'archive_data_lines_inspected':seen,'status':'source only, no evaluation','source_manifest_sha256':sha((args.fresh_output/'SOURCE.sha256').read_bytes())}))
if __name__=='__main__':main()

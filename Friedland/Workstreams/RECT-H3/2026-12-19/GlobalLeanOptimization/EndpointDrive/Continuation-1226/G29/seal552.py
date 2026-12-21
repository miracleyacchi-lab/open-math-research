from datetime import datetime, timezone
from pathlib import Path
import hashlib, os, re, shutil, tarfile
root=Path.cwd()
prior=root/'h3-g29-rehydrate'; q=prior/os.environ.get('G29_SEAL_WORKER','left32/next520')
def h(p): return hashlib.sha256(p.read_bytes()).hexdigest()
src_manifest={p:v for v,p in (line.split() for line in (q/'SOURCE-SHA256').read_text().splitlines())}
for p,v in src_manifest.items(): assert h(q/p)==v
order=[('G29Temporal32At520_01LData','row-split')]+[(f'G29Temporal32At520_01LRows{lo}','row-split') for lo in range(0,1041,64)]+[('G29Temporal32At520_01L','row-split'),('G29Temporal01LActual32At520Core',''),('G29Temporal01LActual552Joined',''),('G29Small01LeftPolyPrefix552','')]
observed=(Path(__file__).parent/'RUN-OBSERVED.log').read_bytes()
if q.name.endswith('-candidate'):
    observed=re.sub(rb'^candidate_guard_wait_ms=',b'module=G29Temporal32At520_01LData guard_wait_ms=',observed,flags=re.M)
accepted={}; recovered={}
def metrics(f):
    m=re.fullmatch(r'wall=([0-9.]+) peakKiB=([0-9]+) exit=0\n',f.read_text())
    assert m,f
    return float(m[1]),int(m[2])
for m,sub in order:
    src=q/sub/(m+'.lean'); p=q/'log'; receipt=p/(m+'.accepted'); obj=q/'obj'/(m+'.olean')
    match=re.search(rb'^'+m.encode()+rb' strict-independent ([0-9a-f]{64}) guard_held_ms=([0-9]+)$',observed,re.M)
    # Recover only a row explicitly begun in the bounded group and reused after
    # that group's watchdog exit. Actual Lean and checker receipts are required below.
    recovered_match=None
    row_id=re.fullmatch(r'G29Temporal32At520_01LRows([0-9]+)',m)
    if not match and row_id and receipt.is_file() and obj.is_file() and obj.stat().st_size:
        begins=list(re.finditer(rb'^module='+m.encode()+rb' guard_wait_ms=[0-9]+$',observed,re.M))
        if begins:
            begin=begins[-1]
            opens=list(re.finditer(rb'^pair=(Rows[0-9]+,Rows[0-9]+) group_guard_wait_ms=[0-9]+$',observed[:begin.start()],re.M))
            if opens:
                pair=opens[-1]
                between=observed[pair.end():begin.start()]
                if (b'Rows'+row_id[1].encode() in pair[1].split(b',') and
                    not re.search(rb'^pair=.* group_guard_held_ms=',between,re.M)):
                    closes=re.search(rb'^pair='+pair[1]+rb' group_guard_held_ms=([0-9]+) group_exit=(124|137)$',observed[begin.end():],re.M)
                    if closes:
                        position=begin.end()+closes.start()
                        after=observed[begin.end()+closes.end():]
                        if re.search(rb'^module='+m.encode()+rb' accepted-reused$',after,re.M):
                            recovered_match=(position,closes[0].decode())
    if not match and not recovered_match: continue
    verified_attempt_prefixes=[]
    for strict in p.glob(m+'*.strict'):
        pre=strict.with_suffix('')
        if not re.fullmatch(re.escape(m)+r'(?:\.[0-9]+)?',pre.name): continue
        fk=p/(pre.name+'.kernel'); fh=p/(pre.name+'.olean.sha256')
        if not fk.is_file(): continue
        if not recovered_match and not fh.is_file(): continue
        if not all(re.fullmatch(r'wall=[0-9.]+ peakKiB=[0-9]+ exit=0\n',f.read_text()) for f in (strict,fk)): continue
        if recovered_match:
            if not obj.stat().st_mtime_ns <= strict.stat().st_mtime_ns <= fk.stat().st_mtime_ns <= receipt.stat().st_mtime_ns: continue
            if fh.is_file() and fh.read_text().split() and fh.read_text().split()[0]!=h(obj): continue
        elif not fh.read_text().split() or fh.read_text().split()[0]!=h(obj):
            continue
        verified_attempt_prefixes.append((strict.stat().st_mtime_ns,pre))
    if recovered_match and not verified_attempt_prefixes: continue
    assert verified_attempt_prefixes,m
    pre=max(verified_attempt_prefixes)[1]
    files=[receipt,*[p/(pre.name+'.'+e) for e in ('strict','kernel','log','kernel.log')]]
    assert receipt.read_text().split()==[h(src),'strict-independent']
    assert f'replaying {m}\n' in files[4].read_text()
    assert not re.search('sorryAx|Lean.ofReduceBool',files[3].read_text())
    if match:
        assert match[1].decode()==h(src)
        accepted[m]=(obj,files,int(match[2]),match.start())
    else:
        recovered[m]=(p/(pre.name+'.olean.sha256'),recovered_match[1])
        accepted[m]=(obj,files,None,recovered_match[0])
label=datetime.now(timezone.utc).strftime('%Y%m%dT%H%M%SZ')+f'-{len(accepted):02d}sealed'
out=Path(__file__).parent/label; out.mkdir()
payload=out/'payload'; payload.mkdir()
def cp(src,dst):
    dst.parent.mkdir(parents=True,exist_ok=True); shutil.copyfile(src,dst)
for fn in ('run.sh','emit_next520.py','generation.log','SOURCE-SHA256','STAGING.txt',*src_manifest):
    cp(q/fn,payload/fn)
for m,(obj,files,*_) in accepted.items():
    cp(obj,payload/'obj'/obj.name)
    for f in files: cp(f,payload/'log'/f.name)
(out/'RUN-OBSERVED.log').write_bytes(observed)
for f in (Path(__file__).parent/'candidate552-observation').iterdir():
    if f.is_file(): cp(f,out/'candidate552-observation'/f.name)
# Keep failed/timed-out phase logs as observations only. Never restore these
# files as completed proof receipts, and do not count them in sealed timings.
attempt_observations=[]
for m,_ in order:
    ledger=q/'log'
    for fail_strict in sorted(ledger.glob(m+'*.strict')):
        pre=fail_strict.with_suffix('')
        if not re.fullmatch(re.escape(m)+r'(?:\.[0-9]+)?',pre.name): continue
        if m in accepted and fail_strict==accepted[m][1][1]: continue
        # The successful later receipt already exists for this module, so older
        # attempt logs cannot still be in flight or be accepted by this archive.
        if m not in accepted: continue
        files=[f for suffix in ('strict','kernel','log','kernel.log') if (f:=ledger/(pre.name+'.'+suffix)).is_file()]
        attempt_observations.append(f'{m}\t{pre.name}\tarchived observation; unaccepted attempt')
        for f in files: cp(f,out/'UNACCEPTED-ATTEMPTS'/f.name)
if attempt_observations:
    (out/'UNACCEPTED-ATTEMPTS.tsv').write_text('\n'.join(attempt_observations)+'\n')

if recovered:
    msg='A 16s short-group watchdog killed trailing presentation/completion output. A row is accepted below only with both exact raw zero exits, the independent replay line, the source-bound acceptance stamp, stable object digest, and matching group/reused journal. No missing per-module hold was estimated; whole-pair hold counts once. No accepted proof was rerun.'+chr(10)
    for m,(orig,group) in recovered.items():
        obj,files,*_=accepted[m]
        source=q/'row-split'/(m+'.lean')
        msg+=f'{m}: {group}'+chr(10)
        msg+=''.join(f'{h(f)}  {f.relative_to(q)}'+chr(10) for f in (source,obj,*files))
        if orig.is_file():
            msg+=f'{h(orig)}  {orig.relative_to(q)}'+chr(10)
            cp(orig,out/'recovered'/(orig.name+'.original'))
        else:
            msg+=f'No original presentation checksum: {orig.relative_to(q)}'+chr(10)
    (out/'RECOVERED-STDOUT.txt').write_text(msg)
tsv='state\tmodule\tsource_path\tsource_sha256\tolean_sha256\tstrict_s\tstrict_peakKiB\tkernel_s\tkernel_peakKiB\tguard_wait_ms\tguard_held_ms\n'
sums=[0,0,0,0]; peak=[0,0]
for m,sub in order:
    src=q/sub/(m+'.lean'); row=[m,src.relative_to(q).as_posix(),h(src)]
    if m in accepted:
        obj,files,held,seen=accepted[m]
        s1,p1=metrics(files[1]); s2,p2=metrics(files[2])
        waited=int(re.findall(rb'^module='+m.encode()+rb' guard_wait_ms=([0-9]+)$',observed[:seen],re.M)[-1])
        row=['sealed strict-independent',*row,h(obj),f'{s1:.3f}',str(p1),f'{s2:.3f}',str(p2),str(waited),'' if held is None else str(held)]
        sums=[sums[0]+s1,sums[1]+s2,sums[2]+waited,sums[3]+(held or 0)]; peak=[max(peak[0],p1),max(peak[1],p2)]
    else: row=['staged unsealed',*row,*['']*7]
    tsv+='\t'.join(row)+'\n'
(out/'ACCEPTANCE.tsv').write_text(tsv)
req=[
'h3-restored-v4/lean-toolchain','h3-restored-v4/lake-manifest.json',
'h3-g29-rehydrate/run_timed.py','h3-g29-rehydrate/left32/emit_split.py',
'h3-g29-rehydrate/arithmetic-input/split_0_1_0.json',
'h3-g29-rehydrate/left32/next488/row-split/G29Temporal32At488_01LData.lean',
'h3-g29-rehydrate/left32/next488/log/G29Temporal32At488_01LData.accepted',
*('h3-g29-rehydrate/left32/next488/log/'+m+'.accepted' for m in ['G29Temporal01LActual520Joined','G29Small01LeftPolyPrefix520']),
*('h3-g29-rehydrate/obj/'+m+'.olean' for m in ['G29KrylovTemporal','G29KrylovTemporalBatch','G29Small01Tail0']),
*('h3-g29-rehydrate/left32/next488/obj/'+m+'.olean' for m in ['G29Temporal01LActual520Joined','G29Small01LeftPolyPrefix520'])]
(out/'BASELINE-SHA256').write_text(''.join(f'{h(root/p)}  {p}\n' for p in req))
# Distinguish owning acquisitions/releases from per-module probes inside groups.
groupwait=0; groupheld=0; inner_wait=0; inner_held=0; in_group=False
active_guard={}
for line in observed.decode().splitlines():
    gw=re.fullmatch(r'pair=Rows[0-9]+,Rows[0-9]+ group_guard_wait_ms=([0-9]+)', line)
    gh=re.fullmatch(r'pair=Rows[0-9]+,Rows[0-9]+ group_guard_held_ms=([0-9]+) group_exit=([0-9]+)', line)
    w=re.fullmatch(r'module=(\w+) guard_wait_ms=([0-9]+)',line)
    a=re.fullmatch(r'(\w+) strict-independent [0-9a-f]{64} guard_held_ms=([0-9]+)',line)
    if gw: groupwait+=int(gw[1]); in_group=True
    elif gh: groupheld+=int(gh[1]); in_group=False
    elif w: active_guard[w[1]]=(in_group,int(w[2]))
    elif a and a[1] in accepted:
        grouped,delay=active_guard[a[1]]
        if grouped: inner_wait+=delay; inner_held+=int(a[2])
for m in recovered:
    grouped,delay=active_guard[m]
    assert grouped
    inner_wait+=delay
# A partially observed group has no closed held interval here yet. Its own inner
# timings and any observed pre-acquisition are still available in the raw log.
combined_wait=(sums[2]-inner_wait+groupwait)/1000
combined_held=(sums[3]-inner_held+groupheld)/1000
pend=[m for m,_ in order if m not in accepted]
checkpoint=552 if not pend else 520
content=f'''# G29 resume checkpoint
Accepted 520 baseline portable archive SHA-256 cf03dd9900755f0bd61919e6e3a0f0bd223a862221910616da5b7df892e7485f. Restore the pinned 520 proofs Actual520Joined and Prefix520.
Left residual of physical pair (0,1), fixed G29 (25,47,75;608). Combined physical and Padé endpoint sealed: {checkpoint}. Current window 520→552: {len(accepted)}/22 fully sealed modules. First unsealed: {pend[0] if pend else 'none'}.
Sealed records only: strict {sums[0]:.3f}s, kernel {sums[1]:.3f}s, guard acquisition/availability {sums[2]/1000:.3f}s, sum of printed module holds {sums[3]/1000:.3f}s; peaks {peak[0]}/{peak[1]} KiB. For distinct acquired groups, acquisition wait totals {groupwait/1000:.3f}s and closed group hold totals {groupheld/1000:.3f}s. Deduplicated observed wait {combined_wait:.3f}s and hold {combined_held:.3f}s exclude inner module probes and exclude a still-open held interval. Wait and hold are not the same. RUN-OBSERVED.log is the live-run snapshot; only ACCEPTANCE.tsv sealed rows restore completed validations.
For receipts recovered after a short-group presentation timeout, see RECOVERED-STDOUT.txt; measured group hold is used instead of inventing a missing module hold. The endpoint requires both Actual552Joined and Prefix552. The physical-only proof may be sealed separately when the prefix proof is still in flight. Row shards alone do not advance it. Even 552 does not prove non-singularity. The target is 2082 moments; remaining equality indices at the sealed checkpoint: {2082-checkpoint}.
This is a delta for the 520-capable H3 recovery layout. It supplies portable .olean files for the newly sealed modules, not the preexisting transitive G29 overlay, Lean 4.33.1, or mathlib. BASELINE-SHA256 pins key existing inputs; restore the exact previously working base instead of rebuilding accepted proof work.
From the restored workspace root, run python /path/to/extracted/archive/restore.py to hash-check and add missing files. This never overwrites mismatched files. Then run bash {q.relative_to(root)}/run.sh with no arguments and use a new file if redirecting its output. The runner locks the existing continuation, skips matching accepted modules, and uses -j1/-M3350 plus 4,450,000 KiB and the independent checker. Do not run a duplicate live worker.
The generator uses the accepted time-520 lastTape, not a replay of the first 520 steps. For generating on a clean staging tree, set G29_NEXT to the staging directory at the same nesting level and run emit_next520.py; it also needs the archived stream_batches.py and emit_compact.py.
'''
(out/'README.md').write_text(content)
(out/'restore.py').write_text('''from pathlib import Path
import hashlib, shutil, re
b=Path(__file__).resolve().parent
root=Path.cwd()
def check(manifest,base):
    for line in (b/manifest).read_text().splitlines():
        sha,f=line.split('  ',1)
        assert re.fullmatch('[0-9a-f]{64}',sha)
        target=base/f
        assert target.resolve().is_relative_to(base.resolve()),f
        assert target.is_file() and hashlib.sha256(target.read_bytes()).hexdigest()==sha,f
check('SHA256SUMS',b)
check('BASELINE-SHA256',root)
q=root/'h3-g29-rehydrate/left32/next520'
src=b/'payload'
files=sorted(p for p in src.rglob('*') if p.is_file())
for f in files:
    dst=q/f.relative_to(src)
    if dst.exists():
        assert dst.read_bytes()==f.read_bytes(),f'local file differs; not overwritten: {dst}'
for f in files:
    dst=q/f.relative_to(src)
    if not dst.exists():
        dst.parent.mkdir(parents=True,exist_ok=True)
        with dst.open('xb') as g, f.open('rb') as r: shutil.copyfileobj(r,g)
print('Verified and restored H3 delta; use the saved continuation runner.')
'''.replace("h3-g29-rehydrate/left32/next520'",str(q.relative_to(root))+"'"))
files=sorted(f for f in out.rglob('*') if f.is_file())
(out/'SHA256SUMS').write_text(''.join(f'{h(p)}  {p.relative_to(out)}\n' for p in files))
arc=out.with_suffix('.tar.gz')
with tarfile.open(arc,'x:gz') as tar: tar.add(out,arcname=out.name)
(out.parent/(arc.name+'.sha256')).write_text(f'{h(arc)}  {arc.name}\n')
print(out); print(arc,arc.stat().st_size,h(arc))
print(content.splitlines()[2:4])

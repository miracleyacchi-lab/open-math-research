"""Audit public Git objects, not proof correctness. No Lean execution."""
import csv, hashlib, re, subprocess, sys
from collections import Counter
ROOT='Friedland/Workstreams/RECT-H3'
SNAP={
 'main':'c47b148dbdaca0e5167b77da283095be52876767',
 'foundation':'9445f2db0e73e816ea7a2013cda402fdcaac96ba',
 'non-eq':'250ff5bd457571789a7a969407d3b3bed12a0b3d',
 'wave36':'d367950139538e540e52769a5f49dd9bf3ef0db7',
 'eleven':'44444ad2b37ab88b1f32330e544027de08c1e8cb',
 'item4':'32066b278cf308f941c30ba94b67afad085b5cc6',
}
FOCUS=set('BoundaryPlateau PencilGrid39 MixedTerminal40 ThirdThinRemainder109 ThirdFiveGapComplete106 SixAllGapThree105 EightAllGapThree104 CenteredPairedCounts151 CenteredAcceptedPlan CenteredMaskChoice CenteredRawHistogram CenteredMaskRoster140 UniformGlobal WideAllThird35 OuterNearReceiverMinor54 SplitGeneralReceiverOpen186 CoreFanGridTerminal206 ProjectiveThirdQuotient130 MiddleFinal28 PaperOrder126 AxisGraphCoverage ExactScopeAlignment'.split())
objects={}
logs={}
for label,ref in SNAP.items():
    for ent in subprocess.check_output(['git','ls-tree','-rz',ref,'--',ROOT]).decode().split('\0'):
        if not ent: continue
        meta, path=ent.split('\t',1)
        mode, typ, oid=meta.split()
        if typ!='blob': continue
        if path.endswith('.lean'): objects.setdefault(oid,[]).append((label,path))
        elif '.log' in path: logs.setdefault(path.rsplit('/',1)[-1],set()).add((label,path,oid))
rx=re.compile(r'^\s*(?:(?:private|protected|noncomputable)\s+)*(?:theorem|lemma|def|abbrev)\s+([^ :{(\[\n]+)',re.M)
p=subprocess.Popen(['git','cat-file','--batch'],stdin=subprocess.PIPE,stdout=subprocess.PIPE)
write=csv.writer(sys.stdout,delimiter='\t',lineterminator='\n')
write.writerow(['sha','blob','snapshot','source','declarations-with-goal-text','nearby-log-candidates-NOT-provenance'])
n=matches=0
all_rows='--all' in sys.argv
for oid,places in objects.items():
    p.stdin.write((oid+'\n').encode()); p.stdin.flush()
    hdr=p.stdout.readline().decode().split()
    data=p.stdout.read(int(hdr[-1])); assert p.stdout.read(1)==b'\n'
    s=data.decode('utf8','replace')
    sigs=list(rx.finditer(s))
    hit=[]
    for m in sigs:
        sig=s[m.start():m.start()+2500].split(':=',1)[0]
        if re.search(r'\b(GridSpan|SpanAt|H3Exact)\b',sig): hit.append(m.group(1))
    n+=1; matches+=bool(hit)
    for label,path in places:
        stem=path.rsplit('/',1)[-1][:-5]
        if not (all_rows and hit or stem in FOCUS): continue
        near=[]
        for filename in (stem+'.log',stem+'.kernel.log',stem+'-replay.log'):
            for ll,lp,lo in sorted(logs.get(filename,())):
                if ll==label and lp.count('/')>7 and lp.split('/')[4:6]==path.split('/')[4:6]:
                    near.append(lo[:12]+':'+lp.split(ROOT+'/')[1])
        write.writerow([hashlib.sha256(data).hexdigest(),oid,label,path.split(ROOT+'/')[1],','.join(hit),'|'.join(near)])
p.stdin.close(); p.wait()
print(f'blob_count={n} regex_candidates={matches}',file=sys.stderr)

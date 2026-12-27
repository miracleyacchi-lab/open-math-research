from pathlib import Path as P
import sys,hashlib,json,subprocess as S,tarfile,io,shutil
n=P(__file__).resolve().parent;h=n.parent;r=h.parent;pin=lambda x:hashlib.sha256(x).hexdigest()
d=h/'fc16/official-only-FB-original-Short2-single-floor-on-the-actual-fourth-v46/official-on-actual-4ddee455/cold';ps=d/'source/ActualOriginalH3WithOnlyTheTrueFiniteBMiddleTwoParityFloorOnTheVerifiedCompleteFourthAndGuardedFiniteCDec27.lean';pp=d/'physical.path';g=n/'official-genuine-FA122-on-adopted-461942fa';gd=next(n.glob('guard-supplier-independent-from-*'));cold=n/'cold-from-fourteen-individually-remote-pinned-original-FA122-stage-returns';base=r/'restored-h3-1227';mode=sys.argv[1]
if mode=='pure-cold-pack':
 rec=json.loads((cold/'accepted.json').read_text());assert all(k['exit']==0 for k in rec['checks'].values())and len(rec['real_all_4500_path'])==14;arc=n/sys.argv[2];assert not arc.exists() and arc.name.startswith('H3-') and arc.name.endswith('.tar.xz');z={};xs=[(cold/'accepted.json','actual-4500-and-final-cold.json'),(n/'pinned-replay-plan.json','original-plan.json'),(n/'all-fourteen-real-returned-FA122-archive-and-fixed-object-locators.json','original-14-verified-retrievals.json'),(gd/'confirmed-real-12-guard-objects.json','input-true-guards-and-original-retrievals.json'),(n/'cold-only-the14-verified-remote-checkpoints-and-the-real-final-original-FA122-from-returned-source.py','restore-and-recheck.py'),(P(__file__),'custody-and-official-wrapper.py')]
 for p in sorted((cold/'source').iterdir()):xs.append((p,'source/'+p.name))
 for p in (cold/'logs').iterdir():xs.append((p,'independent-check/'+p.name))
 xs.append((cold/'objects/FASolved15.olean','objects/FASolved15.olean'))
 for p,k in xs:z[k]=p.read_bytes()
 assert pin(z['objects/FASolved15.olean'])==rec['raw'];z['RECHECK.txt']=b'Use pinned Lean 4.33.1, Mathlib and the original shared Fast267 parent. Fetch the 14 separate source and raw archives according to original-14-verified-retrievals.json; each includes SHA256SUMS. Reconstitute the exact overlays listed in restore-and-recheck.py, import FASolved15 using source-only clean terminal, audit and leanchecker -v FASolved15. This is not a full offline installation. No additional supply assumptions.'
 z['SHA256SUMS']=''.join(pin(v)+'  '+k+'\n'for k,v in sorted(z.items())).encode()
 with tarfile.open(arc,'x:xz')as ta:
  for k,v in sorted(z.items()):
   it=tarfile.TarInfo(k);it.size=len(v);ta.addfile(it,io.BytesIO(v))
 print(arc.name,arc.stat().st_size,pin(arc.read_bytes()),len(z));sys.exit()
assert mode in ['warm','cold']and len(sys.argv)==(2 if mode=='warm'else 4);p='461942fa70f5f153f40c412fbf9cd5a650268fa255ab96c0e71a34307cb73742';ss='9dfee0ea7b70b7b33243a4682f9e1a0225251c2086099e3b7bd2293650cf9770';t='official_h3_after_the_single_true_finite_b_short_two_floor_with_actual_fourth_finite_a_and_sharp_parity_c_unchanged_dec27'
v=json.loads((n/'logs/FASolved15.accepted').read_text());assert all(a['exit']==0 for a in v['checks'].values()) and v['raw']==pin((n/'objects/FASolved15.olean').read_bytes());defphys=(r/'h3-recovery-1227/recovered-root-physical.path').read_text().strip().split(':')
if mode=='warm':
 assert not g.exists();S.run([sys.executable,str(n/'graft-the-actual-historical-W193-and-original-G-current-port-necessity-and-unconditional-FA122-into-one-root-after-physical-K.py'),str(ps),str(pp),p,ss,t,str(g)],check=True)
 paths=[str(n/'objects'),str(h/'replay38/cold-all-8096-from-ten-actual-remote-deltas/objects'),str(h/'fa22-verified-raw/selected/finish'),str(h/'fa22-verified-raw/selected/handnew/burst'),str(h/'fa22-verified-raw/selected/research'),*defphys,str(base/'parent-193-extra'),str(base/'old199-original')]
else:
 co=json.loads((cold/'accepted.json').read_text());assert co['raw']==v['raw']and all(a['exit']==0 for a in co['checks'].values());paths=(cold/'physical.path').read_text().strip().split(':')
paths.extend((gd/'physical.path').read_text().strip().split(':'));sp=g/('authentic-physical-grid-and-independent-W193-guards-'+mode+'.path');sp.write_text(':'.join(dict.fromkeys(paths))+'\n');S.run([sys.executable,str(h/'verify-one-true-FA-grid-on-exactly-the-current-official-H3-root-warm-and-remote-cold-with-full-binder-guard.py'),'122',mode,str(g),str(pp),str(sp),*sys.argv[2:]],check=True);print((g/mode/'actual-receipt.json').read_text())

from pathlib import Path as P
import subprocess as S,sys,re,json,time
p=P(__file__).resolve().parent;r=p.parent;q=p/'actual-clipped-14319';s=p/'selected'
ordered=[('actual source interval, correct original conjunction','U2TheExactTriangularRoster*NativeIffGroupingR2.lean'),('actual whole count, termwise and interval associativity','U2EveryOriginalRawPeriodOnTheLowPositive*NativeIffGroupingR3.lean'),('literal 7 to 74 historical supported rank grid only from one 696 chart','U2TheTrueSingleFourteenByFiftyFiveMixedMarking*Dec27.lean')]
old=p/'actual-nodal-and-supported-old-gate-next-after-C7.log';start=time.monotonic()
while 'remaining unresolved or diagnosed' not in old.read_text():
 if time.monotonic()-start>16800:sys.exit('older ticket stream not marked done, no new tickets')
 time.sleep(4)
exec((p/'one-ordered-seven-revised-genuine-mixed-solutions-and-exact-raw-rosters-after-cold-old-tickets.py').read_text().split('last=p/')[0])
dirs.append(r/'u1-1227/cold44')
def byglob(pat):
 ff=[f for d0 in [q,s] for f in d0.glob(pat) if not f.name.endswith('.audit.lean')];assert len(ff)==1,(pat,ff);return ff[0]
roots=[byglob(pat)for _,pat in ordered]
exec('seen={};passes=0'+(p/'one-ordered-seven-revised-genuine-mixed-solutions-and-exact-raw-rosters-after-cold-old-tickets.py').read_text().split('seen={};passes=0')[1])

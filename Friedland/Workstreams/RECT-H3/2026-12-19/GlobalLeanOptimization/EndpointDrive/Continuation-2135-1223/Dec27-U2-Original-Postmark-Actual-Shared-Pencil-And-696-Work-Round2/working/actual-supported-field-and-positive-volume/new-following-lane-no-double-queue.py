from pathlib import Path as P
import subprocess as S,sys,re,json,time
p=P(__file__).resolve().parent;r=p.parent;q=p/'actual-clipped-14319';s=p/'selected'
ordered=[('Raw U2 critical rank bound','U2TheTrueUnrestrictedOriginalRawGale*OriginalComponentwiseSumsR2.lean'),('true small-gap and rank list','U2OriginalAlmostPerfectVolumeSlack*OriginalComponentwiseSumsR2.lean'),('true discrete polar count','U2EveryOriginalRawPeriodOnTheLowPositive*OriginalComponentwiseSumsR2.lean'),('original 696 common read','U2ACompleteGenuineRosterCanBeRead*Dec27.lean'),('unaugmented source iso','U2TheSinglePhysicalMixedSenderAndOneReceiver*Dec27.lean'),('universal actual relabelling','U2TheTrueZeroPrivateUnroundedMixedArrayAtAny*Dec27.lean'),('finite-field supported genuine old gate','U2TheActualOriginalEffectiveFloorRawPeriodHitAtAnyShapeFollows*Dec27.lean'),('structured sparse sender insertion','U2AnActualTriangularOriginalGaleSender*Dec27.lean')]
old=p/'physical-roster-and-actual-shared-marks-C7-after-cold.log';start=time.monotonic()
while 'remaining unresolved or diagnosed' not in old.read_text():
 if time.monotonic()-start>7200:sys.exit('older ticket stream not marked done, no new tickets')
 time.sleep(4)
exec((p/'one-ordered-seven-revised-genuine-mixed-solutions-and-exact-raw-rosters-after-cold-old-tickets.py').read_text().split('last=p/')[0])
dirs.append(r/'u1-1227/cold44')
def byglob(pat):
 ff=[f for d0 in [q,s] for f in d0.glob(pat) if not f.name.endswith('.audit.lean')];assert len(ff)==1,(pat,ff);return ff[0]
roots=[byglob(pat)for _,pat in ordered]
exec('seen={};passes=0'+(p/'one-ordered-seven-revised-genuine-mixed-solutions-and-exact-raw-rosters-after-cold-old-tickets.py').read_text().split('seen={};passes=0')[1])

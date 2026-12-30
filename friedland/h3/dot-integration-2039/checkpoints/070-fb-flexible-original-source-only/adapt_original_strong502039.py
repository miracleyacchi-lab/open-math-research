from pathlib import Path
import hashlib
R=Path('/workspace/scratch/2ad3bf610b58/h3-dot-base-recovery/base/prev/source')
S={'Sharp699.lean':'da77efeb37df857a0d526d70ad66d66b92976043ece0af9b0bcb01961340dfe8','Cycle703.lean':'2cec21eefc4a027562acf5bb0112cf492a1cecd271927272b976ffadb82c3551','Alias704.lean':'9a84ab5dd6efc8f822c338c452c74d881c8805100aa2dd0866289e51712ec1b6'}
for f,h in S.items():assert hashlib.sha256((R/f).read_bytes()).hexdigest()==h

def read(f,name):
 s=(R/f).read_text();s=s[s.index('theorem '+name):];return s[:s.index('\nend\n')]
def sub(s,x,y,n=1):assert s.count(x)==n,(x,s.count(x));return s.replace(x,y)
def offer(s,typ):
 start=s.index('    (offer:')
 if typ=='generic':end=s.index('    (m n qcount:',start);new='    (offer:QROriginalOrbitSeed2039 (a:=a) (b:=b) (c:=c) (R:=R) (B:=B) mark)\n'
 else:
  end=s.index('    let E:=',start);new='    (offer:QROriginalOrbitSeed2039 (a:=a) (b:=b) (c:=c)\n      (R:=Fin (a-(h+1))) (B:=Fin (b-(h+1))) mark):\n'
 return s[:start]+new+s[end:]

def common(s):
 s=offer(s,'generic')
 s=sub(s,'obtain ⟨dy,dx,v,N0,rad0,inj0,ran0,pass⟩:=offer q hq','obtain ⟨dl,yl,dr,yr,v,N0,rad0,inj0,ran0,pass⟩:=offer q hq')
 s=sub(s,'high_real_alias_poly2227 (O:=Fin (r-c)) mark dy dx','qrFullOwnedPoly2039 (O:=Fin (r-c)) mark dl yl dr yr')
 s=sub(s,'paper724_either_genuine_low_arm_gives_the_same_native_aliased_joint1721','fbFlexibleLowArmJoint2039')
 s=sub(s,'paper724_original_two_sided_pairs_really_give_same_physical_joint1617','fbFlexibleTwoSidedJoint2039')
 s=sub(s,'mark peer other idx hi hj hl ht dy dx u F N','mark peer other idx hi hj hl ht dl yl dr yr u F N',2)
 return s
strong=common(read('Sharp699.lean','paper724_same_native_expanded_profile_supplies_strong50_from_only_two_h_weight1722'))
strong=strong.replace('paper724_same_native_expanded_profile_supplies_strong50_from_only_two_h_weight1722','fbFlexibleSamePeakStrong502039')
rest=common(read('Cycle703.lean','restricted703'));rest=rest.replace('restricted703','fbFlexibleRestricted703_2039')
rest=sub(rest,'paper_literal_four_aliases_in_original_owner_images mark peall ne allRows yy xx ll tt dy dx u N','fbActualOwnedRows2039 mark peall ne allRows yy xx ll tt dl yl dr yr u N')
cycle=offer(read('Alias704.lean','cycle704'),'concrete');cycle=cycle.replace('cycle704','fbFlexibleCycle704_2039');cycle=sub(cycle,'have strong:=restricted703','have strong:=fbFlexibleRestricted703_2039')
head='''import FBFlexibleJointFromOriginal2039

/- Source-only mechanical transport of pinned original 1722/restricted703/
   cycle704. Exact original Alt, Good, common test and same profile remain
   verbatim, as do true-fibre count, graph extension and all arithmetic.
   Only the physical all-q row family and actual owner/joint consumers
   change; no original guard, h, m, p, w or graph direction is relaxed.
   SHA-checked generator records exact original source custody. -/
set_option Elab.async false
set_option maxHeartbeats 4000000
namespace RectangularH3.PaperPencil
open Matrix LinearMap Module MvPolynomial RectangularH3.SharedSpine
noncomputable section
local instance (a b r : ℕ) : Fintype (MarkPairArm a b r) := by unfold MarkPairArm; infer_instance
local instance (K : Type) [Fintype K] [DecidableEq K] : Fintype (HighOff2227 K) := by unfold HighOff2227; infer_instance
local instance (K R B : Type) [DecidableEq K] [DecidableEq R] [DecidableEq B] : DecidableEq (HighRealRows2227 K R B) := by unfold HighRealRows2227 HighOff2227; infer_instance
local instance (K R B : Type) [Fintype K] [Fintype R] [Fintype B] [DecidableEq K] : Fintype (HighRealRows2227 K R B) := by unfold HighRealRows2227; infer_instance
'''
out=head+'\n'+strong+'\n\n'+rest+'\n\n'+cycle+'\n#print axioms fbFlexibleSamePeakStrong502039\nend\nend RectangularH3.PaperPencil\n'
Path('FBFlexibleStrong50FromOriginal2039.lean').write_text(out)
print(len(out),hashlib.sha256(out.encode()).hexdigest())

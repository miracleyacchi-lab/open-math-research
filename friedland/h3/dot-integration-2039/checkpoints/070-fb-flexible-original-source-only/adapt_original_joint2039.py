from pathlib import Path
import hashlib
R=Path('/workspace/scratch/2ad3bf610b58/h3-dot-base-recovery/base/prev/source')
S={'Low690.lean':'905a8ae1e478f29fc84ad9afdf328e856d8f9ba406f7a37a72c76356cdb20d66','Image697.lean':'ef23259fea4346392cbe3e55f95c36621cf915a66b386abacd0363a5990460ae'}
for f,h in S.items():assert hashlib.sha256((R/f).read_bytes()).hexdigest()==h

def read(f,name):
 s=(R/f).read_text();s=s[s.index('theorem '+name):];return s[:s.index('\nend\n')]
def subst1(s,x,y):assert s.count(x)==1,(x,s.count(x));return s.replace(x,y)
old='(dy:K→B→Fin b→ℂ)(dx:R→Fin a→ℂ)';new='(dl:K→B→Fin a→ℂ)(yl:K→B→Fin b→ℂ)(dr:R→K→Fin a→ℂ)(yr:R→K→Fin b→ℂ)'
common=lambda s: subst1(subst1(subst1(s,old,new),'high_real_alias_poly2227 mark dy dx','qrFullOwnedPoly2039 mark dl yl dr yr'),'paper_literal_four_aliases_in_original_owner_images mark peer other idx hi hj hl hr dy dx u N','fbActualOwnedRows2039 mark peer other idx hi hj hl hr dl yl dr yr u N')
paired=read('Low690.lean','paper724_original_two_sided_pairs_really_give_same_physical_joint1617');paired=common(paired);paired=paired.replace('paper724_original_two_sided_pairs_really_give_same_physical_joint1617','fbFlexibleTwoSidedJoint2039')
back='  have back:(fun t:Fin r×(Fin a×Fin b)=>(N*ᵥ(M.col t.1)) t.2)=F:=by\n    funext t;exact congrFun (congrFun same t.2) t.1\n'
paired=subst1(paired,back,'')
paired=subst1(paired,'  have B0:=high_raw_shared_support_read2227 mark dy dx u N M off\n  erw [back,pp] at B0','  have B0:=fbSharedSupportMatrixRead2039 mark dl yl dr yr u F N M same off\n  rw [pp] at B0')
low=read('Image697.lean','paper724_either_genuine_low_arm_gives_the_same_native_aliased_joint1721');low=common(low);low=low.replace('paper724_either_genuine_low_arm_gives_the_same_native_aliased_joint1721','fbFlexibleLowArmJoint2039')
low=subst1(low,back,'')
low=subst1(low,'    have eq:=high_raw_shared_support_read2227 mark dy dx u N M off\n    erw [back,high_mixed_cell_read2227] at eq','    have eq:=fbSharedSupportMatrixRead2039 mark dl yl dr yr u F N M same off\n    rw [high_mixed_cell_read2227] at eq')
head='''import FBActualFlexibleRows2039V2
import Joined992

/- Source-only adaptation of the exact accepted original Lowest/Pair proofs.
   Pinned original Low690 and Image697 SHA checked by the generator.
   ONLY the private row family and its owner-image / raw shared-support
   readout are generalized; all actual gain, joint routing, and rank
   arguments are literal original proof code. No arbitrary raw bank. -/
set_option Elab.async false
set_option maxHeartbeats 4000000
namespace RectangularH3.PaperPencil
open LinearMap Module Submodule Matrix MvPolynomial
noncomputable section
local instance (K : Type) [Fintype K] [DecidableEq K] : Fintype (HighOff2227 K) := by unfold HighOff2227; infer_instance
local instance (K R B : Type) [DecidableEq K] [DecidableEq R] [DecidableEq B] : DecidableEq (HighRealRows2227 K R B) := by unfold HighRealRows2227 HighOff2227; infer_instance
local instance (K R B : Type) [Fintype K] [Fintype R] [Fintype B] [DecidableEq K] : Fintype (HighRealRows2227 K R B) := by unfold HighRealRows2227; infer_instance
'''
out=head+'\n'+paired+'\n\n'+low+'''\n#print axioms fbFlexibleTwoSidedJoint2039
#print axioms fbFlexibleLowArmJoint2039
end
end RectangularH3.PaperPencil
'''
Path('FBFlexibleJointFromOriginal2039.lean').write_text(out)
print(len(out),hashlib.sha256(out.encode()).hexdigest())

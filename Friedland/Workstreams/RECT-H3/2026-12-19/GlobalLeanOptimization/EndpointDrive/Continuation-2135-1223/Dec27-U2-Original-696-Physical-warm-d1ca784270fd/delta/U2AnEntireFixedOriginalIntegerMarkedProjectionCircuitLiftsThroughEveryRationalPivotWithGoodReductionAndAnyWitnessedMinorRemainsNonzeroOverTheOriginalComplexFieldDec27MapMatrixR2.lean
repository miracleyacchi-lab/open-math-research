import Mathlib.Algebra.Ring.Prod
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.Ring
namespace RectangularH3.Gale.GenuineMarkedGoodReductionDec27
noncomputable section
/-- Only the reduction of a *specified* characteristic-zero scalar, with
a denominator known not to vanish in the small field. No map from the
finite field to the complex numbers is asserted. -/
def TrueReduction {K k:Type}[Field K][Field k](a:K)(b:k):Prop:=
 ∃n d:ℤ,(d:k)≠0 ∧ (d:K)*a=(n:K) ∧ (d:k)*b=(n:k)
theorem integer_true_reduction (K k:Type)[Field K][Field k](n:ℤ):TrueReduction (n:K) (n:k):=by
 exact ⟨n,1,by simp,by simp,by simp⟩
theorem add_true_reduction {K k:Type}[Field K][Field k]{a c:K}{b d:k}
 (p:TrueReduction a b)(q:TrueReduction c d):TrueReduction (a+c) (b+d):=by
 obtain ⟨u,v,vn,ha,hb⟩:=p
 obtain ⟨w,z,zn,hc,hd⟩:=q
 refine ⟨u*z+w*v,v*z,by simpa using mul_ne_zero vn zn,?_,?_⟩
 · push_cast
   calc
    (v:K)*z*(a+c)=((v:K)*a)*z+((z:K)*c)*v:=by ring
    _=_:=by rw [ha,hc]
 · push_cast
   calc
    (v:k)*z*(b+d)=((v:k)*b)*z+((z:k)*d)*v:=by ring
    _=_:=by rw [hb,hd]
theorem mul_true_reduction {K k:Type}[Field K][Field k]{a c:K}{b d:k}
 (p:TrueReduction a b)(q:TrueReduction c d):TrueReduction (a*c) (b*d):=by
 obtain ⟨u,v,vn,ha,hb⟩:=p
 obtain ⟨w,z,zn,hc,hd⟩:=q
 refine ⟨u*w,v*z,by simpa using mul_ne_zero vn zn,?_,?_⟩
 · push_cast;calc
    (v:K)*z*(a*c)=((v:K)*a)*((z:K)*c):=by ring
    _=_:=by rw [ha,hc]
 · push_cast;calc
    (v:k)*z*(b*d)=((v:k)*b)*((z:k)*d):=by ring
    _=_:=by rw [hb,hd]
theorem neg_true_reduction {K k:Type}[Field K][Field k]{a:K}{b:k}(p:TrueReduction a b):
 TrueReduction (-a) (-b):=by
 obtain ⟨u,v,vn,ha,hb⟩:=p
 exact ⟨-u,v,vn,by simpa [mul_neg] using congrArg Neg.neg ha,by simpa [mul_neg] using congrArg Neg.neg hb⟩
theorem lift_nonzero_of_true_reduction {K k:Type}[Field K][CharZero K][Field k]{a:K}{b:k}
 (p:TrueReduction a b)(hn:b≠0):a≠0:=by
 rintro rfl
 obtain ⟨n,d,hd,hx,hy⟩:=p
 have hz:(n:K)=0:=by simpa using hx.symm
 have n0:n=0:=by exact_mod_cast hz
 rw [n0,Int.cast_zero] at hy
 exact mul_ne_zero hd hn hy
/-- Can invert the *actual* rational pivot as soon as its certified
finite scalar is nonzero. -/
theorem inv_true_reduction {K k:Type}[Field K][CharZero K][Field k]{a:K}{b:k}
 (p:TrueReduction a b)(hn:b≠0):TrueReduction a⁻¹ b⁻¹:=by
 have h:=lift_nonzero_of_true_reduction p hn
 obtain ⟨u,v,vn,ha,hb⟩:=p
 refine ⟨v,u,by rw [←hb];exact mul_ne_zero vn hn,?_,?_⟩
 · rw [←ha,mul_assoc,mul_inv_cancel₀ h,mul_one]
 · rw [←hb,mul_assoc,mul_inv_cancel₀ hn,mul_one]
def markedPivotRing (K k:Type)[Field K][Field k]:Subring (K×k) where
 carrier := {z | TrueReduction z.1 z.2}
 zero_mem' := by simpa using integer_true_reduction K k 0
 one_mem' := by simpa using integer_true_reduction K k 1
 add_mem' := by intro a b h g;exact add_true_reduction h g
 mul_mem' := by intro a b h g;exact mul_true_reduction h g
 neg_mem' := by intro a h;exact neg_true_reduction h
def firstMarked (K k:Type)[Field K][Field k]:(markedPivotRing K k)→+*K:=
 (RingHom.fst K k).comp (markedPivotRing K k).subtype
def secondMarked (K k:Type)[Field K][Field k]:(markedPivotRing K k)→+*k:=
 (RingHom.snd K k).comp (markedPivotRing K k).subtype
/-- Publish a real determinant, not a lift of finite-field matrix rank
chosen independently in a different set of marks. All entries use one
fixed arithmetic circuit, also when adjugate and division are nested. -/
theorem actual_same_mark_minor_nonzero_of_reduced_minor_nonzero {K k I:Type}
 [Field K][CharZero K][Field k][Fintype I][DecidableEq I]
 (A:Matrix I I (markedPivotRing K k))(h:(A.map (secondMarked K k)).det≠0):
 (A.map (firstMarked K k)).det≠0:=by
 have hsmall:(secondMarked K k) A.det≠0:=by simpa only [RingHom.map_det,RingHom.mapMatrix_apply] using h
 have big:(firstMarked K k) A.det≠0:=lift_nonzero_of_true_reduction A.det.property hsmall
 simpa only [RingHom.map_det,RingHom.mapMatrix_apply] using big
end
end RectangularH3.Gale.GenuineMarkedGoodReductionDec27

import U2RawFrame78
import U2MovingCover78
namespace RectangularH3.U2Jan.High77
open Module Submodule Triangle
open CentralRounding CentralCycle CentralPlan CentralColumns Boundary
open Repeat Repeat.Fill Repeat.Fill.Shared Repeat.Physical
noncomputable section
set_option Elab.async false
set_option maxRecDepth 62000
set_option maxHeartbeats 3600000
variable {a b c t n z : ℕ} {T:Table} {i:Fin a}

open RectangularH3.DuetU2
namespace Glue78
open Global78 Open78
variable {m k l:ℕ} {I:Type} 

open Assembly
variable {σ:Type} {U:Fin a → Submodule ℂ (C b)}
    (D:Assembly (instanceTable a b t) a b z U) (u:Idx (instanceTable a b t) a ↪ Fin n) (Y:Matrix (Fin n) (Fin b) ℂ)
    (Z:Matrix (Fin n) (Fin c) ℂ) (E:Nets (instanceTable a b t) a b c n z) (W:D.Bases) (v:Fin n → ℂ)
    (i:Fin a) (h:(site (instanceTable a b t) z i.val).Ok) (hp:(site (instanceTable a b t) z i.val).P≤((instanceTable a b t)).M i.val)

variable (F:Family78 (instanceTable a b t) a b)

variable [Fintype σ] (L:σ → Family78 (instanceTable a b t) a b)
def asRay (w:C (((instanceTable a b t)).M (prev59 i).val)) :=
  ray (E i).pair.left (chartPoly u Y L) (imagePoly L (prev59 i) w)

theorem rays (x:σ → ℂ) (w:C (((instanceTable a b t)).M (prev59 i).val)) (j:Fin (site (instanceTable a b t) z i.val).K) :
    MvPolynomial.eval x (asRay u Y E i L w j)=
      Pic E (place u Y (blend L x)) i (blend L x (prev59 i) w) j := by
  rw [asRay,eval_ray,chart_eval]
  simp only [eval_poly]

def familyPoly (s:C (site (instanceTable a b t) z i.val).P) : Local (Poly σ) (site (instanceTable a b t) z i.val) :=
  let A:=fixed (σ:=σ) (setSpeed (D.localData u Y E W 0 i h hp) s)
  { A with M:={A.M with f:=fun l=>asRay u Y E i L (preR D W i l)}
           Y:=fun l=>asRay u Y E i L (preM D W i h l) }

theorem family_eval (s:C (site (instanceTable a b t) z i.val).P) (x:σ → ℂ) :
    (familyPoly D u Y E W i h hp L s).ev x=raw D u Y E W i h hp (blend L x) s := by
  unfold familyPoly Local.ev atX atU evD
  simp only [fixed,MvPolynomial.eval_C,rays]
  rfl

def keepPoly (j:AtPoint (instanceTable a b t) a z i.val) :=
  ray (E i).pair.left (chartPoly u Y L) (chartPoly u Y L ((E i).pair.right.keep j))

theorem y_eval (x:σ → ℂ) :
    atU (keepPoly u Y E i L) x=py (place u Y (blend L x)) E i := by
  funext j k
  change MvPolynomial.eval x (keepPoly u Y E i L j k)=_
  rw [keepPoly,eval_ray]
  change (E i).pair.left.projection (Interpolate.val x (chartPoly u Y L))
      (Interpolate.val x (chartPoly u Y L) ((E i).pair.right.keep j)) k=_
  rw [chart_eval]

theorem win_open [DecidableEq σ] (r:σ) (one:Wins D u Y E W i h hp (L r)) :
    Often fun x=>Wins D u Y E W i h hp (blend L x) := by
  obtain ⟨s,Z,good⟩:=one
  let A:=familyPoly D u Y E W i h hp L s
  let P:=keepPoly u Y E i L
  have inj (x:σ → ℂ) : Function.Injective (A.ev x).M.s:=by
    unfold A
    rw [family_eval]
    apply slope_subset
    have e:(D.S i).p=(site (instanceTable a b t) z i.val).p:=(D.sites i).1
    have flag:=h.flag
    unfold Site.P
    omega
  have pt:∃x,Covers h (A.ev x) (atU P x) Z := by
    refine ⟨Pi.single r 1,?_⟩
    unfold A P
    rw [family_eval,y_eval,peak]
    exact good
  refine (varying h A P Z inj pt).mono ?_
  intro x hx
  unfold A P at hx
  rw [family_eval,y_eval] at hx
  exact ⟨s,Z,hx⟩

#print axioms family_eval
#print axioms win_open
end Glue78
end
end RectangularH3.U2Jan.High77

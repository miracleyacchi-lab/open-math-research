import EasyG59
import LabelsG59
import EdgeArmG59
import ContactOpen
namespace RectangularH3.G59
noncomputable section
open MvPolynomial
open scoped BigOperators
variable {a b c r : ℕ}
abbrev Par (a b c r : ℕ) := (Fin r ⊕ Fin a) × (Fin b ⊕ Fin c)
abbrev Inc (r : ℕ) (e : Fin r → Bool → Fin a) (i : Fin a) := {t : Fin r × Bool // e t.1 t.2 = i}
abbrev Gen (e : Fin r → Bool → Fin a) (i : Fin a) (b c : ℕ) :=
  (Inc r e i × Bool) ⊕ ((Fin b ⊕ Fin c) ⊕ (Fin a ⊕ Bool))
def coord (p : Par a b c r → ℂ) (s : Fin r ⊕ Fin a) := fun l => p (s,l)
def gap (i j : Fin a) (e : Bool) := addVec (slope j-slope i) e
def rowM (e : Fin r → Bool → Fin a) (i : Fin a) :
    Matrix (CornerRow b c) (Gen e i b c) (MvPolynomial (Par a b c r) ℂ) :=
  fun q t =>
    match t,q with
    | .inl (s,false), .inr (.inl (j,true)) => X (.inl s.val.1,.inl j)
    | .inl (s,true), .inr (.inr (true,l)) => X (.inl s.val.1,.inr l)
    | .inr (.inl (.inl j')), .inr (.inl (j,false)) => if j'=j then 1 else 0
    | .inr (.inl (.inr l')), .inr (.inr (false,l)) => if l'=l then 1 else 0
    | .inr (.inr (.inl j)), .inl (f,g) => C (gap i j f * gap i j g)
    | .inr (.inr (.inl j)), .inr (.inl (l,g)) => X (.inr j,.inl l) * C (gap i j g)
    | .inr (.inr (.inl j)), .inr (.inr (f,l)) => X (.inr j,.inr l) * C (gap i j f)
    | .inr (.inr (.inr false)), .inl (f,g) => if f && !g then 1 else 0
    | .inr (.inr (.inr false)), .inr (.inr (true,l)) => X (.inr i,.inr l)
    | .inr (.inr (.inr true)), .inl (f,g) => if !f && g then 1 else 0
    | .inr (.inr (.inr true)), .inr (.inl (j,true)) => X (.inr i,.inl j)
    | _,_ => 0
def rowCol (e : Fin r → Bool → Fin a) (i : Fin a) (p : Par a b c r → ℂ)
    (t : Gen e i b c) : CornerRow b c → ℂ :=
  fun q => eval p (rowM e i q t)
def rowSpace (e : Fin r → Bool → Fin a) (i : Fin a) (p : Par a b c r → ℂ) :=
  Submodule.span ℂ (Set.range (rowCol e i p))

theorem anyCol (e : Fin r → Bool → Fin a) (i : Fin a) (p : Par a b c r → ℂ)
    (t : Gen e i b c) : rowCol e i p t ∈ rowSpace e i p :=
  Submodule.subset_span ⟨t,rfl⟩

theorem row_rank (e : Fin r → Bool → Fin a) (i : Fin a) (p : Par a b c r → ℂ) :
    rowSpace e i p = ⊤ ↔ Function.Surjective ((rowM e i).map (eval p)).mulVec := by
  classical
  constructor
  · intro h w
    have hw : w ∈ rowSpace e i p := by rw [h]; exact Submodule.mem_top
    rw [rowSpace,Submodule.mem_span_range_iff_exists_fun] at hw
    obtain ⟨q,hq⟩ := hw
    refine ⟨q,?_⟩
    funext j
    have h := congrFun hq j
    simpa [Matrix.mulVec,dotProduct,rowCol,mul_comm] using h
  · intro h
    apply top_unique
    intro w _
    obtain ⟨q,hq⟩ := h w
    rw [rowSpace,Submodule.mem_span_range_iff_exists_fun]
    refine ⟨q,?_⟩
    funext j
    have h := congrFun hq j
    simpa [Matrix.mulVec,dotProduct,rowCol,mul_comm] using h
#print axioms row_rank
end
end RectangularH3.G59

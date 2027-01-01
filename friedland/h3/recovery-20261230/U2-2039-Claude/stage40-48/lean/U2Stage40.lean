import U2Stage39
open RectangularH3 RectangularH3.PaperPencil RectangularH3.Reduction980 RectangularH3.SharedSpine
open Matrix MvPolynomial
namespace RectangularH3.U2Jan
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 60000
variable {I 𝕜 : Type} {t e n:ℕ}
abbrev Labels40 (t e n:ℕ):= (Fin t ⊕ Fin e) ≃ Fin n

def frame40 [CommRing 𝕜] (F G:Fin t→I) (l:Labels40 t e n)
    (A:Matrix I (Fin n) 𝕜) : Matrix (Fin n) (Fin n) 𝕜:=
  Matrix.of fun u=>Sum.elim (fun s=>A (F s)-A (G s))
    (fun j=>(1:Matrix (Fin n) (Fin n) 𝕜) (l (.inr j))) (l.symm u)

def proj40 [CommRing 𝕜] (l:Labels40 t e n) (M:Matrix (Fin n) (Fin n) 𝕜) :
    Matrix (Fin n) (Fin e) 𝕜 :=
  M.adjugate.submatrix id fun j=>l (.inr j)

theorem entries40 (l:Labels40 t e n) (M:Matrix (Fin n) (Fin n) ℂ) (v:Fin e→ℂ) :
    (∀s, (M *ᵥ (proj40 l M *ᵥ v)) (l (.inl s)) = 0) ∧
    (∀j, (M *ᵥ (proj40 l M *ᵥ v)) (l (.inr j)) = M.det * v j) := by
  have entry (i:Fin n) (j:Fin e) :
      (M * proj40 l M) i j = M.det * (1:Matrix (Fin n) (Fin n) ℂ) i (l (.inr j)) := by
    exact congrArg (fun T:Matrix (Fin n) (Fin n) ℂ=>T i (l (.inr j))) (Matrix.mul_adjugate M)
  rw [Matrix.mulVec_mulVec]
  constructor <;> intro s <;> simp [Matrix.mulVec,dotProduct,entry,Matrix.one_apply]

theorem chart40 (l:Labels40 t e n) (M:Matrix (Fin n) (Fin n) ℂ) (nz:M.det≠0) :
    Function.Injective (proj40 l M).mulVec ∧
    ∀x:Fin n→ℂ, (∃v,proj40 l M *ᵥ v=x) ↔ (∀s,(M *ᵥ x) (l (.inl s))=0) := by
  constructor
  · intro v w eq
    funext j
    apply mul_left_cancel₀ nz
    rw [←(entries40 l M v).2 j,←(entries40 l M w).2 j,eq]
  intro x
  constructor
  · rintro ⟨v,rfl⟩
    exact (entries40 l M v).1
  intro hx
  let v:=fun j=>M.det⁻¹ * (M *ᵥ x) (l (.inr j))
  refine ⟨v,?_⟩
  apply Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det M).mpr
    (isUnit_iff_ne_zero.mpr nz))
  funext i
  obtain ⟨s,rfl⟩:=l.surjective i
  cases s with
  | inl s=>rw [(entries40 l M v).1,hx]
  | inr j=>rw [(entries40 l M v).2];exact mul_inv_cancel_left₀ nz _

theorem vanish40 (F G:Fin t→I) (l:Labels40 t e n)
    (A:Matrix I (Fin n) ℂ) (x:Fin n→ℂ) (s:Fin t) :
    (frame40 F G l A *ᵥ x) (l (.inl s)) = 0 ↔
    (A *ᵥ x) (F s)=(A *ᵥ x) (G s):=by
  simp only [Matrix.mulVec,frame40,Matrix.of_apply,Equiv.symm_apply_apply,Sum.elim_inl]
  change (A (F s)-A (G s)) ⬝ᵥ x=0 ↔ _
  rw [sub_dotProduct,sub_eq_zero]
#print axioms chart40
#print axioms vanish40
end
end RectangularH3.U2Jan

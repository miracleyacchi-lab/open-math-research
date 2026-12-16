import PacketStarStack

/-!
# A single constant column suffices for any number of full destinations

At evaluation i each destination has its own ordinary copy of label i.
These extra channels separate the common constant row, so the joint
quotient system is onto even though the naive stack of d full blocks
has d−1 redundant columns.
-/
namespace RectangularH3.Packet.Multi
open Matrix Bin RectangularH3.Packet.Star

noncomputable section
variable {m n k d : ℕ} {t : Fin m → ℂ}

abbrev Shared (d k : ℕ) := Option (Fin d × Fin (k-1))
abbrev Stack (m d k : ℕ) := Matrix (Fin m) (Shared d k) ℂ

def leg (j : Fin d) (u : Option (Fin (k-1))) : Shared d k :=
  u.map (fun p => (j,p))

def image (e : Option (Fin (k-1)) ≃ Fin k) (U : Stack m d k)
    (j : Fin d) (i : Fin m) (p : Fin k) : ℂ :=
  U i (leg j (e.symm p))

theorem common_stack (L : Bin.Layout m n) (M : Markers t)
    (hc : d*(k-1)+n≤m) :
    ∃ U : Stack m d k, (∀ i, U i none = 1) ∧ Function.Surjective U.vecMul ∧
      ∀ j, vecMul (mark L M j) U = 0 := by
  obtain ⟨V,hv,hi,hw⟩ := full_stack L M hc
  let ρ : Shared d k ≃ Option (Fin (d*(k-1))) := Equiv.optionCongr finProdFinEquiv
  let U := V.submatrix id ρ
  have hy (w : Fin m → ℂ) (j : Shared d k) : vecMul w U j = vecMul w V (ρ j) := rfl
  refine ⟨U,fun i => hv i,?_,?_⟩
  · intro v
    obtain ⟨w,hh⟩ := onto_dual V hi (v ∘ ρ.symm)
    refine ⟨w,?_⟩
    funext j
    change vecMul w U j = _
    change vecMul w V = _ at hh
    rw [hy,hh,Function.comp_apply,ρ.symm_apply_apply]
  intro j
  by_cases hj : j=L.ord
  · simp [mark,hj]
  funext p
  rw [hy,mark,if_neg hj,hw _ hj]
  rfl

variable (e : Option (Fin (k-1)) ≃ Fin k) (U : Stack m d k)

theorem image_sum (j : Fin d) (w : Fin m → ℂ) (p : Fin k) :
    (∑ l, w l • image e U j l) p = vecMul w U (leg j (e.symm p)) := by
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,image]
  rfl

theorem image_kernel (w : Fin m → ℂ) (hw : vecMul w U = 0) (j : Fin d) :
    ∑ l, w l • image e U j l = 0 := by
  funext p
  rw [image_sum,hw]
  rfl

theorem channel_onto (ho : ∀ i, U i none = 1) (hu : Function.Surjective U.vecMul)
    (i : Fin m) (v : Fin d → Coords k) :
    ∃ w : Fin m → ℂ, ∃ c : Fin d → ℂ, ∀ j,
      ∑ l, w l • image e U j l + c j • image e U j i = v j := by
  let c (j : Fin d) := v j (e none)
  let Q : Shared d k → ℂ := fun u => Option.elim u 0 (fun jp =>
    v jp.1 (e (some jp.2)) - c jp.1 * U i (some jp))
  obtain ⟨w,hw⟩ := hu Q
  change vecMul w U = Q at hw
  refine ⟨w,c,?_⟩
  intro j
  funext p
  rw [Pi.add_apply,image_sum,hw,Pi.smul_apply,smul_eq_mul]
  obtain ⟨p,rfl⟩ := e.surjective p
  cases p <;> simp [image,leg,Q,ho,c]

end
#print axioms common_stack
#print axioms channel_onto
end RectangularH3.Packet.Multi

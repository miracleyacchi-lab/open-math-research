import U2TwoStage

/- Local elimination for the moving window in the finite certificates.
   β labels generators. The window e contains the current and next block.
   The new generators can be built from the incoming tail and new columns.
   The pivot trace reads only coordinates of the window. -/
namespace RectangularH3.U2Jan.Window
open Submodule Matrix Module Cert Pivot
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
variable {α β γ : Type} {F : Type} [Field F]

def Filled (V : Submodule F (α → F)) (S : Set α) : Prop :=
  ∀ u : α → F, (∀ i, i ∉ S → u i = 0) → u ∈ V

theorem finish (V : Submodule F (α → F)) : Filled V ∅ := by
  intro u z
  rw [show u=0 by exact funext fun i => z i (by simp)]
  exact V.zero_mem

theorem whole {V : Submodule F (α → F)} (h : Filled V Set.univ) : V=⊤ :=
  top_unique (fun u _ => h u (by simp))

open scoped Classical
def put (e : γ ↪ α) : (γ → F) →ₗ[F] (α → F) where
  toFun x := fun i => if h : i ∈ Set.range e then x (Classical.choose h) else 0
  map_add' := by intros; ext i; simp only [Pi.add_apply]; split <;> simp
  map_smul' := by intros; ext i; simp only [Pi.smul_apply]; split <;> simp

theorem inside (e : γ ↪ α) (x : γ → F) (i : γ) : put e x (e i) = x i := by
  have h : e i ∈ Set.range e := Set.mem_range_self i
  simp only [put,LinearMap.coe_mk,AddHom.coe_mk,dif_pos h,e.injective (Classical.choose_spec h)]

theorem outside (e : γ ↪ α) (x : γ → F) (i : α) (h : i ∉ Set.range e) : put e x i = 0 := by
  simp only [put,LinearMap.coe_mk,AddHom.coe_mk,dif_neg h]

variable {V : Submodule F (α → F)} {e : γ ↪ α} {C : β → γ → F} {s : List (γ × β)}

theorem carry (hc : ∀ j, put e (C j) ∈ V) (t : List (γ × β)) :
    ∀ j, put e (Pivot.project C t (C j)) ∈ V := by
  induction t generalizing C with
  | nil => exact hc
  | cons p t ih =>
    obtain ⟨i,j⟩ := p
    have next (k : β) : put e ((Pivot.clear (C j) i ∘ C) k) ∈ V := by
      change put e (C j i • C k - C k i • C j) ∈ V
      rw [map_sub,map_smul,map_smul]
      exact V.sub_mem (V.smul_mem _ (hc k)) (V.smul_mem _ (hc j))
    exact ih next

variable [DecidableEq F]
theorem restore (hc : ∀ j, put e (C j) ∈ V) (ok : Pivot.valid C s=true) (x : γ → F)
    (hx : put e (Pivot.project C s x) ∈ V) : put e x ∈ V := by
  induction s generalizing C x with
  | nil => exact hx
  | cons p t ih =>
    obtain ⟨i,j⟩ := p
    rw [Pivot.valid,Bool.and_eq_true,decide_eq_true_eq] at ok
    have next (k : β) : put e ((Pivot.clear (C j) i ∘ C) k) ∈ V := by
      change put e (C j i • C k - C k i • C j) ∈ V
      rw [map_sub,map_smul,map_smul]
      exact V.sub_mem (V.smul_mem _ (hc k)) (V.smul_mem _ (hc j))
    have sub : put e (C j i • x - x i • C j) ∈ V :=
      ih next ok.2 (Pivot.clear (C j) i x) hx
    rw [map_sub,map_smul,map_smul] at sub
    have m := V.add_mem sub (V.smul_mem (x i) (hc j))
    rw [sub_add_cancel] at m
    simpa only [inv_smul_smul₀ ok.1] using V.smul_mem (C j i)⁻¹ m

/-- Consume one block. Coordinates outside the window stay unchanged.
    All current coordinates must be pivoted, only the tail goes forward. -/
theorem step {S T : Set α}
    (hc : ∀ j, put e (C j) ∈ V) (ok : Pivot.valid C s=true)
    (covers : ∀ i, i ∈ S → i ∉ T → i ∈ Set.range e)
    (pivs : ∀ j, e j ∉ T → j ∈ s.map Prod.fst)
    (later : (∀ j, put e (Pivot.project C s (C j)) ∈ V) → Filled V T) :
    Filled V S := by
  have known := later (carry hc s)
  intro u hu
  let x := u ∘ e
  have rem : u - put e x ∈ V := by
    apply known
    intro i hi
    by_cases h : i ∈ Set.range e
    · obtain ⟨k,rfl⟩ := h
      rw [Pi.sub_apply,inside]
      exact sub_self _
    have z := hu i (fun hin => h (covers i hin hi))
    rw [Pi.sub_apply,outside _ _ _ h,z,sub_zero]
  have tail : put e (Pivot.project C s x) ∈ V := by
    apply known
    intro i hi
    by_cases h : i ∈ Set.range e
    · obtain ⟨k,rfl⟩ := h
      rw [inside]
      exact Pivot.kills _ _ _ (pivs k hi)
    exact outside _ _ _ h
  simpa only [sub_add_cancel] using V.add_mem rem (restore hc ok x tail)

variable {a b c r d : ℕ}
omit [DecidableEq F] in
theorem by_windows (X : Fin r → Fin a → F) (Y : Fin r → Fin b → F)
    (Z : Fin r → Fin c → F) (Q : Slice a b F →ₗ[F] (Fin d → F))
    (ker : LinearMap.ker Q ≤ span F (Set.range (radial X Y)))
    (windows : Filled (span F (Set.range (bandMatrix X Y Z Q).col)) Set.univ) :
    GridSpan a b c r := by
  apply band_grid X Y Z Q ker
  rw [Matrix.rank_eq_finrank_span_cols,whole windows,finrank_top,finrank_pi]
  simp

#print axioms step
#print axioms by_windows
end
end RectangularH3.U2Jan.Window

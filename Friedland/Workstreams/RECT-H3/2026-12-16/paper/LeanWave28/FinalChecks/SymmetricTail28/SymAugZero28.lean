import SymAug28
import SymTrans28

namespace RectangularH3.OneSided.Many.Symmetric
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {m : ℕ} {P R D A C : Type*} [Fintype P] [DecidableEq P]
    [AddCommGroup A] [Module ℂ A] [AddCommGroup C] [Module ℂ C]

/-- A zero-parameter kernel annihilates one whole target plane, using
the target planar pivot, radial equations, and source transverse tests. -/
theorem gone_aug (hm : 0<m) (F : Probes ℂ A (P → ℂ) C)
    {a b c d : A} (g : P → Fin m) (s : Option P → ℂ) (hs : Function.Injective s)
    (v w : SharedVar P → ℂ) (hw : Submodule.span ℂ (Set.range (sharedRel w))=⊤)
    (Z W : Labels P m → C) (X : D → C) (rec : D → R → P)
    (hrec : ∀ k i, Z (.inl (rec k i))-X k ∈ Submodule.span ℂ (Set.range W))
    (aM : D → Mark m P)
    (hM : ∀ k, Z (pick (aM k).1 (aM k).2)-X k ∈ Submodule.span ℂ (Set.range W))
    (hTop : Submodule.span ℂ (Set.range W ∪ Set.range X)=⊤)
    (hSlice : ∀ k, Aug g (rec k) (aM k) s s v w)
    (hZ : Annihilates F (tilted a b d s v 0) (middle g v) Z)
    (hW : Annihilates F (tilted c d b s w 0) (middle g w) W)
    (hE : Extra F d g s v Z) : ∀ y z, F c y z=0 ∧ F d y z=0 := by
  have hPivot := pivot hm F hs hw (untilted F hW)
  have xc (k : D) (i : R) (y : P → ℂ) : F c y (Z (.inl (rec k i)))=F c y (X k) :=
    sub_eq_zero.mp (by simpa using (hPivot y _ (hrec k i)).2)
  have xd (k : D) (i : R) (y : P → ℂ) : F d y (Z (.inl (rec k i)))=F d y (X k) :=
    sub_eq_zero.mp (by simpa using (hPivot y _ (hrec k i)).1)
  have hv (k : D) : (fun p => F c (pAxis p) (X k))=0 ∧ (fun p => F d (pAxis p) (X k))=0 := by
    apply hSlice k
    · intro j
      have h := (untilted F hW).armC j (X k)
      simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul] at h
      rw [swap_apply F c,swap_apply F d] at h
      exact h
    · intro j i
      have h := (restrict_mask F (g0:=(0:ℂ) • d) (h0:=a) (h1:=b) (s:=s) (v:=v) hZ j).armA (some (rec k i)) d
      change F d _ (Z (.inl (rec k i)))=0 at h
      rw [xd,swap_apply] at h
      exact h
    · intro j i
      have h := (restrict_mask F (g0:=(0:ℂ) • d) (h0:=a) (h1:=b) (s:=s) (v:=v) hZ j).armA (some (rec k i)) c
      change F c _ (Z (.inl (rec k i)))=0 at h
      rw [xc,swap_apply] at h
      exact h
    · intro j i
      have h := hE j (some (rec k i))
      change markThird _ _ _ (fun p => F d (pAxis p) (Z (.inl (rec k i))))=0 at h
      simp only [xd] at h
      exact h
    · have ha := (restrict_mask F (g0:=(0:ℂ) • d) (h0:=a) (h1:=b)
        (s:=s) (v:=v) hZ (aM k).1).armA (aM k).2 d
      have hd (y : P → ℂ) : F d y (Z (pick (aM k).1 (aM k).2))=F d y (X k) :=
        sub_eq_zero.mp (by simpa using (hPivot y _ (hM k)).1)
      change F d _ (Z (pick (aM k).1 (aM k).2))=0 at ha
      rw [hd,swap_apply] at ha
      exact ha
  intro y z
  have hz : z∈Submodule.span ℂ (Set.range W ∪ Set.range X) := by rw [hTop];exact Submodule.mem_top
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
  · rintro z (⟨j,rfl⟩|⟨k,rfl⟩)
    · exact (hPivot y _ (Submodule.subset_span ⟨j,rfl⟩)).symm
    · rw [swap_apply F c,swap_apply F d,(hv k).1,(hv k).2]
      simp [sharedDot]
  · simp
  · intro x y _ _ hx hy
    simp [hx.1,hx.2,hy.1,hy.2]
  · intro r x _ hx
    simp [hx.1,hx.2]

#print axioms gone_aug
end
end RectangularH3.OneSided.Many.Symmetric

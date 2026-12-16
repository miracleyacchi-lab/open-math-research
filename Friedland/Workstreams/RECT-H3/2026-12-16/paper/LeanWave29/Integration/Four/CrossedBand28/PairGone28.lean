import PairTests28
import SymTrans28

namespace RectangularH3.OneSided.Many.Pair
open _root_.RectangularH3.OneSided.Many.Symmetric
noncomputable section
set_option linter.unusedSectionVars false
variable {m n : ℕ} {P A C : Type*} [Fintype P] [DecidableEq P]
    [AddCommGroup A] [Module ℂ A] [AddCommGroup C] [Module ℂ C]

theorem clear_plane (hn : 0<n) (F : Probes ℂ A (P → ℂ) C)
    {a b c d : A} (g : P → Fin m) (G : P → Fin n)
    (s : Option P → ℂ) (hs : Function.Injective s)
    (v w : SharedVar P → ℂ) (hw : Submodule.span ℂ (Set.range (sharedRel w))=⊤)
    (Z : Labels P m → C) (W : Labels P n → C) (X : Bucket m → C) (tag : Tags m P)
    (hrec : ∀ i, Z i-X (tag i) ∈ Submodule.span ℂ (Set.range W))
    (hTop : Submodule.span ℂ (Set.range W ∪ Set.range X)=⊤)
    (hLock : ∀ k, Lock g G tag k s s v w)
    (hZ : Annihilates F (tilted a b d s v 0) (middle g v) Z)
    (hW : Annihilates F (tilted c d b s w 0) (middle G w) W)
    (hE : Extra F d g s v Z) : ∀ y z, F c y z=0 ∧ F d y z=0 := by
  have hPivot := pivot hn F hs hw (untilted F hW)
  have xc (i) (y : P → ℂ) : F c y (Z i)=F c y (X (tag i)) :=
    sub_eq_zero.mp (by simpa using (hPivot y _ (hrec i)).2)
  have xd (i) (y : P → ℂ) : F d y (Z i)=F d y (X (tag i)) :=
    sub_eq_zero.mp (by simpa using (hPivot y _ (hrec i)).1)
  have hv (k : Bucket m) : (fun p => F c (pAxis p) (X k))=0 ∧ (fun p => F d (pAxis p) (X k))=0 := by
    apply hLock k
    · intro j
      have h := (untilted F hW).armC j (X k)
      simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul] at h
      rw [swap_apply F c,swap_apply F d] at h
      exact h
    · intro j i hi
      have h := restrict_mask F (g0:=(0:ℂ) • d) (h0:=a) (h1:=b) (s:=s) (v:=v) hZ j
      have hd := h.armA i d
      have hc := h.armA i c
      have he := hE j i
      change F d _ (Z (pick j i))=0 at hd
      change F c _ (Z (pick j i))=0 at hc
      rw [xd,hi,swap_apply] at hd
      rw [xc,hi,swap_apply] at hc
      simp only [xd,hi] at he
      exact ⟨hd,hc,he⟩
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

#print axioms clear_plane
end
end RectangularH3.OneSided.Many.Pair

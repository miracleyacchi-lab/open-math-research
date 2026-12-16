import HardGraphG59
import JointHardMarksG59
import HardCountG59
namespace RectangularH3.G59
noncomputable section
open scoped BigOperators
variable {a b c r : ℕ}
def labels (e : Fin r → Bool → Fin a) (i : Fin a) : Finset (Fin r) :=
  Finset.univ.image (fun s : Inc r e i => s.val.1)

def labelEquiv (e : Fin r → Bool → Fin a) (h : ∀ t, e t false ≠ e t true) (i : Fin a) :
    Inc r e i ≃ labels e i := by
  classical
  let f (s : Inc r e i) : labels e i := ⟨s.val.1,Finset.mem_image.mpr ⟨s,Finset.mem_univ _,rfl⟩⟩
  apply Equiv.ofBijective f
  refine ⟨fun s t hh => incident_injective e i h (congrArg Subtype.val hh),?_⟩
  rintro ⟨t,ht⟩
  obtain ⟨s,_,hs⟩ := Finset.mem_image.mp ht
  exact ⟨s,Subtype.ext hs⟩

theorem labels_card (e : Fin r → Bool → Fin a) (h : ∀ t, e t false ≠ e t true) (i : Fin a) :
    (labels e i).card = Fintype.card (Inc r e i) := by
  simpa using (Fintype.card_congr (labelEquiv e h i)).symm

theorem oldSpace_labels {n : ℕ} (e : Fin r → Bool → Fin a) (i : Fin a) (y : Fin r → Vec n) :
    oldSpace (fun s : Inc r e i => y s.val.1) = Submodule.span ℂ (y '' (labels e i : Set (Fin r))) := by
  apply congrArg (Submodule.span ℂ)
  ext x
  constructor
  · rintro ⟨s,rfl⟩
    exact ⟨s.val.1,Finset.mem_image.mpr ⟨s,Finset.mem_univ _,rfl⟩,rfl⟩
  · rintro ⟨s,hs,rfl⟩
    obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hs
    exact ⟨t,rfl⟩

structure GraphPair (e : Fin r → Bool → Fin a) (R : Fin r → Option (Fin a))
    (high : Fin a → Bool) (l : Fin a) where
  i : Fin a
  j : Fin a
  s : Inc r e i
  highDonor : high i = true
  hj : e s.val.1 (!s.val.2)=j
  hjl : j ≠ l
  moved : R s.val.1=some l
  alone : ∀ t : Inc r e i, t ≠ s → R t.val.1=none
  notRecipient : s.val.1 ∉ labels e l
  disjoint : Disjoint ((labels e i).erase s.val.1) (labels e l)

theorem normalized_coord {I W : Type*} [DecidableEq I] [AddCommGroup W] [Module ℂ W]
    (y : I → W) (s : Finset I) (i : I)
    (hn : y i ∉ Submodule.span ℂ (y '' ((s.erase i : Finset I) : Set I))) :
    ∃ H : W →ₗ[ℂ] ℂ, H (y i)=1 ∧ ∀ j ∈ s, H (y j) = if j=i then 1 else 0 := by
  classical
  obtain ⟨f,hf,hbot⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance
  let H := (f (y i))⁻¹ • f
  have hi : H (y i) = 1 := inv_mul_cancel₀ hf
  refine ⟨H,hi,?_⟩
  intro j hj
  by_cases he : j=i
  · simpa [he] using hi
  · have hz : f (y j) = 0 := by
      have hm := Submodule.mem_map_of_mem
        (show y j ∈ Submodule.span ℂ (y '' ((s.erase i : Finset I) : Set I)) from
          Submodule.subset_span ⟨j,Finset.mem_erase.mpr ⟨he,hj⟩,rfl⟩) (f:=f)
      rwa [hbot,Submodule.mem_bot] at hm
    simp [he,H,hz]

theorem old_setup_of_degrees (e : Fin r → Bool → Fin a) (R : Fin r → Option (Fin a))
    (h : ∀ t, e t false ≠ e t true) (high : Fin a → Bool) (k : ℕ)
    (hd : ∀ i, Fintype.card (Inc r e i) = if high i then k+1 else k)
    (hb : b ≤ c) (hk : k+1 ≤ b) (hk' : b ≤ 2*k)
    (pair : ∀ l, high l = false → GraphPair e R high l) :
    ∃ p : Par a b c r → ℂ,
      (∀ i, LinearIndependent ℂ (OldY e p i)) ∧
      (∀ i, LinearIndependent ℂ (OldZ e p i)) ∧
      (∀ l, high l = false → Nonempty (HardSetup e R p high l)) := by
  classical
  let L := {l : Fin a // high l=false}
  let d (l : L) := pair l.val l.property
  let D (l : L) := labels e (d l).i
  let T (l : L) := labels e l.val
  let j₀ (l : L) := (d l).s.val.1
  have hh (i) : (labels e i).card ≤ b := by rw [labels_card e h,hd]; split <;> omega
  have hC (i) : (labels e i).card ≤ c := (hh i).trans hb
  have hD (l : L) : j₀ l ∈ D l :=
    Finset.mem_image.mpr ⟨(d l).s,Finset.mem_univ _,rfl⟩
  have hDc (l : L) : (D l).card = k+1 := by
    change (labels e (d l).i).card = _
    rw [labels_card e h,hd,(d l).highDonor,if_pos rfl]
  have hTc (l : L) : (T l).card = k := by
    change (labels e l.val).card = _
    rw [labels_card e h,hd,l.property]
    rfl
  have H := hard_counts (b:=b) k D T j₀ hD (fun l => (d l).notRecipient) hDc hTc
    (fun l => (d l).disjoint) hk hk'
  have gY := selected_generic_all_independent (b:=b) (labels e) hh
  have gR := hard_old_marks (b:=b) D T j₀ hD (fun l => (d l).notRecipient) H.1 H.2.1 H.2.2
  obtain ⟨Y,hY,hy⟩ := (Contact.Generic.and gY gR).nonempty
  obtain ⟨Z,hZ⟩ := (selected_generic_all_independent (b:=c) (labels e) hC).nonempty
  let p : Par a b c r → ℂ := fun (t,j) => t.elim (fun i => j.elim (fun s => Y (i,s)) (fun l => Z (i,l))) (fun _ => 0)
  let y : Fin r → Vec b := fun i j => Y (i,j)
  let z : Fin r → Vec c := fun i j => Z (i,j)
  have hy' (i) : LinearIndependent ℂ (OldY e p i) :=
    (hY i).comp (labelEquiv e h i) (labelEquiv e h i).injective
  have hz' (i) : LinearIndependent ℂ (OldZ e p i) :=
    (hZ i).comp (labelEquiv e h i) (labelEquiv e h i).injective
  refine ⟨p,hy',hz',?_⟩
  intro l hl
  let P : L := ⟨l,hl⟩
  let F := d P
  obtain ⟨hnew,w,hwH,hwL,Hy,hHw,hHy,hkill⟩ := hy P
  have hnotZ := erase_notMem z (D P) (j₀ P) (hD P) (hZ F.i)
  obtain ⟨Hz,_,hHz⟩ := normalized_coord z (D P) (j₀ P) hnotZ
  refine ⟨⟨F.i,F.j,F.s,F.highDonor,F.hj,F.hjl,F.moved,F.alone,Hy,Hz,?_,?_,w,?_,?_,?_,?_⟩⟩
  · intro t
    by_cases ht : t=F.s
    · subst t
      rw [if_pos rfl]
      exact hHy
    · rw [if_neg ht]
      apply hkill _ _
      apply Submodule.subset_span
      refine ⟨t.val.1,Finset.mem_erase.mpr ⟨?_,Finset.mem_image.mpr ⟨t,Finset.mem_univ _,rfl⟩⟩,rfl⟩
      exact fun he => ht (incident_injective e F.i h he)
  · intro t
    have hm : t.val.1 ∈ D P := Finset.mem_image.mpr ⟨t,Finset.mem_univ _,rfl⟩
    have he : t.val.1 = F.s.val.1 ↔ t=F.s :=
      ⟨fun eq => incident_injective e F.i h eq,congrArg (fun s : Inc r e F.i => s.val.1)⟩
    change Hz (z t.val.1) = _
    rw [hHz t.val.1 hm]
    change (if t.val.1=F.s.val.1 then (1:ℂ) else 0) = (if t=F.s then 1 else 0)
    simp only [he]
  · exact (oldSpace_labels e F.i y).symm ▸ hwH
  · exact (oldSpace_labels e l y).symm ▸ hwL
  · rw [hHw]
    exact one_ne_zero
  · exact (oldSpace_labels e l y).symm ▸ hnew

#print axioms old_setup_of_degrees
end
end RectangularH3.G59

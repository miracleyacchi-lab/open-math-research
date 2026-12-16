import DonorRatioG59
import QuotientG59
import PacketLimit
namespace RectangularH3.G59
noncomputable section
open scoped BigOperators
variable {a b c r : ℕ}
def flatSmall : Small a b c ≃ₗ[ℂ] (Fin a × CornerRow b c → ℂ) where
  toFun f := fun (i,q) => f i q
  invFun f := fun i q => f (i,q)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def packetEta (e : Fin r → Bool → Fin a) (R : Fin r → Option (Fin a)) (p : Par a b c r → ℂ)
    (η : ℂ) := (qEta e R η p).map flatSmall.toLinearMap

theorem flat_mem {S : Submodule ℂ (Small a b c)} (x : Small a b c) :
    flatSmall x ∈ S.map flatSmall.toLinearMap ↔ x ∈ S :=
  ⟨fun ⟨_,hm,h⟩ => flatSmall.injective h ▸ hm,fun h => ⟨x,h,rfl⟩⟩

theorem radial_eta (e : Fin r → Bool → Fin a) (R : Fin r → Option (Fin a)) (η : ℂ)
    (p : Par a b c r → ℂ) (i j : Fin a) :
    support i (radial 1 (slope j-slope i) (slope j-slope i) (yNew p j) (zNew p j)) ∈ qEta e R η p := by
  convert qEta_add e R η p (.inr j) (fun k => if k=i then 1 else 0) using 1
  funext k
  change support i _ k = rowFrame k
    (fun j' l => (if k=i then 1 else 0)*(yG p (.inr j) j'*zG p (.inr j) l))
  rw [frame_outer]
  by_cases hk : k=i
  · subst k
    simp only [support,↓reduceIte,one_smul,yG,zG,frame_tilt,actual_A]
  · simp [support,hk]

theorem difference_eta (e : Fin r → Bool → Fin a) (R : Fin r → Option (Fin a)) (η : ℂ)
    (p : Par a b c r → ℂ) (i k j : Fin a) (hk : k ≠ i) (hj : j ≠ i) :
    support i (strip (dd (yNew p) i j k) (dd (zNew p) i j k)) ∈ qEta e R η p := by
  let S := (qEta e R η p).comap (supportLin i)
  have hR (j : Fin a) :
      radial 1 (slope j-slope i) (slope j-slope i) (yNew p j) (zNew p j) ∈ S :=
    radial_eta e R η p i j
  have h0 : radial 1 0 0 (yNew p i) (zNew p i) ∈ S := by
    simpa using hR i
  have hy : pivotY 1 (zNew p i) ∈ S := by
    change support i _ ∈ qEta e R η p
    have hh := left_eta_new (b:=b) e R η p i cross
    rwa [frame_cross,actual_B] at hh
  have hz : pivotZ 1 (yNew p i) ∈ S := by
    change support i _ ∈ qEta e R η p
    have hh := right_eta_new (c:=c) e R η p i cross
    rwa [frame_cross,actual_C] at hh
  have H (j : Fin a) (hj : j ≠ i) :=
    quot_mem S 1 _ _ (slope_sub_ne hj) (slope_sub_ne hj)
      (yNew p i) (yNew p j) (zNew p i) (zNew p j) (hR j) h0 hy hz
  have hh := exact_difference S 1 _ _ _ _ one_ne_zero
    (fun u v => own_eta e R η p i u v) (yNew p i) (yNew p j) (yNew p k)
    (zNew p i) (zNew p j) (zNew p k) (H j hj) (H k hk)
  change support i _ ∈ qEta e R η p at hh
  have hU : dd (yNew p) i j k = (fun l => (yNew p j l-yNew p i l)/(slope j-slope i) - (yNew p k l-yNew p i l)/(slope k-slope i)) := by
    funext l; simp [dd,div_eq_mul_inv,mul_comm]
  have hV : dd (zNew p) i j k = (fun l => (zNew p j l-zNew p i l)/(slope j-slope i) - (zNew p k l-zNew p i l)/(slope k-slope i)) := by
    funext l; simp [dd,div_eq_mul_inv,mul_comm]
  rw [hU,hV]
  exact hh

theorem oldY_limit (e : Fin r → Bool → Fin a) (R : Fin r → Option (Fin a))
    (p : Par a b c r → ℂ) (h : ∀ t, e t false ≠ e t true) (i : Fin a) (s : Inc r e i) :
    flatSmall (support i (strip (yOld p s.val.1) 0)) ∈ Packet.limitRows (packetEta e R p) := by
  -- Fix one endpoint direction from the base incidence graph, independently of eta.
  obtain ⟨q,hq⟩ := edge_select e h i s
  apply Packet.leading_mem (w := flatSmall (fun k =>
    if R s.val.1=some k then strip (fun j => transverse k q*yOld p s.val.1 j) 0 else 0))
  intro η _
  rw [← map_smul,← map_add]
  apply (flat_mem _).2
  obtain ⟨q',hq',hm⟩ := oldY_eta_basis e R η p h i s
  have he : q=q' := by
    apply transverse_unique i (e s.val.1 (!s.val.2))
    · have hi := s.property
      cases H : s.val.2
      · simp only [H,Bool.not_false] at hi ⊢
        exact fun hj => h s.val.1 (hi.trans hj.symm)
      · simp only [H,Bool.not_true] at hi ⊢
        exact fun hj => h s.val.1 (hj.trans hi.symm)
    · have hh := hq i
      have hh' := hq' i
      have hi := s.property
      cases H : s.val.2
      · simp only [H] at hi
        have hn : e s.val.1 true ≠ i := fun hj => h s.val.1 (hi.trans hj.symm)
        simpa [xG,hi,hn] using hh.trans hh'.symm
      · simp only [H] at hi
        have hn : e s.val.1 false ≠ i := fun hj => h s.val.1 (hj.trans hi.symm)
        simpa [xG,hi,hn] using hh.trans hh'.symm
    · have hh := hq (e s.val.1 (!s.val.2))
      have hh' := hq' (e s.val.1 (!s.val.2))
      cases H : s.val.2
      · simpa [xG,H,h s.val.1] using hh.trans hh'.symm
      · simpa [xG,H,(h s.val.1).symm] using hh.trans hh'.symm
  rwa [he]

theorem oldZ_limit (e : Fin r → Bool → Fin a) (R : Fin r → Option (Fin a))
    (p : Par a b c r → ℂ) (h : ∀ t, e t false ≠ e t true) (i : Fin a) (s : Inc r e i) :
    flatSmall (support i (strip 0 (zOld p s.val.1))) ∈ Packet.limitRows (packetEta e R p) := by
  -- Fix one endpoint direction from the base incidence graph, independently of eta.
  obtain ⟨q,hq⟩ := edge_select e h i s
  apply Packet.leading_mem (w := flatSmall (fun k =>
    if R s.val.1=some k then strip 0 (fun j => transverse k q*zOld p s.val.1 j) else 0))
  intro η _
  rw [← map_smul,← map_add]
  apply (flat_mem _).2
  obtain ⟨q',hq',hm⟩ := oldZ_eta_basis e R η p h i s
  have he : q=q' := by
    apply transverse_unique i (e s.val.1 (!s.val.2))
    · have hi := s.property
      cases H : s.val.2
      · simp only [H,Bool.not_false] at hi ⊢
        exact fun hj => h s.val.1 (hi.trans hj.symm)
      · simp only [H,Bool.not_true] at hi ⊢
        exact fun hj => h s.val.1 (hj.trans hi.symm)
    · have hh := hq i
      have hh' := hq' i
      have hi := s.property
      cases H : s.val.2
      · simp only [H] at hi
        have hn : e s.val.1 true ≠ i := fun hj => h s.val.1 (hi.trans hj.symm)
        simpa [xG,hi,hn] using hh.trans hh'.symm
      · simp only [H] at hi
        have hn : e s.val.1 false ≠ i := fun hj => h s.val.1 (hj.trans hi.symm)
        simpa [xG,hi,hn] using hh.trans hh'.symm
    · have hh := hq (e s.val.1 (!s.val.2))
      have hh' := hq' (e s.val.1 (!s.val.2))
      cases H : s.val.2
      · simpa [xG,H,h s.val.1] using hh.trans hh'.symm
      · simpa [xG,H,(h s.val.1).symm] using hh.trans hh'.symm
  rwa [he]

#print axioms difference_eta
#print axioms oldY_limit
#print axioms oldZ_limit
end
end RectangularH3.G59

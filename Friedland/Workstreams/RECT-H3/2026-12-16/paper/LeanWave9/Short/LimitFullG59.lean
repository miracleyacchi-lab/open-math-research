import PairToEtaG59
import EtaImageG59
namespace RectangularH3.G59
noncomputable section
open scoped BigOperators
open MvPolynomial
variable {a b c r : ℕ}

theorem LEta_full_of_strips (e : Fin r → Bool → Fin a) (R : Fin r → Option (Fin a))
    (p : Par a b c r → ℂ) (anchor : Fin a → Fin a) (ha : ∀ i, anchor i ≠ i)
    (hstrip : ∀ i U V, support i (strip U V) ∈ LEta e R p) :
    Packet.limitRows (packetEta e R p) = ⊤ := by
  classical
  let S := LEta e R p
  have hrow (i : Fin a) : S.comap (supportLin i) = ⊤ := by
    let W := S.comap (supportLin i)
    have hown (U : Vec b) (V : Vec c) : ownStrip U V ∈ W :=
      fixed_mem e R p _ (fun η => own_eta e R η p i U V)
    have hr (j : Fin a) :
        radial 1 (slope j-slope i) (slope j-slope i) (yNew p j) (zNew p j) ∈ W :=
      fixed_mem e R p _ (fun η => radial_eta e R η p i j)
    have h0 : radial 1 0 0 (yNew p i) (zNew p i) ∈ W := by simpa using hr i
    have hb : pivotY 1 (zNew p i) ∈ W := by
      apply fixed_mem
      intro η
      have hh := left_eta_new (b:=b) e R η p i cross
      rwa [frame_cross,actual_B] at hh
    have hc : pivotZ 1 (yNew p i) ∈ W := by
      apply fixed_mem
      intro η
      have hh := right_eta_new (c:=c) e R η p i cross
      rwa [frame_cross,actual_C] at hh
    exact row_top W hown (hstrip i) 1 _ _ (slope_sub_ne (ha i)) (slope_sub_ne (ha i))
      _ _ _ _ (hr (anchor i)) h0 hb hc
  have hall (T : Small a b c) : T ∈ S := by
    have hh (i : Fin a) : support i (T i) ∈ S := by
      change T i ∈ S.comap (supportLin i)
      rw [hrow]
      trivial
    have hsum := S.sum_mem (t:=Finset.univ) (fun i _ => hh i)
    convert hsum using 1
    funext k q
    simp only [support,Finset.sum_apply]
    rw [Fintype.sum_eq_single k]
    · simp
    · intro j hj; simp [Ne.symm hj]
  apply top_unique
  intro T _
  have h := hall (flatSmall.symm T)
  change flatSmall (flatSmall.symm T) ∈ Packet.limitRows (packetEta e R p) at h
  simpa only [LinearEquiv.apply_symm_apply] using h

theorem true_quotient_exists_of_limit (e : Fin r → Bool → Fin a) (R : Fin r → Option (Fin a))
    (p : Par a b c r → ℂ) (h : Packet.limitRows (packetEta e R p) = ⊤) :
    ∃ v : FullPar a b c r → ℂ, Function.Surjective (polyQ.map (eval v)).mulVec := by
  obtain ⟨η,_,hη⟩ := Packet.exists_top h
  refine ⟨etaSpecialise e R η p,?_⟩
  intro T
  let f : Small a b c := fun i q => T (i,q)
  have ht : flatSmall f ∈ packetEta e R p η := by rw [hη]; trivial
  have hf : f ∈ qEta e R η p := (flat_mem f).1 ht
  exact etaSpace_image e R η p f hf

theorem lift_of_LEta (e : Fin r → Bool → Fin a) (R : Fin r → Option (Fin a))
    (p : Par a b c r → ℂ) (h : Packet.limitRows (packetEta e R p) = ⊤)
    (hcore : ComplexSpan a b c r) :
    ComplexSpan a (b+2) (c+2) (r+a) := by
  classical
  have gQ := Contact.generic_surjective polyQ (true_quotient_exists_of_limit e R p h)
  obtain ⟨P,hq,hc⟩ := (Contact.Generic.and gQ (core_generic hcore)).nonempty
  have hh := full_from_Q_core P hq hc
  let B : ExtendedB b ≃ Fin (b+2) := Fintype.equivFinOfCardEq (by simp [ExtendedB])
  let C' : ExtendedC c ≃ Fin (c+2) := Fintype.equivFinOfCardEq (by simp [ExtendedC])
  let J : Lbl r a ≃ Fin (r+a) := Fintype.equivFinOfCardEq (by simp [Lbl])
  refine ⟨fun t i => eval P (fullX (J.symm t) i),
    fun t j => eval P (fullY (J.symm t) (B.symm j)),
    fun t l => eval P (fullZ (J.symm t) (C'.symm l)),?_⟩
  intro T
  obtain ⟨q,hq⟩ := hh (fun (i,j,l) => T i (B j) (C' l))
  refine ⟨fun t i => q (J.symm t,.inl i),
    fun t j => q (J.symm t,.inr (.inl (B.symm j))),
    fun t l => q (J.symm t,.inr (.inr (C'.symm l))),?_⟩
  intro i j l
  rw [← Equiv.sum_comp J]
  have hh := congrFun hq (i,B.symm j,C'.symm l)
  rw [trueJac_act] at hh
  simpa only [Equiv.symm_apply_apply, Equiv.apply_symm_apply] using hh.symm

#print axioms LEta_full_of_strips
#print axioms lift_of_LEta
end
end RectangularH3.G59

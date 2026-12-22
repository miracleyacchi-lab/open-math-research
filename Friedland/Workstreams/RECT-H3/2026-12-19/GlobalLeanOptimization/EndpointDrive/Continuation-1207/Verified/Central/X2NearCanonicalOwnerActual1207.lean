import X2NearReceiverLabelTransport1207
import X2NearActualOwnerEpsilon1207

namespace RectangularH3.X2
open Polynomial Module
open scoped Matrix BigOperators

/-- The chosen eta really supplies the internal zero-fibre kernel
input of the same positive-branch original owner Horner construction.
This is a local receiver, not the combined H₀ or final raw matrix. -/
theorem near_canonical_owner_actual1207
    {a b c r m n d k v w rounds rEnd : ℕ} {T : Type*} [Fintype T]
    (g : Fin a) (linked : ℕ → Bool) (offset : Fin (rounds+1) → ℕ)
    (hw : w<v) (hw0 : 0<w)
    (α : Fin (k+1) → ℂ) (hα : Function.Injective α) (hαn : ∀ i, α i≠0)
    (a₀ : ℂ) (ha : ∀ i, a₀ ≠ α i) (han : a₀≠0)
    (color : Fin v → Bool) (owner : Bool → Fin (k+1)) (ho : Function.Injective owner)
    (hc : ∀ j, ¬(color j = color (segmentRotation0245 hw j) ∧
      color (segmentRotation0245 hw j) =
        color (segmentRotation0245 hw (segmentRotation0245 hw j))))
    (root : Fin 3 → ℂ) (hr : Function.Injective root) (hroot : ∀ j, root j^3=1)
    (hb : ((rounds*(k*v+w))/v+rEnd+1+(rounds+1))*(k*v+w) ≤
          ((k*v+w)+v)*((rounds*(k*v+w))/v+rEnd+1))
    (e : (Fin m ⊕ T) ≃ NearLabels1057 (k+1) v w)
    (P : (Fin b → ℂ) →ₗ[ℂ] (x2LiteralSecond1034 d linked → ℂ))
    (Q : (Fin c → ℂ) →ₗ[ℂ] (NearLabels1057 k v w → ℂ)) (hQ : Function.Surjective Q)
    (p : (Fin m ⊕ T) ↪ Fin r) (pn : Fin n ↪ Fin r)
    (hdj : Disjoint (Set.range p) (Set.range pn)) (y₀ : Fin r → Fin b → ℂ)
    (z₀ : Fin r → Fin c → ℂ)
    (Ui : Submodule ℂ (Fin b → ℂ)) (Kill : Submodule ℂ (Fin m ⊕ T → ℂ))
    (hP : Function.Surjective (P.comp Ui.subtype))
    (hUi : finrank ℂ Ui = finrank ℂ (Fin m ⊕ T → ℂ))
    (hdn : d ≤ n) (hNext : finrank ℂ Ui + (n-d) ≤ finrank ℂ (Fin b → ℂ))
    (dOut : ℕ) (hKd : finrank ℂ Kill ≤ dOut)
    (hOut : finrank ℂ Ui + (dOut-finrank ℂ Kill) ≤ finrank ℂ (Fin b → ℂ))
    (hfit : (nearRev0857 d linked (fun _ => (0:ℂ)) (fun _ => 0) d).length+2 ≤
      Fintype.card (Fin m))
    (dir : Fin a → ℂ) (hdir : dir g ≠ 0) (tilt : Fin n → Fin a → ℂ) :
    let len := fun j : Fin (rounds+1) => nearEq72Length0945 k v w rounds rEnd j.val
    (∀ j, 0 < len j) → (∀ j, offset j + len j ≤ d) → offset 0=0 →
    (∀ j : Fin rounds, offset j.succ = offset j.castSucc+len j.castSucc) →
    offset (Fin.last rounds)+len (Fin.last rounds)=d →
    (∀ j i, i < len j → linked (offset j+i) = decide (j≠0 ∧ i=0)) →
    ∃ (η ε : ℂ) (s : Fin m ⊕ T → ℂ) (W : Fin d → Fin m → ℂ) (V : Fin d → Fin n → ℂ)
      (y : Fin r → Fin b → ℂ) (z : Fin r → Fin c → ℂ),
      η ≠ 0 ∧ ε ≠ 0 ∧ Function.Injective s ∧
      (∀ h, Q (z (p h)) = nearThirdTable1057 hw.le
        (nearEtaSameFrame1034 (w:=w) (segmentRotation0245 hw) color owner ho hc root η) (e h)) ∧
      (∀ pt, pt ∉ Set.range p → z pt = z₀ pt) ∧
      (∀ pt, pt ∉ Set.range p → pt ∉ Set.range pn → y pt = y₀ pt) ∧
      (∀ i l, (∑ j, W i j * y (p (.inl j)) l) + (∑ j, V i j * y (pn j) l) = 0) ∧
      Function.Injective (nearNativePhysical0922 g P Q y z p Sum.inl pn s dir tilt W V 0).transpose.mulVec := by
  classical
  let _ : Infinite ℂ := Infinite.of_injective (fun j : ℕ => (j : ℂ)) Nat.cast_injective
  intro len hlen hbound hfirst hnext hlast hwhere
  obtain ⟨η,hη,hInj⟩ := near_same_eta_witness1140 hw hw0 α hα hαn a₀ ha han color owner ho hc root hr hroot
    hb offset linked hlen hbound hfirst hnext hlast hwhere
  let π := segmentRotation0245 hw
  let f := nearEtaSameFrame1034 (w:=w) π color owner ho hc root η
  let Z := nearThirdTable1057 hw.le f
  let τ := nearNativeTau1057 (w:=w) π color owner root
  let lam := nearNativeLambda1057 (v:=v) (w:=w) α a₀
  let X := x2LiteralNumber1034 (k:=ℂ) d linked
  let A := x2LiteralLink1034 (k:=ℂ) d linked
  let B := x2LiteralFinal1034 (k:=ℂ) d linked
  obtain ⟨z,hz,houtside⟩ := near_realize_third_marks1207 p Q hQ z₀ (Z ∘ e)
  have hz' : (fun h => Q (z (p h))) = Z ∘ e := funext hz
  have hInj' : Function.Injective
      (nearZeroOwnerReceiver0945 (d:=d) linked X A B (τ ∘ e) (lam ∘ e)
        (fun h => Q (z (p h)))).transpose.mulVec := by
    rw [hz']
    exact near_receiver_label_transport1207 e linked X A B τ lam Z hInj
  obtain ⟨hτCube,hτ,hLam⟩ := near_native_spectral_guards1057 (w:=w) π color owner root hroot α hαn a₀ han
  let tag : Fin m ⊕ T → ℂ := fun h => ((Fintype.equivFin (Fin m ⊕ T) h).val : ℂ)
  have htag : Function.Injective tag :=
    Nat.cast_injective.comp (Fin.val_injective.comp (Fintype.equivFin (Fin m ⊕ T)).injective)
  have hd : 0 < d := by
    have h := hlen 0
    have hh := hbound 0
    omega
  have hspan (S : Submodule ℂ (x2LiteralSecond1034 d linked → ℂ))
      (hx : ∀ j ≤ d, X j ∈ S) (ha : ∀ j < d, linked j = true → A j ∈ S)
      (hb : B ∈ S) : S = ⊤ := by
    apply top_unique
    rw [← (Pi.basisFun ℂ (x2LiteralSecond1034 d linked)).span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨(ij|pt),rfl⟩
    · cases ij with
      | inl i =>
        have hi : i.val ≤ d := by have := i.isLt; omega
        simpa [X,x2LiteralNumber1034,hi,Pi.basisFun_apply] using hx i.val hi
      | inr i =>
        simpa [A,x2LiteralLink1034,i.val.isLt,i.property,Pi.basisFun_apply] using
          ha i.val.val i.val.isLt i.property
    · cases pt
      simpa [B,x2LiteralFinal1034,Pi.basisFun_apply] using hb
  obtain ⟨ε,s,W,V,y,F,Next,Out,hε,_,hs,hy,_,_,_,_,hC,hP⟩ :=
    near_actual_owner_epsilon1207 g P Q z p pn hdj y₀ Ui Kill hP hUi hdn hNext dOut hKd hOut
      hd linked X A B hfit hspan (τ ∘ e) (lam ∘ e) tag
      (fun h => hτCube (e h)) (fun h => hτ (e h)) (fun h => hLam (e h)) htag hInj' dir hdir tilt
  exact ⟨η,ε,s,W,V,y,z,hη,hε,hs,hz,houtside,hy,hC,hP⟩

#print axioms near_canonical_owner_actual1207
end RectangularH3.X2

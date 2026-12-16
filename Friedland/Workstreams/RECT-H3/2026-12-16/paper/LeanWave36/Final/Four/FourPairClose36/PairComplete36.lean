import PairAdded36
import PairHome36

/-! Normalization of both gauges and elimination of the auxiliary
functionals by the *same* completed divided-difference cancellations. -/
namespace RectangularH3.Four.Jet.Block
noncomputable section
open Bins Bins.Shape Bins.Shape.Opposite
open scoped BigOperators Classical
variable {P E S : Type*} [Fintype P] [Fintype E] [Fintype S] {k p l m J δ : ℕ}

namespace Chart
variable {Γ : (Fin k → ℂ) →ₗ[ℂ] S → ℂ} {R : (P → ℂ) →ₗ[ℂ] S → ℂ}
    (C : Chart R E) (A : Chart Γ (Fin p)) (U V : (P → ℂ) →ₗ[ℂ] Fin k → ℂ)

def projectPair : Projection E p :=
  fun i => if i=0 then represent C A U else represent C A V

omit [Fintype P] in
theorem weak_back (hU : ∀ w,Γ (U w)=0) (hc : ∀ s,U (C.pin s)=0)
    (x : Cell p l → ℂ) (h : S → Fin l → ℂ) (w : P → ℂ) (z : Fin l → ℂ) :
    test z (U w) (A.back x h) = freeA (projectPair C A U V) x (C.change w) z := by
  rw [A.back_test,hU]
  change _ = test z (fun j => Bins.Shape.read (C.change w ∘ Sum.inl)
    (projectPair C A U V 0 j)) x
  simp only [projectPair,ite_true,Pi.zero_apply,zero_mul,Finset.sum_const_zero,add_zero]
  rw [represent_read C A U (fun s => by rw [hc,map_zero])]

omit [Fintype P] in
theorem strong_back (hV : ∀ w,Γ (V w)=R w) (hc : ∀ s,V (C.pin s)=A.pin s)
    (x : Cell p l → ℂ) (h : S → Fin l → ℂ) (β : S → ℂ)
    (w : P → ℂ) (z : Fin l → ℂ) (u : S → ℂ) :
    test z (V w) (A.back x h) + ∑ s,u s * (Γ (V w) s * β s) =
      freeB (projectPair C A U V) x h β (C.change w) z u := by
  rw [A.back_test,hV]
  change _ = test z (fun j => Bins.Shape.read (C.change w ∘ Sum.inl)
    (projectPair C A U V 1 j)) x + (∑ s,R w s * ∑ j,z j * h s j) +
    ∑ s,u s * (R w s * β s)
  simp only [projectPair,if_neg (by decide : (1:Fin 2)≠0)]
  rw [represent_read C A V (fun s => by rw [hc,A.clear_pin])]

end Chart

def moving (V : Fin k → P → ℂ) (Γ : (Fin k → ℂ) →ₗ[ℂ] S → ℂ)
    (x : Cell k l → ℂ) (β : S → ℂ) (z : Fin l → ℂ) (u : S → ℂ) : Trial P :=
  (singleSheet V x).flip z + (dot (fun s => u s*β s)).comp (Γ.comp (lift V))

theorem moving_eval (V : Fin k → P → ℂ) (Γ : (Fin k → ℂ) →ₗ[ℂ] S → ℂ)
    (x : Cell k l → ℂ) (β : S → ℂ) (z : Fin l → ℂ) (u : S → ℂ) (w : P → ℂ) :
    moving V Γ x β z u w =
    test z (lift V w) x + ∑ s,u s * (Γ (lift V w) s * β s) := by
  change test z (lift V w) x + (∑ s,Γ (lift V w) s*(u s*β s))=_
  congr 1
  exact Finset.sum_congr rfl (fun _ _ => by ring)

omit [Fintype P] [Fintype E] [Fintype S] in
theorem cancel_mix (t : Fin m → ℂ) (y : Fin m → P → ℂ) (w : Fin J → Fin m → ℂ) (r : ℕ)
    (g : (P → ℂ) →ₗ[ℂ] E ⊕ S → ℂ) (a : Trial P) (b : Trial (E ⊕ S)) (i : Fin m)
    (hz : ∀ j,∑ h,w j h • y h=0) (hd : a (y i)=0)
    (hp : ∀ h,diff r (t h) (t i)*a (y h)=b (g (y h))) :
    ∀ j,a (mixRows t y w r i j)=0 := by
  intro j
  cases j with
  | none => exact hd
  | some j =>
    have h := congrArg (b.comp g) (hz j)
    simp only [map_sum,map_smul,map_zero,LinearMap.comp_apply,smul_eq_mul] at h
    simp only [mixRows,map_sum,map_smul,smul_eq_mul,mul_assoc,hp]
    exact h

namespace Layout
variable (F : Layout P k l m J)

theorem realize (a : Fin δ → Option (Fin J) → ℂ) (u : Fin m → Fin δ → ℂ)
    (hi : LinearIndependent ℂ a) (hc : F.clear a u)
    (he : Fintype.card E+δ=Fintype.card P) (hp : p+δ=k) :
    ∃ (Q : Projection E p) (W : Fin m → E ⊕ Fin δ → ℂ),
      Total W ∧ RoomG Q F.t W F.z u F.r := by
  let Γ := select F.e a
  let U := lift F.U
  let V := lift F.V
  let R := Γ.comp V
  obtain ⟨r,hr,hr'⟩ := fill_axes F.e F.d F.U F.V F.anchor F.anchorRows a hi
  obtain ⟨C,hC⟩ := chart (E:=E) R r hr' (by simpa using he)
  obtain ⟨A,hA⟩ := chart (E:=Fin p) Γ (V.comp r) hr' (by simpa using hp)
  have hu (w : P → ℂ) : Γ (U w)=0 := by
    funext s
    change (∑ j,a s j*Bins.Shape.read w (F.U (F.e j)))=0
    simp [F.front,Bins.Shape.read]
  let Q := Chart.projectPair C A U V
  let W : Fin m → E ⊕ Fin δ → ℂ := fun i => C.change (F.y i)
  refine ⟨Q,W,C.total F.y F.span,?_⟩
  intro x h β h₀ h₁ hh
  obtain ⟨L,hL⟩ := hh
  have hw := Chart.weak_back C A U V hu (fun s => by rw [hC];exact hr s) x h
  have hv := Chart.strong_back C A U V (fun _ => rfl) (fun s => by simp only [hA,hC,LinearMap.comp_apply]) x h β
  have test₀ (i) : test (F.z i) (lift F.U (F.y i)) (A.back x h)=0 :=
    (hw _ _).trans (h₀ i)
  have test₁ (i j) :
      test (F.z i) (lift F.V (F.bus i j)) (A.back x h) +
      ∑ s,u i s * (select F.e a (lift F.V (F.bus i j)) s * β s)=0 := by
    let M := moving F.V Γ (A.back x h) β (F.z i) (u i)
    have hm (w) : M w=freeB Q x h β (C.change w) (F.z i) (u i) :=
      (moving_eval _ _ _ _ _ _ _).trans (hv _ _ _)
    rw [←moving_eval]
    apply cancel_mix F.t F.y F.w F.r C.change M (L i) i F.cancel
    · exact (hm _).trans (h₁ i)
    · intro r
      rw [hm]
      exact hL i r
  obtain ⟨hz,hβ⟩ := hc (A.back x h) β test₀ test₁
  obtain ⟨hx,hh⟩ := A.back_zero x h hz
  exact ⟨hx,hh,hβ⟩

#print axioms realize
end Layout
#print axioms moving_eval
#print axioms cancel_mix
end
end RectangularH3.Four.Jet.Block


/-! All paired four-row data and hence the strict four-row GridSpan
theorem. No upper endpoint or other rectangular H3 input is used here. -/
namespace RectangularH3.Four.Jet
open Bins

theorem everyG {k l m D δ : ℕ} (H : PairData k l m D δ)
    (h : (k+1)*(l+1)+δ≤(D+3)*(m+1)) : ∃ Q, suppliesG H Q := by
  have A := H.flexG h
  obtain ⟨S⟩ := Flex.arrange A
  have hd := H.hd'
  have hk := H.hk
  have hr := H.opposite_room _ (A.stride (D+1) le_rfl).2
  have hb : D+1+1+width (k+1) (l+1) (m+1) (D+1)≤k+D+1 := by omega
  obtain ⟨F⟩ := S.grid_layout A H.front hb
  obtain ⟨a,u,ha,hu⟩ := F.augment (δ:=δ) (by omega) h
  have hc : Fintype.card H.Seat + δ = Fintype.card (S.Seat (k+D+1)) :=
    H.seat_card.trans (S.seat_card A).symm
  obtain ⟨Q,W,hW,hG⟩ := F.realize (p:=k+1-δ) a u ha hu hc (by omega)
  exact ⟨Q,F.t,W,F.z,u,F.r,F.inj,hW,hG⟩

theorem four_complete (b c : ℕ) (hs : Strict 4 b c) :
    GridSpan 4 b c (expected 4 b c) :=
  four_of_oneG (fun _ _ _ _ _ H h => everyG H h) b c hs

#print axioms everyG
#print axioms four_complete
end RectangularH3.Four.Jet

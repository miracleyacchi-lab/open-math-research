import X2OneRawPhysicalGeneric2033
import X2MassStripeTransverse1352
import X2CommonOutgoing77_0330
import X2AnchorLabelDefs1949
import Mathlib.Tactic.Ring


namespace RectangularH3.X2
open Module Submodule
variable {k F D R : Type*} [Field k] [Infinite k] [Fintype F] [Fintype D] [Fintype R]
  [DecidableEq F]

omit [Infinite k] [Fintype F] in
theorem mass_stripe_primary_independent_canonical2113 {P : Type*} [Fintype P]
    (a : P ↪ F) (b : P → F) (hb : ∀ r,b r∉Set.range a) :
    LinearIndependent k (massStripeW1352 (k:=k) a b) := by
  classical
  have hp (m n : P) : massStripeW1352 (k:=k) a b m (a n) = if m=n then 1 else 0 := by
    have hb' : a n ≠ b m := fun e => hb m ⟨n,e⟩
    simp [massStripeW1352,Pi.single_apply,hb',a.injective.eq_iff,eq_comm]
  have hr (x : P → k) (n : P) :
      ((Fintype.linearCombination k (massStripeW1352 a b)) x) (a n) = x n := by
    simp [Fintype.linearCombination_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,hp]
  rw [linearIndependent_iff_injective_fintypeLinearCombination]
  intro x y h
  funext n
  exact (hr x n).symm.trans ((congrFun h (a n)).trans (hr y n))

/-- Same labels, mass-zero graph and two physical slope diagonals. The
outgoing kernel has exactly the required W′ intersection and no spurious
kernel on the ordinary diagonal. The in/out planes are still to be read
from an ambient realization of this same source frame. -/
theorem same_stripe_select_kernel_77_canonical2113
    (a : D ⊕ R ↪ F) (b : D ⊕ R → F) (hb : ∀ m,b m ∉ Set.range a)
    (hpair : Function.Injective (b ∘ Sum.inl : D → F))
    (slope : F → k) (s₀ star : k) (hs : ∀ r : D, slope (a (.inl r)) ≠ slope (b (.inl r)))
    (h₀ : ∀ n : D⊕R,slope (a n) ≠ s₀) (hA : s₀ ≠ star)
    (m : ℕ)
    (hCap : Fintype.card (D⊕R)+m ≤ Fintype.card F)
    (hSmall : Fintype.card D ≤ m) :
    let w := massStripeW1352 (k:=k) a b
    let W := Submodule.span k (Set.range w)
    let Ws := Submodule.span k (Set.range (fun r : D => w (.inl r)))
    let W₀ := W.map (coordinateDiagonal (slopeDiagonal0113 slope s₀))
    let Wstar := W.map (coordinateDiagonal (slopeDiagonal0113 slope star))
    let S := Ws.map (coordinateDiagonal (slopeDiagonal0113 slope star))
    ∃ N : Submodule k (F→k), finrank k N=m ∧ S≤N ∧ Disjoint N W ∧
      N ⊓ W₀=⊥ ∧ N ⊓ Wstar=S := by
  classical
  intro w W Ws W₀ Wstar S
  have hD : Disjoint W S := by
    have hm (r : D) : (slope (b (.inl r))-star)⁻¹ ≠ (slope (a (.inl r))-star)⁻¹ := by
      intro e
      have e' := congrArg (fun v : k => v + star) (inv_injective e)
      exact hs r (by simpa only [sub_add_cancel] using e'.symm)
    have h := mass_stripe_transverse1352 a b hb hpair (fun _ => (1:k))
      (slopeDiagonal0113 slope star) (fun _ => one_ne_zero)
      (fun r => by simpa only [one_mul,mul_one,slopeDiagonal0113] using hm r)
    have he : coordinateDiagonal (fun _ : F => (1:k)) = LinearMap.id := by
      ext x l
      simp [coordinateDiagonal]
    rw [he,Submodule.map_id] at h
    exact h
  have hD₀ : Disjoint W₀ S := by
    apply mass_stripe_transverse1352 a b hb hpair _ _
    · intro j
      exact inv_ne_zero (sub_ne_zero.mpr (h₀ j))
    · intro r he
      let x := slope (a (.inl r))
      let y := slope (b (.inl r))
      have hxy : x≠y := hs r
      change (x-s₀)⁻¹*(y-star)⁻¹ = (x-star)⁻¹*(y-s₀)⁻¹ at he
      have ht : (x-s₀)*(y-star)=(x-star)*(y-s₀) :=
        inv_injective (by simpa only [mul_inv] using he)
      have hz : (x-y)*(s₀-star)=0 := by
        calc
          _ = (x-s₀)*(y-star) - (x-star)*(y-s₀) := by ring
          _ = 0 := sub_eq_zero.mpr ht
      exact (mul_ne_zero (sub_ne_zero.mpr hxy) (sub_ne_zero.mpr hA)) hz
  have hS : S≤Wstar := Submodule.map_mono (Submodule.span_mono (by
    rintro _ ⟨l,rfl⟩
    exact ⟨Sum.inl l,rfl⟩))
  have hdWEq : finrank k W = Fintype.card (D⊕R) := finrank_span_eq_card
    (mass_stripe_primary_independent_canonical2113 (k:=k) a b hb)
  have hdW := hdWEq.le
  have hds : finrank k Ws ≤ Fintype.card D := finrank_range_le_card (R:=k) (fun r : D => w (.inl r))
  have h₀Cap : finrank k W₀ + m ≤ finrank k (F→k) := by
    change finrank k (W.map (coordinateDiagonal (slopeDiagonal0113 slope s₀)))+m ≤ _
    rw [Module.finrank_fintype_fun_eq_card]
    exact (Nat.add_le_add_right ((Submodule.finrank_map_le _ _).trans hdW) m).trans hCap
  have hstarCap : finrank k Wstar + m ≤ finrank k (F→k) := by
    change finrank k (W.map (coordinateDiagonal (slopeDiagonal0113 slope star)))+m ≤ _
    rw [Module.finrank_fintype_fun_eq_card]
    exact (Nat.add_le_add_right ((Submodule.finrank_map_le _ _).trans hdW) m).trans hCap
  have hWCap : finrank k W + m ≤ finrank k (F→k) := by
    rw [Module.finrank_fintype_fun_eq_card]
    exact (Nat.add_le_add_right hdW m).trans hCap
  have hSdim : finrank k S ≤ m := ((Submodule.finrank_map_le _ _).trans hds).trans hSmall
  obtain ⟨N,hN,hSN,hNW,hN₀,hNs⟩ :=
    select_outgoing_kernel_77_0245 W W₀ Wstar S m hS hD.symm hD₀.symm hWCap h₀Cap hstarCap hSdim
  exact ⟨N,hN,hSN,hNW,hN₀,hNs⟩

end RectangularH3.X2

namespace RectangularH3.X2
open LinearMap Module Submodule
variable {k B E : Type*} [Field k] [Infinite k] [Fintype B] [Fintype E]
  [DecidableEq B] [DecidableEq E]

theorem actual_mass_labels_kernel_canonical2113 (d r m : ℕ) (hr : r≤d)
    (hbudget : 2*d-r≤Fintype.card B) (hgt : d<Fintype.card B)
    (hCap : d+m≤Fintype.card (B⊕E)) (hSmall : d-r≤m)
    (s : B⊕E→k) (s₀ s₁ : k) (hs : Function.Injective s)
    (h₀ : ∀ l : B,s (.inl l)≠s₀) (ha : s₀≠s₁) :
    ∃ (a : (Fin (d-r)⊕Fin r)↪B) (b : (Fin (d-r)⊕Fin r)→B),
      (∀ t,b t∉Set.range a) ∧
      (Function.Injective (b ∘ Sum.inl : Fin (d-r)→B)) ∧
      let w := fun t => Sum.elim (massStripeW1352 (k:=k) a b t) (fun _ : E => (0:k))
      let W := Submodule.span k (Set.range w)
      let Ws := Submodule.span k (Set.range (fun t : Fin (d-r) => w (.inl t)))
      let W₀ := W.map (coordinateDiagonal (slopeDiagonal0113 s s₀))
      let Wstar := W.map (coordinateDiagonal (slopeDiagonal0113 s s₁))
      let S := Ws.map (coordinateDiagonal (slopeDiagonal0113 s s₁))
      ∃ N : Submodule k (B⊕E→k), finrank k N=m ∧ S≤N ∧ Disjoint N W ∧
        N⊓W₀=⊥ ∧ N⊓Wstar=S := by
  classical
  let p := Fintype.card B
  let A := Fin (d-r)
  let R := Fin r
  let C := Fin (p-(2*(d-r)+r))
  let L := PairLabels0134 A R C
  have hCard : Fintype.card L = Fintype.card B := by
    simp only [L,A,R,C,PairLabels0134,Fintype.card_sum,Fintype.card_fin]
    dsimp [p]
    omega
  let e : L ≃ B := Fintype.equivOfCardEq hCard
  let q : A⊕C := if h : 0<d-r then .inl ⟨0,h⟩ else .inr ⟨0, by dsimp [p]; omega⟩
  let a : (A⊕R)↪B := (anchorPos1858 (C:=C)).trans e.toEmbedding
  let b : (A⊕R)→B := e ∘ anchorNeg1858 q
  have hb : ∀ t,b t∉Set.range a := by
    rintro t ⟨u,hu⟩
    have he : anchorPos1858 u = anchorNeg1858 q t := e.injective hu
    generalize hq : q = q' at he
    rcases u with (u|u) <;> rcases t with (t|t) <;> rcases q' with (q'|q')
    all_goals first
      | exact Sum.inl_ne_inr (Sum.inl.inj he)
      | exact Sum.inl_ne_inr he
      | exact Sum.inr_ne_inl he
      | exact Sum.inl_ne_inr (Sum.inr.inj he)
  have hp : Function.Injective (b ∘ Sum.inl : A→B) := by
    intro u v he
    change e (.inl (.inr u)) = e (.inl (.inr v)) at he
    exact Sum.inr.inj (Sum.inl.inj (e.injective he))
  let A₀ := a.trans (⟨Sum.inl,Sum.inl_injective⟩ : B↪B⊕E)
  let B₀ : A ⊕ R → B ⊕ E := fun t => Sum.inl (b t)
  have hb₀ : ∀ t, B₀ t∉Set.range A₀ := by
    rintro t ⟨u,hu⟩
    exact hb t ⟨u,Sum.inl.inj hu⟩
  have hp₀ : Function.Injective (B₀ ∘ Sum.inl : A→B⊕E) := Sum.inl_injective.comp hp
  have he (t : A⊕R) : massStripeW1352 (k:=k) A₀ B₀ t =
      Sum.elim (massStripeW1352 (k:=k) a b t) (fun _ : E => (0:k)) := by
    funext l
    cases l <;> simp [massStripeW1352,A₀,B₀,Pi.single_apply]
  refine ⟨a,b,hb,hp,?_⟩
  have h := same_stripe_select_kernel_77_canonical2113 A₀ B₀ hb₀ hp₀ s s₀ s₁
    (fun x e => hb₀ (.inl x) ⟨.inl x,hs e⟩) (fun x => h₀ (a x)) ha m
    (by simpa [A,R,Fintype.card_sum,Nat.sub_add_cancel hr] using hCap)
    (by simpa [A] using hSmall)
  have hfun : massStripeW1352 (k:=k) A₀ B₀ =
      (fun t => Sum.elim (massStripeW1352 (k:=k) a b t) (fun _ : E => (0:k))) := funext he
  simpa only [hfun] using h

end RectangularH3.X2


namespace RectangularH3.X2
open Submodule LinearMap Module
variable {k B E : Type*} [Field k] [Infinite k] [Fintype B] [Fintype E]
  [DecidableEq B] [DecidableEq E]

/-- The same anchored stripes used in the physical rank construction
supply the precise supported transverse banks needed by GuardOneRaw.
The actual (77) kernel N is retained, not replaced by an unrelated seed. -/
theorem x2_native_mass_guard_banks_canonical2113 (d r m : ℕ)
    (hr : r≤d) (hbudget : 2*d-r≤Fintype.card B) (hgt : d<Fintype.card B)
    (hCap : d+m≤Fintype.card (B⊕E)) (hSmall : d-r≤m)
    (s : B⊕E→k) (star : E) (hs : Function.Injective s) (hzero : ∀ l,s l≠0) :
    ∃ (a : (Fin (d-r)⊕Fin r)↪B) (b : (Fin (d-r)⊕Fin r)→B),
      (∀ t,b t∉Set.range a) ∧
      Function.Injective (b ∘ Sum.inl : Fin (d-r)→B) ∧
      let w := fun t => Sum.elim (massStripeW1352 (k:=k) a b t) (fun _ : E => (0:k))
      let W := Submodule.span k (Set.range w)
      let WP := Submodule.span k (Set.range (fun t : Fin (d-r) => w (.inl t)))
      let S := WP.map (markedPhysicalDiagonal1352 s (s (.inr star)))
      let W₀ := W.map (markedPhysicalDiagonal1352 s 0)
      let Wstar := W.map (markedPhysicalDiagonal1352 s (s (.inr star)))
      (∀ x ∈ W,∀ j : E,x (.inr j)=0) ∧ WP ≤ W ∧
      finrank k W=d ∧ finrank k WP=d-r ∧ Disjoint S W ∧
      ∃ N : Submodule k (B⊕E→k), finrank k N=m ∧ S≤N ∧ Disjoint N W ∧
        N⊓W₀=⊥ ∧ N⊓Wstar=S := by
  classical
  obtain ⟨a,b,hb,hpair,hN⟩ := actual_mass_labels_kernel_canonical2113 d r m hr hbudget hgt hCap hSmall
    s 0 (s (.inr star)) hs (fun l => hzero (.inl l)) (Ne.symm (hzero (.inr star)))
  let w := fun t => Sum.elim (massStripeW1352 (k:=k) a b t) (fun _ : E => (0:k))
  let W := Submodule.span k (Set.range w)
  let WP := Submodule.span k (Set.range (fun t : Fin (d-r) => w (.inl t)))
  have hW : ∀ x ∈ W,∀ j : E,x (.inr j)=0 := by
    intro x hx j
    have hle : W ≤ LinearMap.ker (LinearMap.proj (.inr j : B⊕E) : (B⊕E→k) →ₗ[k] k) :=
      Submodule.span_le.mpr (by rintro _ ⟨t,rfl⟩; rfl)
    exact hle hx
  have hWP : WP≤W := Submodule.span_mono (by rintro _ ⟨t,rfl⟩;exact ⟨Sum.inl t,rfl⟩)
  let a' := a.trans (⟨Sum.inl,Sum.inl_injective⟩ : B↪B⊕E)
  let b' : (Fin (d-r)⊕Fin r)→B⊕E := Sum.inl ∘ b
  have hb' : ∀ t,b' t∉Set.range a' := by
    rintro t ⟨l,h⟩
    exact hb t ⟨l,Sum.inl.inj h⟩
  have hw : massStripeW1352 (k:=k) a' b' = w := by
    funext t l
    cases l <;> simp [massStripeW1352,a',b',w,Pi.single_apply]
  have hli : LinearIndependent k w := hw ▸ mass_stripe_primary_independent_canonical2113 a' b' hb'
  have hWdim : finrank k W=d := by
    change finrank k (Submodule.span k (Set.range w)) = d
    rw [finrank_span_eq_card hli]
    simp [Nat.sub_add_cancel hr]
  have hWPdim : finrank k WP=d-r := by
    change finrank k (Submodule.span k (Set.range (w ∘ (Sum.inl : Fin (d-r) → Fin (d-r)⊕Fin r)))) = d-r
    rw [finrank_span_eq_card (hli.comp Sum.inl Sum.inl_injective)]
    simp
  have hstar : ∀ l : B,s (.inl l)≠s (.inr star) := fun _ h=> Sum.inl_ne_inr (hs h)
  have hread0 := marked_physical_diagonal_map1352 s 0 (fun l => hzero (.inl l)) W hW
  have hread1 := marked_physical_diagonal_map1352 s (s (.inr star)) hstar W hW
  have hreadp := marked_physical_diagonal_map1352 s (s (.inr star)) hstar WP
    (fun x hx => hW x (hWP hx))
  obtain ⟨N,hDim,hS,hNW,h0,hInt⟩ := hN
  refine ⟨a,b,hb,hpair,hW,hWP,hWdim,hWPdim,?_,N,hDim,?_,hNW,?_,?_⟩
  · rw [hreadp]
    exact hNW.mono_left hS
  · rw [hreadp]
    exact hS
  · rw [hread0]
    exact h0
  · rw [hread1,hreadp]
    exact hInt

end RectangularH3.X2


namespace RectangularH3.X2
open Matrix MvPolynomial Module LinearMap Submodule RectangularH3.Contact
open scoped BigOperators

variable {G J₀ J L : Type} [Fintype L] [Fintype G] [DecidableEq G] [DecidableEq J₀] [Fintype J₀]
variable {B Q T : G → Type}
  [∀u,Fintype (B u)] [∀u,Fintype (Q u)] [∀u,Fintype (T u)]
  [∀u,DecidableEq (B u)] [∀u,DecidableEq (Q u)] [∀u,DecidableEq (T u)]
variable {b r : ℕ}
local notation "F" => Site0203 B Q T

/-- Select the genuine anchored mass stripes on every original owner,
retain their exact (77) kernels, and supply these very banks to the
existing one-raw generic guard. The finite receiver witnesses all use the
single selected SY. -/
theorem x2_mass_one_raw_generic_guard2113
    (next out : G → G) (m : G → ℕ)
    (hmCard : ∀u,Fintype.card (F u)=m u)
    (hm : ∀u,m u ≤ b)
    (hPair : ∀u v : G,u ≠ v → b ≤ m u + m v)
    (hn : ∀u,u ≠ next u) (ho : ∀u,u ≠ out u) (hno : ∀u,next u ≠ out u)
    (hTriple : ∀u,m u + m (next u) + m (out u) ≤ 2*b)
    (speed : ∀u,F u → ℂ) (z : ∀u,F u → J₀ → ℂ)
    (single : G → ℕ)
    (hSingle : ∀u, single u ≤ m u + m (next u) - b)
    (hBudget : ∀u, 2*(m u + m (next u) - b) - single u ≤ Fintype.card (B u))
    (hStrictBasic : ∀u, m u + m (next u) - b < Fintype.card (B u))
    (hMarked : ∀u, m u + m (next u) - b - single u ≤ m u + m (out u) - b)
    (star : ∀u,Q u ⊕ T u)
    (g p : G) (hgp : g ≠ p) (eZ : J₀ ≃ (F g ⊕ F p) ⊕ J)
    (Y : L → (F g → ℂ) →ₗ[ℂ] (Fin b → ℂ))
    (hY : ∀ l,Function.Injective (Y l)) :
    let o := fun u => m u + m (out u) - b
    let d := fun u => m u + m (next u) - b
    let P := fun u => Fin (d u-single u) ⊕ Fin (single u)
    let s := x2InitialOwnerSlope1818 (B:=B) (Q:=Q) (T:=T)
    ∃ (a : ∀u,P u ↪ B u) (aNeg : ∀u,P u → B u),
    (∀u t, aNeg u t ∉ Set.range (a u)) ∧
    (∀u,Function.Injective (aNeg u ∘ Sum.inl : Fin (d u-single u) → B u)) ∧
    let w := fun u t => Sum.elim (massStripeW1352 (k:=ℂ) (a u) (aNeg u) t) (fun _ : Q u⊕T u => (0:ℂ))
    let W := fun u => Submodule.span ℂ (Set.range (w u))
    let WP := fun u => Submodule.span ℂ (Set.range (fun t : Fin (d u-single u) => w u (.inl t)))
    let S := fun u => (WP u).map (markedPhysicalDiagonal1352 (s u) (s u (.inr (star u))))
    let W₀ := fun u => (W u).map (markedPhysicalDiagonal1352 (s u) 0)
    let Wstar := fun u => (W u).map (markedPhysicalDiagonal1352 (s u) (s u (.inr (star u))))
    (∀u,finrank ℂ (W u) = d u) ∧
    (∀u,finrank ℂ (WP u) = d u-single u) ∧
    (∀u,∃ N : Submodule ℂ (F u→ℂ), finrank ℂ N=o u ∧ S u≤N ∧ Disjoint N (W u) ∧
      N⊓W₀ u=⊥ ∧ N⊓Wstar u=S u) ∧
    let A := fun u => Fin (finrank ℂ (W u))
    let D := fun u => Fin (finrank ℂ (WP u))
    let C := fun u => Fin (finrank ℂ (W u) - finrank ℂ (WP u))
    let OC := fun u => Fin (o u - Fintype.card (D u))
    let EC := fun u => Fin (m u - (Fintype.card (A u) + o u))
    let Own := fun u => cotypeOwnerRaw1352 (K:=ℂ) (m:=m) (b:=b) u
    let Next := fun u => Own (next u)
    let Out := fun u => Own (out u)
    let NB := fun (x : CotypeCoord1352 G b m → ℂ) u =>
      (cotypeUniversalIntersection1352 (Own u) (Next u)).map (eval x)
    let OB := fun (x : CotypeCoord1352 G b m → ℂ) u =>
      (cotypeUniversalIntersection1352 (Own u) (Out u)).map (eval x)
    let MB := fun (x : CotypeCoord1352 G b m → ℂ) u => (Own u).map (eval x)
    let Pnext := fun (x : CotypeCoord1352 G b m → ℂ) u => cotypeNeighborQuot1702 x (next u)
    let Raw := CotypeCoord1352 G b m ⊕ (Σu,CotypeOwnerSlot1444
      (B u) (Q u ⊕ T u) J₀ (A u) (D u) (OC u) (EC u) (C u)
      ((Fin b ↪ (Fin (m u) ⊕ Fin (m (next u)))) × (Fin (m u) ⊕ Fin (m (next u))))
      ((Fin b ↪ (Fin (m u) ⊕ Fin (m (out u)))) × (Fin (m u) ⊕ Fin (m (out u)))) (Fin (m u)))
    ∃ (e : ∀u,F u ≃ A u ⊕ (D u ⊕ OC u) ⊕ EC u)
      (SY : YTopSplit0203 ℂ B Q T g (Fin b) (Fin (b-m g))),
      Generic (cotypeNativeGuard1444 star e NB OB MB g p SY
        (cotypeOriginalThirdSplit1702 g p eZ) Pnext : (Raw → ℂ) → Prop) ∧
      ∀ l,Function.Bijective (frameTop0203 SY (Y l)) := by
  classical
  intro o d P s
  let _ : Infinite ℂ := Infinite.of_injective (fun n : ℕ => (n : ℂ)) Nat.cast_injective
  obtain ⟨hs,hz,_,_,_⟩ := x2_initial_owner_slope_guards1818 (B:=B) (Q:=Q) (T:=T) star
  have hBudgetPair (u : G) : d u + o u ≤ Fintype.card (F u) := by
    rw [hmCard]
    have h₁ := hPair u (next u) (hn u)
    have h₂ := hPair u (out u) (ho u)
    have h₃ := hTriple u
    dsimp [d,o]
    omega
  have hBank (u : G) := x2_native_mass_guard_banks_canonical2113
    (d u) (single u) (o u) (hSingle u) (hBudget u) (hStrictBasic u) (hBudgetPair u) (hMarked u)
    (s u) (star u) (hs u) (hz u)
  choose a aNeg hNeg hNegInj hBank using hBank
  let w := fun u t => Sum.elim (massStripeW1352 (k:=ℂ) (a u) (aNeg u) t) (fun _ : Q u⊕T u => (0:ℂ))
  let W := fun u => Submodule.span ℂ (Set.range (w u))
  let WP := fun u => Submodule.span ℂ (Set.range (fun t : Fin (d u-single u) => w u (.inl t)))
  have hcap (u : G) : finrank ℂ (WP u) ≤ o u := by
    calc
      finrank ℂ (WP u) = d u-single u := (hBank u).2.2.2.1
      _ ≤ o u := hMarked u
  refine ⟨a,aNeg,hNeg,hNegInj,fun u => (hBank u).2.2.1,fun u => (hBank u).2.2.2.1,
    fun u => (hBank u).2.2.2.2.2,?_⟩
  exact x2_original77_one_raw_generic_guard2033 next out m hmCard hm hPair hn ho hno hTriple
    speed z W WP (fun u => (hBank u).1) (fun u => (hBank u).2.1) star g p hgp eZ Y hY
    (fun u => (hBank u).2.2.2.2.1) (fun u => ((hBank u).2.2.1).symm) hcap

#print axioms x2_mass_one_raw_generic_guard2113
end RectangularH3.X2

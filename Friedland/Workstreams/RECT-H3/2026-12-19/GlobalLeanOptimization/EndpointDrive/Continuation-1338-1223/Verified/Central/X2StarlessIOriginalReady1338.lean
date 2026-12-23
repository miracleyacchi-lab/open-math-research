import X2ActualStarlessICollisionShortFullExitAllG1225
import X2StarlessICollisionIOriginalInput1225
import X2MarkedCollisionNextRecord1140
import X2MarkedCollisionJRecord1059
import X2StarlessIOriginalInput0711
import X2OriginalExtraRoster0615
import X2OriginalMarkedLedger0534
import X2MarkedOriginalRosterCounts0534
import X2H0Card0134
namespace RectangularH3.X2
open Matrix MvPolynomial TensorProduct LinearMap Module Submodule RectangularH3.X1 RectangularH3.EarlyTransport46
open scoped BigOperators
variable {a b R : ℕ} {B Q T : Fin a→Type} {IZ J₀ J : Type}
  [∀u,Fintype (B u)] [∀u,Fintype (Q u)] [∀u,Fintype (T u)]
  [∀u,DecidableEq (B u)] [∀u,DecidableEq (Q u)] [∀u,DecidableEq (T u)]
  [Fintype IZ] [Fintype J₀] [DecidableEq J₀] [Fintype J] [DecidableEq J]
local notation "F" => Site0203 B Q T
local notation "M" => balancedOwner100 a R
local notation "SL" => x2InitialOwnerSlope1818 (B:=B) (Q:=Q) (T:=T)
local notation "CR" => (Σ u : Fin a,Fin b × Fin (M u))
local notation "CN" => (fun (m n : ℕ) => ((Fin b ↪ (Fin m ⊕ Fin n)) × (Fin m ⊕ Fin n)))

private theorem starless_collision_budget1225 (b mi mg mn mt : ℕ)
    (h1 : b≤mi+mn) (h2 : b≤mg+mn) (h3 : b≤mg+mt)
    (h4 : mg+mn-b<b-mt) : mi+mn-b+(mg+mt-b)≤mi := by omega

theorem x2_starless_i_collision_original_ready1338
    (ha : 0<a) (G : Equiv.Perm (Fin a)) (idx : Fin 6→Fin a) (_hFirst : Function.Injective (idx ∘ Fin.castSucc : Fin 5→Fin a))
    (hCollision : idx 5=idx 0 ∨ idx 5=idx 1 ∨ idx 5=idx 2)
    (hijN : finRotate a (idx 0)=idx 1) (hjO : (G.trans (finRotate a)) (idx 0)=idx 3)
    (hiN : finRotate a (idx 1)=idx 2) (hiO : (G.trans (finRotate a)) (idx 1)=idx 4)
    (hgN : finRotate a (idx 3)=idx 4) (hgO : (G.trans (finRotate a)) (idx 3)=idx 5)
    (hGi : G (idx 1)=idx 3)
    [Subsingleton (T (idx 0))] [IsEmpty (T (idx 1))] (starJ : T (idx 0))
    (y : Fin a→ℕ) :
    let i := idx 1
    let j := idx 0
    let g := idx 3
    let next := finRotate a
    let out := G.trans next
    let d := fun u=>M u+M (next u)-b
    let o := fun u=>M u+M (out u)-b
    let q := fun u=>y u/d u
    let rem := fun u=>y u%d u
    let eps := fun u=>if rem u=0 then 0 else 1
    let r := fun u=>if rem u=0 then d u else rem u
    let pc := fun u=>M u-q u-eps u
    (∀u,2≤d u) → (∀u,d u<b-M (G u)) → (∀u,d u<b-M (out u)) →
    (∀u,b-M (G u)+3≤pc u) → (∀u,0<rem u→2*d u-rem u≤pc u) →
    (∀u,Fintype.card (B u)=pc u) → (∀u,Fintype.card (Q u)=q u) →
    (∀u,Fintype.card (T u)=eps u) → Fintype.card IZ=b-M g →
    pc i+eps i+q j+eps j≤Fintype.card J →
    let Phys := fun (Ui Ug : Submodule ℂ (Fin b→ℂ)) (P : (Fin b→ℂ)→ₗ[ℂ](IZ→ℂ)) =>
      MarkedShortPhysical0450 (J:=J) (d i) (r i) (d j) (r j) (o i)
        (M (idx 2)) (M (idx 4)) Ui Ug P (SL i) (SL j) 1 0 starJ
    ∃ (Ui Ug : Submodule ℂ (Fin b→ℂ)) (P : (Fin b→ℂ)→ₗ[ℂ](IZ→ℂ))
      (phys : Phys Ui Ug P) (t : Fin 5),
      finrank ℂ Ui=M i ∧ finrank ℂ Ug=M g ∧ P.ker=Ug ∧ idx 5=idx t.castSucc ∧
      (![phys.Jj.range,Ui,phys.Next,Ug,phys.Out] : Fin 5→Submodule ℂ (Fin b→ℂ)) t⊔Ug=⊤ ∧
      Disjoint (Ug⊓phys.Out) (Ug⊓(![phys.Jj.range,Ui,phys.Next,Ug,phys.Out] : Fin 5→Submodule ℂ (Fin b→ℂ)) t) := by
  classical
  let _ : Infinite ℂ := Infinite.of_injective (fun n : ℕ=>(n:ℂ)) Nat.cast_injective
  intro i j g next out d o q rem eps r pc hD hK hOut hBasic hMass hB hQ hT hIZ hShort Phys
  obtain ⟨_hM,hPair,_⟩ := x2_paper_floor_cotype2159 ha G hD hOut
  have hDims := x2_original_native_dims0450 ha G y hD hK hOut hBasic hMass
  have hR (u : Fin a) : r u≤d u := (hDims.1 u).1
  have hSites (u : Fin a) : Fintype.card (F u)=M u := by
    have hs := (hDims.1 u).2.2.2.2
    change pc u+q u+eps u=M u at hs
    simpa only [Site0203,Fintype.card_sum,hB,hQ,hT,Nat.add_assoc] using hs
  rcases hCollision with hc|hc|hc
  · obtain ⟨Ui,Ug,P,hUi,hUg,hPU,⟨phys⟩⟩ := x2_starless_i_original_input0711 ha G i j g hGi hijN hjO
      starJ y hD hK hOut hBasic hMass hB hQ hT hIZ hShort
    have phys' : Phys Ui Ug P := by
      dsimp [Phys]
      have hni : next i=idx 2 := hiN
      have hoi : out i=idx 4 := hiO
      rw [←hni,←hoi]; exact phys
    have hUiDim : finrank ℂ Ui=finrank ℂ (F i→ℂ) := by
      rw [hUi,Module.finrank_fintype_fun_eq_card,hSites]
    have hBud : o i+(finrank ℂ Ug+Fintype.card (F j)-finrank ℂ (Fin b→ℂ))≤finrank ℂ Ui := by
      rw [hUi,hUg,hSites j,Module.finrank_fintype_fun_eq_card,Fintype.card_fin]
      have hDo := hOut g
      change M (idx 3)+M (finRotate a (idx 3))-b < b-M ((G.trans (finRotate a)) (idx 3)) at hDo
      rw [hgN,hgO,hc] at hDo
      change M g+M (idx 4)-b < b-M j at hDo
      have h3 := hPair g (idx 4)
      have h1 := hPair i (idx 4)
      have h2 := hPair g j
      change M i+M (out i)-b+(M g+M j-b)≤M i
      rw [hiO]
      exact starless_collision_budget1225 b (M i) (M g) (M (idx 4)) (M j) h1 h3 h2 hDo
    obtain ⟨pn,_,_,_,_,_,_,_,_,hSep⟩ := x2_marked_collision_j_record1059
      (d i) (r i) (d j) (r j) (o i) (M (idx 2)) (M (idx 4)) Ui Ug P
      (SL i) (SL j) 1 0 starJ phys' hPU hUiDim hBud
    exact ⟨Ui,Ug,P,pn,0,hUi,hUg,hPU,hc,pn.hJjUg,hSep⟩
  · obtain ⟨Ui,Ug,P,hUi,hUg,hPU,hTop,phys,hSep⟩ := x2_starless_i_collision_i_original_input1225 ha G i j g hGi hijN hjO
      starJ y hD hK hOut hBasic hMass hB hQ hT hIZ hShort
    have hh : ∃ rec : MarkedShortPhysical0450 (J:=J) (d i) (r i) (d j) (r j) (o i)
        (M (next i)) (M (out i)) Ui Ug P (SL i) (SL j) 1 0 starJ,
        Disjoint (Ug⊓rec.Out) (Ug⊓Ui) := ⟨phys,hSep⟩
    have hn' : next i=idx 2 := hiN
    have ho' : out i=idx 4 := hiO
    rw [hn',ho'] at hh
    obtain ⟨phys',hSep'⟩ := hh
    exact ⟨Ui,Ug,P,phys',1,hUi,hUg,hPU,hc,hTop,hSep'⟩
  · obtain ⟨Ui,Ug,P,hUi,hUg,hPU,⟨phys⟩⟩ := x2_starless_i_original_input0711 ha G i j g hGi hijN hjO
      starJ y hD hK hOut hBasic hMass hB hQ hT hIZ hShort
    have phys' : Phys Ui Ug P := by
      dsimp [Phys]
      have hni : next i=idx 2 := hiN
      have hoi : out i=idx 4 := hiO
      rw [←hni,←hoi]; exact phys
    have hUiDim : finrank ℂ Ui=finrank ℂ (F i→ℂ) := by
      rw [hUi,Module.finrank_fintype_fun_eq_card,hSites]
    have hGap : finrank ℂ Ui≤finrank ℂ Ug+1 := by
      rw [hUi,hUg]
      have h1 := balanced_owner_bounds100 ha (R:=R) i
      have h2 := balanced_owner_bounds100 ha (R:=R) g
      omega
    have hsl : Function.Injective (SL i) := by
      intro l l' hl
      have he : (Fintype.equivFin (F i) l).val+1=(Fintype.equivFin (F i) l').val+1 :=
        Nat.cast_injective hl
      exact (Fintype.equivFin (F i)).injective (Fin.ext (Nat.add_right_cancel he))
    have hBpos : Nonempty (B i) := Fintype.card_pos_iff.mp (by rw [hB]; have := hBasic i; omega)
    have hDpos : 0<d i := by have :=hD i; omega
    have hBud : o i+(finrank ℂ Ug+M (idx 2)-finrank ℂ (Fin b→ℂ))≤finrank ℂ Ui := by
      rw [hUi,hUg,Module.finrank_fintype_fun_eq_card,Fintype.card_fin]
      have hDo := hOut g
      change M (idx 3)+M (finRotate a (idx 3))-b < b-M ((G.trans (finRotate a)) (idx 3)) at hDo
      rw [hgN,hgO,hc] at hDo
      change M g+M (idx 4)-b < b-M (idx 2) at hDo
      have h3 := hPair g (idx 4)
      have h1 := hPair i (idx 4)
      have h2 := hPair g (idx 2)
      change M i+M (out i)-b+(M g+M (idx 2)-b)≤M i
      rw [hiO]
      exact starless_collision_budget1225 b (M i) (M g) (M (idx 4)) (M (idx 2)) h1 h3 h2 hDo
    obtain ⟨pn,_,_,_,_,_,_,_,hTop,hSep⟩ := x2_marked_collision_next_record1140
      (d i) (r i) (d j) (r j) (o i) (M (idx 2)) (M (idx 4)) Ui Ug P
      (SL i) (SL j) 1 0 starJ phys' hPU hUiDim hGap hsl hDpos (hR i) hBpos hBud
    exact ⟨Ui,Ug,P,pn,2,hUi,hUg,hPU,hc,hTop,hSep⟩
#print axioms x2_starless_i_collision_original_ready1338
end RectangularH3.X2

import X2OriginalMarkedPhysical0534
import X2InitialOwnerSlopes1818
import X2PaperOriginalLabels2159
import X2PaperFloorRoster2159
namespace RectangularH3.X2
open RectangularH3.EarlyTransport46

private theorem native_cards_literal0534 (M d r o p q eps : ℕ)
    (hr : r≤d) (ho : d-r≤o) (hM : d+o≤M) (hs : p+q+eps=M) :
    p+(q+eps)=((d-r)+r)+(((d-r)+(o-(d-r)))+(M-(d+o))) := by omega

private theorem native_receiver_card_literal0534 (Mj Mg b : ℕ)
    (hMg : Mg≤b) (hPair : b≤Mj+Mg) :
    Mj+Mg-b+(b-Mg)=Mj := by omega

/-- The original site and intersection dimensions supply the literal
mixed owner frame counts. Both outside and next counts use the real
cyclic owner sizes; the complement cannot be an arbitrary plane. -/
theorem x2_original_native_dims0450 {a b R : ℕ} (ha : 0<a)
    (G : Equiv.Perm (Fin a)) (y : Fin a→ℕ) :
    let M:=balancedOwner100 a R
    let d:=fun u=>M u+M (finRotate a u)-b
    let out:=G.trans (finRotate a)
    let o:=fun u=>M u+M (out u)-b
    let q:=fun u=>y u/d u
    let rem:=fun u=>y u%d u
    let eps:=fun u=>if rem u=0 then 0 else 1
    let r:=fun u=>if rem u=0 then d u else rem u
    let p:=fun u=>M u-q u-eps u
    let ec:=fun u=>M u-(d u+o u)
    (∀u,2≤d u) → (∀u,d u<b-M (G u)) → (∀u,d u<b-M (out u)) →
    (∀u,b-M (G u)+3≤p u) → (∀u,0<rem u→2*d u-rem u≤p u) →
    (∀u,r u≤d u ∧ d u-r u≤o u ∧ d u+o u≤M u ∧ d u<p u ∧
      p u+q u+eps u=M u) ∧
    (∀u,Nonempty ((Fin (p u) ⊕ (Fin (q u) ⊕ Fin (eps u))) ≃
      (Fin (d u-r u) ⊕ Fin (r u)) ⊕
        (Fin (d u-r u) ⊕ Fin (o u-(d u-r u))) ⊕ Fin (ec u))) ∧
    (∀ j g, out j=g →
      d j-r j+(o j-(d j-r j))+(b-M g)=M j) := by
  intro M d out o q rem eps r p ec hD hK hOut hBasic hMass
  obtain ⟨hM,hPair,_⟩ := x2_paper_floor_cotype2159 ha G hD hOut
  have hL (u : Fin a) : r u≤d u ∧ d u-r u≤o u ∧ d u+o u≤M u ∧ d u<p u ∧
      p u+q u+eps u=M u := by
    obtain ⟨hSites,_,_,_,hr,_,hp,hSmall,hCap,_,_⟩ :=
      x2_paper_floor_marked_inputs2159 (y:=y u) ha u (G u)
      (hPair u (finRotate a u)) (hPair u (out u))
      (hD u) (hK u) (hOut u) (hBasic u) (hMass u)
    exact ⟨hr,hSmall,hCap,hp,hSites⟩
  refine ⟨hL,?_,?_⟩
  · intro u
    obtain ⟨hr,ho,hM',_,hs⟩ := hL u
    refine ⟨Fintype.equivOfCardEq ?_⟩
    simpa only [Fintype.card_sum,Fintype.card_fin,ec] using native_cards_literal0534 (M u) (d u) (r u) (o u) (p u) (q u) (eps u) hr ho hM' hs
  · intro j g hj
    obtain ⟨hr,ho,_,_,_⟩ := hL j
    have h : o j=M j+M g-b := by
      change M j+M (out j)-b=_
      rw [hj]
    calc
      _=o j+(b-M g) := congrArg (·+(b-M g)) (Nat.add_sub_of_le ho)
      _=M j := by rw [h];exact native_receiver_card_literal0534 (M j) (M g) b (hM g) (hPair j g)

#print axioms x2_original_native_dims0450
end RectangularH3.X2

namespace RectangularH3.X2
open LinearMap Module Submodule RectangularH3.EarlyTransport46
variable {a b R : ℕ} {B Q T : Fin a→Type} {IZ J : Type}
  [∀u,Fintype (B u)] [∀u,Fintype (Q u)] [∀u,Fintype (T u)]
  [∀u,DecidableEq (B u)] [∀u,DecidableEq (Q u)] [∀u,DecidableEq (T u)]
  [Fintype IZ] [Fintype J] [DecidableEq J]
local notation "F" => Site0203 B Q T
local notation "SL" => x2InitialOwnerSlope1818 (B:=B) (Q:=Q) (T:=T)

/-- The true shorter room in the actual constructor is p_i+e_i plus
all secondary extra sites. In particular the paper branch K=d_i+1
and its unweakened inequality (75) imply this literal short-room gate. -/
theorem x2_short_room_equal_quotient0534 (d p q e qj ej ell K : ℕ)
    (hp : 0<p) (hK : K=d+1)
    (h75 : (p+q+e)*(d+1)≤K*(ell-(qj+ej))) :
    p+e+qj+ej≤ell := by
  have hMul : (d+1)*(p+q+e)≤(d+1)*(ell-(qj+ej)) := by
    rw [hK] at h75
    simpa only [Nat.mul_comm] using h75
  have hRoom := Nat.le_of_mul_le_mul_left hMul (by omega : 0<d+1)
  omega

/-- Actual native marked short input from the original integer ledger
and its literal label counts. No arbitrary geometric plane, quotient,
physical record, or rank witness appears as an input. -/
theorem x2_marked_short_original_input0534
    (ha : 0<a) (G : Equiv.Perm (Fin a)) (i j g : Fin a)
    (hGi : G i=g) (hjN : finRotate a j=i) (hjO : (G.trans (finRotate a)) j=g)
    [Subsingleton (T j)] (starI : T i) (starJ : T j)
    (y : Fin a→ℕ) :
    let M:=balancedOwner100 a R
    let d:=fun u=>M u+M (finRotate a u)-b
    let out:=G.trans (finRotate a)
    let o:=fun u=>M u+M (out u)-b
    let q:=fun u=>y u/d u
    let rem:=fun u=>y u%d u
    let eps:=fun u=>if rem u=0 then 0 else 1
    let r:=fun u=>if rem u=0 then d u else rem u
    let p:=fun u=>M u-q u-eps u
    (∀u,2≤d u) → (∀u,d u<b-M (G u)) → (∀u,d u<b-M (out u)) →
    (∀u,b-M (G u)+3≤p u) → (∀u,0<rem u→2*d u-rem u≤p u) →
    (∀u,Fintype.card (B u)=p u) → (∀u,Fintype.card (Q u)=q u) →
    (∀u,Fintype.card (T u)=eps u) →
    Fintype.card IZ=b-M g →
    p i+eps i+q j+eps j≤Fintype.card J →
    ∃ (Ui Ug : Submodule ℂ (Fin b→ℂ)) (P : (Fin b→ℂ)→ₗ[ℂ](IZ→ℂ)),
      finrank ℂ Ui=M i ∧ finrank ℂ Ug=M g ∧ P.ker=Ug ∧
      Nonempty (MarkedShortPhysical0450 (J:=J) (d i) (r i) (d j) (r j) (o i)
        (M (finRotate a i)) (M (out i)) Ui Ug P (SL i) (SL j)
        (SL i (.inr (.inr starI))) 0 starJ) := by
  classical
  let _ : Infinite ℂ := Infinite.of_injective (fun n : ℕ=>(n:ℂ)) Nat.cast_injective
  intro M d out o q rem eps r p hD hK hOut hBasic hMass hB hQ hT hIZ hShort
  obtain ⟨hM,hPair,_⟩ := x2_paper_floor_cotype2159 ha G hD hOut
  have hDims := x2_original_native_dims0450 ha G y hD hK hOut hBasic hMass
  have hSites (u : Fin a) : Fintype.card (F u)=M u := by
    have hs := (hDims.1 u).2.2.2.2
    change p u+q u+eps u=M u at hs
    simpa only [Site0203,Fintype.card_sum,hB,hQ,hT,Nat.add_assoc] using hs
  let sl := SL
  have hs (u : Fin a) : Function.Injective (sl u) := by
    intro l l' hl
    have he : (Fintype.equivFin (F u) l).val+1=(Fintype.equivFin (F u) l').val+1 :=
      Nat.cast_injective hl
    exact (Fintype.equivFin (F u)).injective (Fin.ext (Nat.add_right_cancel he))
  have hz (u : Fin a) (l : F u) : sl u l≠0 := by
    intro h
    have he : (Fintype.equivFin (F u) l).val+1=0 :=
      Nat.cast_injective (R:=ℂ) (h.trans Nat.cast_zero.symm)
    omega
  have hBudget := x2_actual_marked_short_budget0450 ha G i j g hGi hjN hjO y hD hK hOut hBasic hMass
  have hBsum : Fintype.card (B i)+Fintype.card (T i)+Fintype.card (Q j⊕T j)≤Fintype.card J := by
    simpa only [Fintype.card_sum,hB,hQ,hT,Nat.add_assoc] using hShort
  refine x2_original_marked_physical0534 (d i) (r i) (d j) (r j) (o i)
    (M i) (M j) (M g) (p i) (p j) (b-M g) (M (finRotate a i)) (M (out i)) b hBudget
    (hB i) (hB j) (hSites i) (hSites j) hIZ
    (by simp only [Module.finrank_fintype_fun_eq_card,Fintype.card_fin])
    (Nat.add_sub_of_le (hM g)) (Nat.sub_le_iff_le_add.mpr (hPair i g)) (hM i)
    (sl i) (sl i (.inr (.inr starI))) 0 (sl j) starJ
    (hs i) (hs j) (fun l=>hz i _) (Ne.symm (hz i _))
    (fun l=>hz j _) (Ne.symm (hz j _)) hBsum

#print axioms x2_short_room_equal_quotient0534
#print axioms x2_marked_short_original_input0534
end RectangularH3.X2

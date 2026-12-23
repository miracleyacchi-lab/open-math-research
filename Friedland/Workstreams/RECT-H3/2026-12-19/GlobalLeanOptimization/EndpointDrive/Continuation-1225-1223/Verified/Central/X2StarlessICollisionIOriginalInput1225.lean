import X2MarkedCollisionIOriginalInput1140
import X2OriginalMarkedLedger0534

namespace RectangularH3.X2
open LinearMap Module Submodule RectangularH3.EarlyTransport46
variable {a b R : ℕ} {B Q T : Fin a→Type} {IZ J : Type}
  [∀u,Fintype (B u)] [∀u,Fintype (Q u)] [∀u,Fintype (T u)]
  [∀u,DecidableEq (B u)] [∀u,DecidableEq (Q u)] [∀u,DecidableEq (T u)]
  [Fintype IZ] [Fintype J] [DecidableEq J]
local notation "F" => Site0203 B Q T
local notation "SL" => x2InitialOwnerSlope1818 (B:=B) (Q:=Q) (T:=T)

/-- Actual native marked short input from the original integer ledger
and its literal label counts. No arbitrary geometric plane, quotient,
physical record, or rank witness appears as an input. -/
theorem x2_starless_i_collision_i_original_input1225
    (ha : 0<a) (G : Equiv.Perm (Fin a)) (i j g : Fin a)
    (hGi : G i=g) (hjN : finRotate a j=i) (hjO : (G.trans (finRotate a)) j=g)
    [Subsingleton (T j)] [IsEmpty (T i)] (starJ : T j)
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
      finrank ℂ Ui=M i ∧ finrank ℂ Ug=M g ∧ P.ker=Ug ∧ Ui⊔Ug=⊤ ∧
      ∃ phys : MarkedShortPhysical0450 (J:=J) (d i) (r i) (d j) (r j) (o i)
        (M (finRotate a i)) (M (out i)) Ui Ug P (SL i) (SL j)
        1 0 starJ, Disjoint (Ug⊓phys.Out) (Ug⊓Ui) := by
  classical
  let _ : Infinite ℂ := Infinite.of_injective (fun n : ℕ=>(n:ℂ)) Nat.cast_injective
  intro M d out o q rem eps r p hD hK hOut hBasic hMass hB hQ hT hIZ hShort
  obtain ⟨hM,hPair,_⟩ := x2_paper_floor_cotype2159 ha G hD hOut
  have hSites (u : Fin a) : Fintype.card (F u)=M u := by
    have hp := (x2_paper_floor_marked_inputs2159 (y:=y u) ha u (G u)
      (hPair u (finRotate a u)) (hPair u (out u))
      (hD u) (hK u) (hOut u) (hBasic u) (hMass u)).1
    change p u+q u+eps u=M u at hp
    simpa only [Site0203,Fintype.card_sum,hB,hQ,hT,Nat.add_assoc] using hp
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
  have hmK : o i≤b-M g := by
    have h1 := balanced_owner_bounds100 ha (R:=R) (finRotate a i)
    have h2 := balanced_owner_bounds100 ha (R:=R) (out i)
    change R/a≤M (finRotate a i) ∧ M (finRotate a i)≤R/a+1 at h1
    change R/a≤M (out i) ∧ M (out i)≤R/a+1 at h2
    have h3 := hK i
    change M i+M (finRotate a i)-b < b-M (G i) at h3
    rw [hGi] at h3
    change M i+M (out i)-b≤b-M g
    omega
  refine x2_original_marked_collision_i_physical1140 (d i) (r i) (d j) (r j) (o i)
    (M i) (M j) (M g) (p i) (p j) (b-M g) (M (finRotate a i)) (M (out i)) b hBudget hmK
    (hB i) (hB j) (hSites i) (hSites j) hIZ
    (by simp only [Module.finrank_fintype_fun_eq_card,Fintype.card_fin])
    (Nat.add_sub_of_le (hM g)) (Nat.sub_le_iff_le_add.mpr (hPair i g)) (hM i)
    (sl i) 1 0 (sl j) starJ
    (hs i) (hs j) (fun l=>hz i _) (by norm_num)
    (fun l=>hz j _) (Ne.symm (hz j _)) hBsum

#print axioms x2_starless_i_collision_i_original_input1225
end RectangularH3.X2

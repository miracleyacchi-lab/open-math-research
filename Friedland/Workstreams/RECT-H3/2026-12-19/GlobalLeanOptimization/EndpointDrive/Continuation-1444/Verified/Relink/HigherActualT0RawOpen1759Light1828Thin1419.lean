import HigherActualRetainedEval1759Thin1352
import HigherOriginalCoreFromRetained1732Relink1328
import HigherActualCoreFibreRawGS1732Thin1419
import HigherActualScalarOwnerRename1759
import HigherActualOriginalSlots1759Light1828Relink1328
import HigherRetainedSchubertReach1139

namespace RectangularH3.LowDeficit
open Matrix MvPolynomial Module RectangularH3.SharedSpine RectangularH3.SharedSpine.Literal

/-- The genuine HIGHER §3 roster hits the physical raw Schubert open.
All retained private ranks, original marked core, original scalar
capacity slots, normal frame readback and the eventual raw GS/GD belong
to one roster. No prescribed rank or nonzero fibre is left over. -/
theorem higher_actual_t0_raw_open1759
    {Z : Type} {a b r k B E f n : ℕ}
    (hka : k = 3+n) (hbB : k+B=b)
    (hCoreA : 3+2*n < a) (hkT : k ≤ B/3)
    (hCap : (a-1)*k ≤ (a-(3+2*n))*(B/3))
    (hE2 : 2*B ≤ E) (hE3 : E ≤ 3*B)
    (hDim : r+E = a*b) (hEF : (a-1)+(b-1)+f = E)
    (hRoom : 2*k+E < 2*((a-1)+(b-1)))
    (ha : 2 ≤ a) (hb : 2 ≤ b) (pa : Fin a) (pb : Fin b)
    (vars : ((Fin r × Fin a) ⊕ (Fin r × Fin b)) ↪ Z)
    (Q : MvPolynomial (Fin k × Fin E × Fin f) ℂ)
    (hQ : Q ≠ 0) :
    Nonempty (HigherActualRawGS1732 pa pb vars Q) := by
  classical
  let I := higherOwnerRows (Bool ⊕ Unit) n
  let H := HigherMarkedOwners1732 n
  let S := Fin (a-(3+2*n))
  let er : Fin k ≃ H := Fintype.equivOfCardEq (by simp [H,HigherMarkedOwners1732,hka])
  let mark : Fin k ↪ I := er.toEmbedding.trans (higherActualOriginalMarks1732 n)
  let bm : Fin k ↪ I ⊕ S :=
    mark.trans ⟨Sum.inl,Sum.inl_injective⟩
  let J := ((Set.range bm)ᶜ : Set (I ⊕ S))
  let : Fintype J := Fintype.ofFinite J
  let em : Fin k ≃ Set.range bm := Equiv.ofInjective bm bm.injective
  let ex0 : Fin k ⊕ J ≃ I ⊕ S :=
    (Equiv.sumCongr em (Equiv.refl J)).trans (Equiv.Set.sumCompl (Set.range bm))
  have hx (i : Fin k) : ex0 (.inl i) = .inl (mark i) := rfl
  have hcard : Fintype.card (I ⊕ S) = a := by
    simp only [Fintype.card_sum,I,S,Fintype.card_fin,higher_owner_rows_card1732]
    omega
  let ex : Fin k ⊕ J ≃ Fin a :=
    ex0.trans (Fintype.equivOfCardEq (hcard.trans (Fintype.card_fin a).symm))
  let ey : Fin k ⊕ Fin B ≃ Fin b :=
    Fintype.equivOfCardEq (by simp [hbB])
  have hJ : k + Fintype.card J = a := by
    simpa only [Fintype.card_sum,Fintype.card_fin] using Fintype.card_congr ex
  let d : Fin (E-2*B) ↪ Fin B :=
    ⟨Fin.castLE (by omega),Fin.castLE_injective _⟩
  let ee : Fin E ≃ Fin B ⊕ (Fin B ⊕ Fin (E-2*B)) :=
    Fintype.equivOfCardEq (by simp only [Fintype.card_fin,Fintype.card_sum]; omega)
  obtain ⟨P,hP,hRead⟩ := higher_retained_schubert_reach1139
    (H:=Fin k) (I:=J) (J:=Fin B) (E:=E) (f:=f) (L:=(a-1)+(b-1)) hEF
    (by simp only [Fintype.card_fin]; omega)
    (by simp only [Fintype.card_fin]; omega) Q hQ
  let erP : HigherCellAtom (Fin k) J (Fin B) E ≃ HigherCellAtom H J (Fin B) E :=
    higherRetainedOwnerRename1759 er
  let P0 := rename erP P
  have hP0 : P0 ≠ 0 := by
    exact fun hz => hP ((rename_injective _ erP.injective)
      (hz.trans (map_zero (rename erP)).symm))
  obtain ⟨T,hT,hI,hLR,hLF,hRF,hFull⟩ := higher_actual_retained_eval1759 ee d P0 hP0
  obtain ⟨F,own,R0,g0,hOnto,hLead,hR0,hFibre0,K,core,hCore⟩ :=
    higher_original_core_from_retained1732 T P0 hT hI hLR hLF hRF hFull
  let X (i : H) (j : Fin B) (t : Fin E) :=
    F (higherActualOriginalMarks1732 n i) (g0 i (Pi.single j 1)) t
  obtain ⟨hR,hFibre⟩ := higher_actual_owner_fibre_read1759 er.symm X P0 R0 hR0 (by
    intro s
    rw [hFibre0 s]
    apply congrArg (fun v => eval v P0)
    funext q
    rcases q with ⟨(⟨i,j⟩|v),t⟩ <;> rfl)
  let R := rename (higherScalarOwnerRename1759 er.symm) R0
  have hPback : rename (higherRetainedOwnerRename1759 er.symm) P0 = P := by
    unfold P0
    rw [rename_rename]
    rw [show higherRetainedOwnerRename1759 (I:=J) (J:=Fin B) (E:=E) er.symm ∘ erP = id
      from higherRetainedOwnerRename_symm1759 er,rename_id_apply]
  dsimp only at hFibre
  rw [hPback] at hFibre
  obtain ⟨m,base,sy,scalar,slot,hM,hB⟩ :=
    higher_actual_original_slots1759 (B:=B) hka (Nat.le_of_lt hCoreA) hkT hCap (le_refl (B/3))
  have hn : 0 < a-(3+2*n) := Nat.sub_pos_of_lt hCoreA
  have hk : 0 < k := by omega
  let g (i : Fin k) := g0 (er i)
  have hFibre' : ∀ s, eval s R = eval (fun (q,t) => match q with
      | .inl (i,j) => F (mark i) (g i (Pi.single j 1)) t
      | .inr v => s (v,t)) P := by
    intro s
    rw [hFibre s]
    apply congrArg (fun z => eval z P)
    funext w
    rcases w with ⟨(⟨i,j⟩|v),t⟩
    · simp [X,mark,g]
    · rfl
  have consume := @higher_actual_core_fibre_raw_GS1732 I J K
    (inferInstance : Fintype I) (inferInstance : DecidableEq I) Z
    (a-(3+2*n)) k B E a b r f hn m F own core hCore hOnto
  have slots := consume base sy scalar mark ex0 hx hM hB slot hLead
  refine slots ex ey hDim hEF ha hb hk pa pb vars Q P hRead g R hR ?_
  intro s
  rw [hFibre' s]
  apply congrArg (fun v => eval v P)
  funext q
  rcases q with ⟨(⟨i,j⟩|v),t⟩ <;> rfl

#print axioms higher_actual_t0_raw_open1759
end RectangularH3.LowDeficit

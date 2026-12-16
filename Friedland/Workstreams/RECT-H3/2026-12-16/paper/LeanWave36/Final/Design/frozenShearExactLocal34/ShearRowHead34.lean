import ShearRow34
import ShearPatch32
namespace RectangularH3.ShortPencil.Steiner.Directed.Shear
open ModTwo
noncomputable section
variable {n d f u m : ℕ}

theorem assign_reserved (E : (Fin u × Fin 3 ⊕ Fin m) ≃ Option (Fin d)) (hm : m≤2) :
    ∃ r : Option (Fin d) → Fin (ModTwo.t n),
      r none=part n 4 ∧ (∀ i, fixed n≠r i) ∧
        (∀ k, Function.Injective (fun i => r (E (.inl (k,i))))) ∧
        Function.Injective (fun i => r (E (.inr i))) := by
  let C : (Fin u × Fin 3 ⊕ Fin m) → Fin 3 := Sum.elim Prod.snd (Fin.castLE (by omega))
  let A := Equiv.swap (C (E.symm none)) (0:Fin 3)
  let r := fun i => target n (A (C (E.symm i)))
  refine ⟨r,?_,fun _ => target_ne n _,?_,?_⟩
  · unfold r A
    rw [Equiv.swap_apply_left]
    rfl
  · intro k i j h
    have H := A.injective ((target n).injective h)
    simpa only [Equiv.symm_apply_apply,C,Sum.elim_inl] using H
  intro i j h
  have H := A.injective ((target n).injective h)
  simp only [Equiv.symm_apply_apply,C,Sum.elim_inr] at H
  exact Fin.ext (congrArg (fun x : Fin 3 => x.val) H)

theorem row_head (ho : 1≤(d+1)%3) :
    ∃ (P : Profile (ModTwo.t n) d f ((d+1)%3)) (k : ℕ),
      3*k+2*((d+1)%3)=(ModTwo.t n-1)*(ModTwo.t n+2*d) ∧ Pack k (P.Prepared (fixed n)) := by
  let u := (d+1)/3
  let m := (d+1)%3
  let E : (Fin u × Fin 3 ⊕ Fin m) ≃ Option (Fin d) := Fintype.equivOfCardEq (by
    simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_option,Fintype.card_sum]
    unfold u m;omega)
  have hm : m≤2 := by unfold m;omega
  obtain ⟨r,h0,hr,hj,hl⟩ := assign_reserved (n:=n) E hm
  let a := fixed n
  let t : Fin m ↪ Fin (ModTwo.t n) := ⟨fun i => r (E (.inr i)),hl⟩
  let v (i : Fin m) := due n (E (.inr i))
  obtain ⟨w,hw⟩ := shadow_pair t ho hm
  have ne (i : Option (Fin d)) (b) : Sum.inl (r i)≠due n i b := by
    cases i with
    | some p => intro e;cases e
    | none =>
      rw [h0]
      cases b <;> simp [due,part,(node n).injective.eq_iff]
  obtain ⟨k,hk,A⟩ := partial_head (d:=d) (f:=f) a
  have prep := fun p : Fin d => except_pair (f:=f) (m:=n+1) a (r (some p)) (hr (some p))
    (by unfold ModTwo.t;omega) p
  have B := Pack.each prep
  rw [Fintype.card_fin] at B
  let z (k : Fin u) : Fin 3 ↪ Fin (ModTwo.t n) := ⟨fun i => r (E (.inl (k,i))),hj k⟩
  let V (k : Fin u) (i : Fin 3) := due n (E (.inl (k,i)))
  have plan := fun k : Fin u => settle (f:=f) a (z k) (V k) (fun i b => ne (E (.inl (k,i))) b)
  have C := Pack.each plan
  rw [Fintype.card_fin] at C
  refine ⟨rowProfile t v w hw,k+d*((n+1)*2)+u*2,?_,((A.zip B).zip C).map ?_⟩
  · have hu : 3*u+(d+1)%3=d+1 := by unfold u;omega
    have ms : ModTwo.t n-1=3*(n+1)+1 := by unfold ModTwo.t;omega
    apply Nat.add_right_cancel (m:=2)
    calc
      _ = (3*k+2)+6*d*(n+1)+(3*u+(d+1)%3)*2 := by ring
      _ = _ := by rw [hk,hu,ms];ring
  rintro S ⟨⟨old,cr⟩,paid⟩ H
  have CO (i j) (h : i≠r j) : DebtPaid S i (due n j) := by
    cases j with
    | none =>
      intro b
      apply old H
      intro hb
      exact h (hb.1.trans h0.symm)
    | some p =>
      exact cr p H i h
  have recover (i) (D : ∀ j, i=r j → DebtPaid S i (due n j)) :
      ∀ j w, cell (.inl i) (y j) w ∈ S := by
    rintro (j|⟨p,b⟩)
    · by_cases hu : Unpaid i j
      · obtain ⟨hi,hj⟩ := hu
        have dn := D none (hi.trans h0.symm)
        rcases hj with rfl|rfl
        · exact dn false
        · exact dn true
      exact old H i j hu
    · by_cases he : i=r (some p)
      · exact D (some p) he b
      exact cr p H i he b
  have whole (k i) : DebtPaid S (z k i) (V k i) :=
    paid k H (fun l u e => CO _ _ ((hj k).ne e)) i
  refine row_prepared (r:=t) (v:=v) (hz:=hw) H (fun i => ne (E (.inr i))) ?_ ?_ H
  · intro i h
    apply recover
    intro j e
    obtain ⟨⟨k,l⟩|k,rfl⟩ := E.surjective j
    · rw [e];exact whole k l
    · obtain ⟨b,g⟩ := hw k
      exact (h b (e.trans g.symm)).elim
  · intro tail _
    apply extend_head H
    intro i
    apply recover
    intro j e
    rw [e]
    obtain ⟨⟨k,l⟩|k,rfl⟩ := E.surjective j
    · exact whole k l
    · exact tail k

#print axioms assign_reserved
#print axioms row_head
end
end RectangularH3.ShortPencil.Steiner.Directed.Shear

import ShearRound33
import ShearRem33
import ShearTwo32

namespace RectangularH3.ShortPencil.Steiner.Directed.Shear
noncomputable section
open ModTwo
variable {n d f : ℕ}

theorem rem_patched :
    ∃ k, 3*k=(ModTwo.t n-1)*(ModTwo.t n+2*d)+(d+1)%3 ∧
      Pack k (FullHead (d:=d) (f:=f) (fixed n)) := by
  let u := (d+1)/3
  let m := (d+1)%3
  let E : (Fin u × Fin 3 ⊕ Fin m) ≃ Option (Fin d) := Fintype.equivOfCardEq (by
    simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_option,Fintype.card_sum]
    unfold u m;omega)
  obtain ⟨r,h0,hr,hj⟩ := rem_reserved (n:=n) E
  let a := fixed n
  obtain ⟨k,hk,A⟩ := partial_head (d:=d) (f:=f) a
  have prep := fun p : Fin d => except_pair (f:=f) (m:=n+1) a (r (some p)) (hr (some p))
    (by unfold ModTwo.t;omega) p
  have B := Pack.each prep
  rw [Fintype.card_fin] at B
  have C := rem_pay (f:=f) h0 a E hj
  refine ⟨k+d*((n+1)*2)+(u*2+m),?_,((A.zip B).zip C).map ?_⟩
  · have hu : 3*u+m=d+1 := by unfold u m;omega
    have ms : ModTwo.t n-1=3*(n+1)+1 := by unfold ModTwo.t;omega
    suffices eq : 3*(k+d*((n+1)*2)+(u*2+m))+2=(ModTwo.t n-1)*(ModTwo.t n+2*d)+m+2 from
      Nat.add_right_cancel eq
    calc
      _ = (3*k+2)+6*d*(n+1)+(3*u+m)*2+m := by ring
      _ = _ := by rw [hk,hu,ms];ring
  rintro S ⟨⟨old,cross⟩,owed⟩ H
  have CO (i j) (ne : r i≠r j) : DebtPaid S (r i) (due n j) := by
    cases j with
    | none =>
      intro b
      apply old H
      intro hb
      exact ne (hb.1.trans h0.symm)
    | some p =>
      exact cross p H (r i) ne
  have done := owed H CO
  apply extend_head H
  rintro i (j|⟨p,b⟩)
  · by_cases hu : Unpaid i j
    · obtain ⟨hi,hj⟩ := hu
      have hz : i=r none := hi.trans h0.symm
      rw [hz]
      rcases hj with rfl|rfl
      · exact done none false
      · exact done none true
    exact old H i j hu
  · by_cases he : i=r (some p)
    · rw [he]; exact done (some p) b
    exact cross p H i he b

theorem rounded_head {s : ℕ} (hs : 3≤s) :
    ∃ (a : Fin s) (k : ℕ), 3*k≤(s-1)*(s+2*d)+2 ∧ Pack k (FullHead (d:=d) (f:=f) a) := by
  by_cases h0 : s%3=0
  · obtain ⟨a,l,hl,H⟩ := rem_cross (d:=d) (f:=f) hs h0
    obtain ⟨k,hk,K⟩ := ordinary (d:=d) (f:=f) a hs (by omega)
    refine ⟨a,k+l,?_,(K.zip H).map ?_⟩
    · rw [Nat.mul_add,hk,hl]
      calc
        _ = (s-1)*(s+2*d)+(2*d)%3 := by ring
        _ ≤ _ := by omega
    · rintro S ⟨L,R⟩ own
      apply extend_head own
      rintro i (j|⟨p,b⟩)
      · exact L own i j
      · exact R own i p b
  by_cases h2 : s%3=2
  · obtain ⟨u,rfl⟩ : ∃ u, s=ModTwo.t u := ⟨(s-5)/3,by unfold ModTwo.t;omega⟩
    obtain ⟨k,hk,H⟩ := rem_patched (d:=d) (f:=f) (n:=u)
    exact ⟨_,k,by omega,H⟩
  obtain ⟨a,k,hk,H⟩ := combined (d:=d) (f:=f) hs h2 (by omega)
  exact ⟨a,k,by omega,H⟩

#print axioms rem_patched
#print axioms rounded_head
end
end RectangularH3.ShortPencil.Steiner.Directed.Shear

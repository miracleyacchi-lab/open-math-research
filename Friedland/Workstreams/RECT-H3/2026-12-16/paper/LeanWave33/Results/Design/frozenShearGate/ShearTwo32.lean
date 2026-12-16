import ShearPatch32
import ShearAssemble32

namespace RectangularH3.ShortPencil.Steiner.Directed.Shear
noncomputable section
open ModTwo
variable {n d f : ℕ}

theorem reserved {u : ℕ} (E : (Fin u × Fin 3) ≃ Option (Fin d)) :
    ∃ r : Option (Fin d) → Fin (ModTwo.t n),
      r none=part n 4 ∧ (∀ i, fixed n≠r i) ∧
        ∀ k, Function.Injective (fun i => r (E (k,i))) := by
  let A := Equiv.swap (E.symm none).2 (0:Fin 3)
  let r := fun i => target n (A (E.symm i).2)
  refine ⟨r,?_,fun _ => target_ne n _,?_⟩
  · unfold r A
    rw [Equiv.swap_apply_left]
    rfl
  intro k i j h
  have H := A.injective ((target n).injective h)
  simpa only [Equiv.symm_apply_apply] using H

theorem patched (hd : d%3=2) :
    ∃ k, 3*k=(ModTwo.t n-1)*(ModTwo.t n+2*d) ∧
      Pack k (FullHead (d:=d) (f:=f) (fixed n)) := by
  let u := (d+1)/3
  let E : (Fin u × Fin 3) ≃ Option (Fin d) := Fintype.equivOfCardEq (by
    simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_option];unfold u;omega)
  obtain ⟨r,h0,hr,hj⟩ := reserved (n:=n) E
  let a := fixed n
  obtain ⟨k,hk,A⟩ := partial_head (d:=d) (f:=f) a
  have prep := fun p : Fin d => except_pair (f:=f) (m:=n+1) a (r (some p)) (hr (some p))
    (by unfold ModTwo.t;omega) p
  have B := Pack.each prep
  rw [Fintype.card_fin] at B
  have C := pay_all (f:=f) h0 a E hj
  refine ⟨k+d*((n+1)*2)+u*2,?_,((A.zip B).zip C).map ?_⟩
  · have hu : 3*u=d+1 := by unfold u;omega
    have m : ModTwo.t n-1=3*(n+1)+1 := by unfold ModTwo.t;omega
    suffices eq : 3*(k+d*((n+1)*2)+u*2)+2=(ModTwo.t n-1)*(ModTwo.t n+2*d)+2 from Nat.add_right_cancel eq
    calc
      _ = (3*k+2)+6*d*(n+1)+3*u*2 := by ring
      _ = _ := by rw [hk,hu,m];ring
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

theorem complete_local {a b r s : ℕ} (hs : 3≤s) (hd : d≤s)
    (ht : (s+2*d)%3=0) (ha : a=s+d) (hb : s+2*d≤b)
    (hcost : 3*(a*b)≤3*r+(s+2*d)*L a b)
    (q : Owner s d ↪ Fin r) :
    ∃ p : Hetero.Var (Fin a) (Fin b) r → ℂ,
      Function.Surjective ((Hetero.matrix q dir).map (MvPolynomial.eval p)).mulVec := by
  by_cases h2 : s%3=2
  · obtain ⟨n,rfl⟩ : ∃ n, s=ModTwo.t n := ⟨(s-5)/3,by unfold ModTwo.t;omega⟩
    let u := (ModTwo.t n-d)/3
    let f := b-(ModTwo.t n+2*d)
    obtain ⟨k,hk,head⟩ := patched (n:=n) (f:=f) (by omega : d%3=2)
    exact local_of_head (fixed n) ha (by unfold f;omega : b=ModTwo.t n+2*d+f)
      (by unfold u;omega : ModTwo.t n=d+3*u) hk head hcost q
  exact actual_local hs h2 hd ht ha hb hcost q

#print axioms patched
#print axioms complete_local
end
end RectangularH3.ShortPencil.Steiner.Directed.Shear

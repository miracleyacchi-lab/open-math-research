import ManyGraph
import GraphConditionsG59
import HardFromGraphG59

namespace RectangularH3.ShortEdges.Many
open G59
noncomputable section
variable {a k ell r : ℕ}

/-- Convert the inter-part pairing and low cycle into all concrete
incidence data. Counts, isolation and nonincidence use the same edges. -/
theorem actual_many_graph (ha : 4≤a) (hk : 4≤k) (hell : 2≤ell)
    (h2 : 2*ell≤a) (hd : 2*r=a*k+(a-ell)) :
    ∃ e : Fin r → Bool → Fin a, ∃ R : Fin r → Option (Fin a),
      ∃ high : Fin a → Bool, (∀ t, e t false ≠ e t true) ∧
      (∀ i, Fintype.card (Inc r e i)=if high i then k+1 else k) ∧
      (∀ l, high l=false → Nonempty (GraphPair e R high l)) := by
  classical
  have hl : ell≤r := by
    have he := Nat.mul_le_mul_left a hk
    omega
  have hkp : 0<k := by omega
  obtain ⟨f,hf⟩ := reserve_many_pairing ha hk h2 hd
  let f' : (Fin (r-ell) ⊕ Fin (r-ell)) ≃ PSlot ell (a-2*ell) k := f
  let V := verticesEquiv h2
  let p := edgesEquiv hl
  let F := slotsEquiv hkp h2 hl hd f'
  let e := backLabels p V F
  let R : Fin r → Option (Fin a) :=
    fun t => (p t).elim (fun _ => none) (fun i => some (V.symm (lo i)))
  let high : Fin a → Bool := fun v => (V v).elim (fun _ => false) (fun _ => true)
  have hendpoint (t : Fin r) (s : Bool) :
      V (e t s) = (endSlot hkp f' (p t,s)).1 := by
    simp [e,backLabels,F,slotsEquiv]
  have hlp (t : Fin r) : e t false ≠ e t true := by
    intro he
    have hh := congrArg V he
    rw [hendpoint,hendpoint] at hh
    exact (endSlot_loopless hkp f' hf (p t)) hh
  have high_hi (i : Fin ell) : high (V.symm (hi i))=true := by simp [high,hi]
  have high_lo (i : Fin ell) : high (V.symm (lo i))=false := by simp [high,lo]
  refine ⟨e,R,high,hlp,?_,?_⟩
  · intro i
    rw [degree p V F]
    cases h : V i <;> simp [deg,high,h]
  · intro l hlow
    have hv : ∃ i, V l=lo i := by
      cases H : V l with
      | inl j => exact ⟨j,rfl⟩
      | inr j => simp [high,H] at hlow
    obtain ⟨i,hv⟩ := hv
    have hll : l=V.symm (lo i) := V.injective (by simpa using hv)
    let donor : Fin a := V.symm (hi i)
    let succ : Fin a := V.symm (lo (finRotate ell i))
    let t : Fin r := p.symm (.inr i)
    have ht : p t = .inr i := p.apply_symm_apply _
    have hI : e t false = donor := V.injective (by simp [hendpoint,ht,endSlot,reserved,donor])
    have hJ : e t true = succ := V.injective (by simp [hendpoint,ht,endSlot,reserved,succ])
    have hJL : succ≠l := by
      intro h
      have hh := congrArg V h
      simp only [succ,Equiv.apply_symm_apply,hv,lo,Sum.inl.injEq] at hh
      exact rotate_not_self hell i hh
    have hR : R t=some l := by simp [R,ht,hll]
    have hrest (s : Fin r) (hne : s≠t)
        (hh : ∃ b : Bool, e s b=donor) : ∃ j, p s=.inl j := by
      obtain ⟨x,hx⟩ := hh
      have hx' := congrArg V hx
      rw [hendpoint] at hx'
      have hd' : V donor=hi i := V.apply_symm_apply _
      rw [hd'] at hx'
      cases hh : p s with
      | inl j => exact ⟨j,rfl⟩
      | inr j =>
        have he : j=i := by
          cases x
          · simpa [hh,endSlot,reserved,hi] using hx'
          · simp [hh,endSlot,reserved,lo,hi] at hx'
        exact False.elim (hne (p.injective (by rw [ht,hh,he])))
    refine ⟨pair_of_edge e R hlp high l donor succ t (high_hi i) hI hJ hlow hJL hR ?_ ?_⟩
    · intro s hne hs
      obtain ⟨j,he⟩ := hrest s hne hs
      simp [R,he]
    · intro s hne hs hl'
      obtain ⟨j,he⟩ := hrest s hne hs
      obtain ⟨x,hx⟩ := hs
      obtain ⟨y,hy⟩ := hl'
      have hp₁ := congrArg V hx
      have hp₂ := congrArg V hy
      rw [hendpoint,he] at hp₁ hp₂
      rw [hv] at hp₂
      have hd' : V donor=hi i := V.apply_symm_apply _
      rw [hd'] at hp₁
      cases x <;> cases y
      · have bad := hp₁.symm.trans hp₂
        simp [hi,lo] at bad
      · have hz := (congrArg (part (ell:=ell) (u:=a-2*ell)) hp₁).trans
            (congrArg (part (ell:=ell) (u:=a-2*ell)) hp₂).symm
        apply hf j
        simp only [endSlot,side,assign_part,Bool.false_eq_true,if_false,if_true] at hz
        exact hz
      · have hz := (congrArg (part (ell:=ell) (u:=a-2*ell)) hp₂).trans
            (congrArg (part (ell:=ell) (u:=a-2*ell)) hp₁).symm
        apply hf j
        simp only [endSlot,side,assign_part,Bool.false_eq_true,if_false,if_true] at hz
        exact hz
      · have bad := hp₁.symm.trans hp₂
        simp [hi,lo] at bad

theorem hard_width_many_grid {b c : ℕ} (ha : 4≤a) (hk : 4≤k)
    (hell : 2≤ell) (h2 : 2*ell≤a) (hd : 2*r=a*k+(a-ell))
    (hb : b≤c) (hkb : k+1≤b) (hbk : b≤2*k) (hdef : b+c=2*k+(a-1))
    (hspan : ComplexSpan a b c r) :
    GridSpan a (b+2) (c+2) (r+a) := by
  obtain ⟨e,R,H,he,hd',hg⟩ := actual_many_graph ha hk hell h2 hd
  classical
  exact grid_of_complex (hard_width_from_graph e R he ha H k hd' hb hkb hbk hdef
    (fun l hl => Classical.choice (hg l hl)) hspan)

#print axioms actual_many_graph
#print axioms hard_width_many_grid
end
end RectangularH3.ShortEdges.Many

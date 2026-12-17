import ThirdFourNaturalOwners102

namespace RectangularH3.EarlyTransport46
open scoped BigOperators

/-- The class, packet plan, and weighted capacities of the original direct-four
owner word, with no algebraic or quantitative hypotheses beyond the actual rank gate. -/
theorem third_four_actual_capacity103 {a b : Nat} (ha : 6≤a) (hb : 17≤b)
    (hfour : thirdCritical101 a b = thirdFourRank101 a b) :
    let m := thirdFourM102 b
    let M := thirdFourOwner102 a b
    let R := thirdCritical101 a b
    let W (g : Fin a) := a+b+1-(M g+M ((finRotate a).symm g))
    let K (g : Fin a) := b-M g
    let N (g : Fin a) := R-M g-M ((finRotate a).symm g)
    let X (g : Fin a) : Int := ((K g*W g : Nat):Int)-(N g:Int)
    ∃ d : Fin a → Fin 2,
      let w (j : Fin 2) := j.val+1
      let Q := thirdShiftQuota102 (thirdRotate102 a) M d
      (∑ g, M g)=R ∧
      (∀ g, m≤M g ∧ M g≤m+1 ∧ M g≤b) ∧
      (∀ g, a-1≤W g ∧ m-2≤K g ∧ b≤M g+M ((finRotate a).symm g)) ∧
      (∀ i, b-M (finRotate a i)+w (d i)=M i) ∧
      (∀ g j, 2*w j+1≤W g) ∧
      (∀ g, (∑ j, (w j+1)*((Q j g+W g-1)/W g)) ≤K g) ∧
      (∀ g, X g ≤ ((∑ j, w j*Q j g : Nat):Int)) ∧
      Nonempty (∀ j, PhysicalPacketPlan96 (fun i : {i : Fin a // d i=j} => M i.val)
        (Q j) (w j+1) (fun i g => i.val≠g ∧ finRotate a i.val≠g)) := by
  intro m M R W K N X
  obtain ⟨hT,hM,hW,hD⟩ := third_four_natural_owners102 (by omega : 4≤a) hb hfour
  let D (i : Fin a) := M i+M (finRotate a i)-b
  have hm : 9≤m := (third_four_word_parity102 (by omega : 4≤a) hb).1
  have hwide : 7≤a ∨ 13≤m := by
    by_cases h : 7≤a
    · exact Or.inl h
    · right
      have h6 : a=6 := by omega
      have hb' : 45≤b := third_four_six_width102 (by
        subst a
        exact hfour)
      dsimp [m, thirdFourM102]
      omega
  let d (i : Fin a) : Fin 2 := ⟨D i-1, by have h := (hD i).2.1; change D i≤2 at h; omega⟩
  have hd (i : Fin a) : (d i).val+1=D i := by
    have h := (hD i).1
    change 1≤D i at h
    change D i-1+1=D i
    omega
  obtain ⟨hs,hl,hx,hp⟩ := third_four_all_receiver_capacity102 ha hm hwide M d
    (fun j => j.val+1) W K X (fun j => by have h := j.isLt; omega)
    (fun g => ⟨(hM g).1,(hM g).2.1⟩) (fun g => (hW g).1)
    (fun g => (hW g).2.1) (fun i => by rw [hd]; exact (hD i).2.2.2)
  exact ⟨d,hT,hM,hW,fun i => by change b-M (finRotate a i)+((d i).val+1)=M i; rw [hd]; exact (hD i).2.2.1,hs,hl,hx,hp⟩

#print axioms third_four_actual_capacity103
end RectangularH3.EarlyTransport46


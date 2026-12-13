import NewUnits
namespace ResearchVerification.Friedland.SquareH2.ClosedAxes
open SquareWidthAnchors CompleteCoverage

def item (i : Fin 107) := literal[i.val]?.getD (0,0)
def Needed (a m : ℕ) (i : Fin 107) : Prop :=
  (item i).1=a ∧ (item i).2 ≤ m ∧ (item i).2%2=m%2 ∧
    expected a m=expected a (item i).2+a*((m-(item i).2)/2)

theorem first (i : Fin 535) : BoundedSquare (caseAt i.val).1 (caseAt i.val).2 := by
  by_cases h0 : i.val<495
  · simpa only [caseAt,if_pos h0] using ExactAssembly.scheduled geometry ⟨i.val,h0⟩
  · have h1 := i.isLt
    have h := MiddleCodes.bounded ⟨i.val-495,by omega⟩
    simpa only [caseAt,if_neg h0,if_pos h1,MiddleCodes.middleCode,MiddleCodes.code] using h

theorem by_width (a : ℕ) (ha : 8 ≤ a) : ∀ m,a ≤ m →
    (∀ i : Fin 107, Needed a m i → BoundedSquare a (item i).2) → BoundedSquare a m := by
  refine all_widths_of_anchors a (by omega) _ ?_ ?_
  · intro m h cap L
    by_cases H : 32  ≤  a ∨ (21  ≤  a ∧ 2*a  ≤  m)
    · exact ExactAssembly.uniform geometry a m ha h.1 H
    obtain ⟨i,hi⟩ := EvenClosure.locate a m ha (by omega) h cap (by omega)
    by_cases h1 : i.val < 535
    · have b : BoundedSquare (caseAt i.val).1 (caseAt i.val).2 := first ⟨i.val,h1⟩
      rwa [hi] at b
    · have h0 : ¬ i.val<495 := by omega
      simp only [caseAt,if_neg h0,if_neg h1] at hi
      let k : Fin 107 := ⟨i.val-535,by omega⟩
      have he : item k=(a,m) := hi
      have hn : Needed a m k := by simp [Needed,he]
      have b := L k hn
      rwa [he] at b
  · intro m hm step ih L
    apply UniversalSquareGrowth.width_step a m (by omega) (by omega) hm step
    apply ih
    intro i h
    obtain ⟨hi,hle,hp,hr⟩ := h
    refine L i ⟨hi,by omega,by omega,?_⟩
    have e : (m+2-(item i).2)/2=(m-(item i).2)/2+1 := by omega
    rw [step,hr,e,Nat.mul_succ,add_assoc]

theorem unconditional (a m : ℕ) (ha : 8 ≤ a) (hm : a ≤ m)
    (H : ∀ i,¬ Needed a m i) : BoundedSquare a m :=
  by_width a ha m hm (fun i hi => (H i hi).elim)

theorem from24 (a m : ℕ) (ha : 24 ≤ a) (hm : a ≤ m) : BoundedSquare a m := by
  apply unconditional a m (by omega) hm
  intro i hi
  have lt : (item i).1 < 24 := EvenClosure.literal_small i
  have he := hi.1
  omega

theorem far (a m : ℕ) (ha : 21 ≤ a) (hm : 2*a ≤ m) : BoundedSquare a m :=
  ExactAssembly.uniform geometry a m (by omega) (by omega) (Or.inr ⟨ha,hm⟩)

end ResearchVerification.Friedland.SquareH2.ClosedAxes

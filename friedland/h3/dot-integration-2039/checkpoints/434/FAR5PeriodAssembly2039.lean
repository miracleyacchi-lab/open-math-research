import Repeat

open RectangularH3 RectangularH3.Gale RectangularH3.Nodal
namespace FACombo
noncomputable section
variable {a b c r n k k' : ℕ}

/-- Adding Gale relation rows preserves the actual Part property with
the same mark list. Extra rows can initially be zero; the original
common-open/grid bridge supplies the necessary final actual chart. -/
theorem partRowsMono2039 (h:k≤k') (p:Part a b r n k) : Part a b r n k' := by
  classical
  obtain ⟨e,G,x,y,old⟩ := p
  let i:Fin k↪Fin k':=Fin.castLEEmb h
  let G' := Function.extend i G (fun _=>0)
  refine ⟨e,G',x,y,?_⟩
  intro F hf hr
  apply old F hf
  intro j u v
  have he := i.injective.extend_apply G (fun _=>0) j
  change G' (i j)=G j at he
  have hh:=hr (i j) u v
  simpa only [he] using hh

/-- Original Repeat.plan with total relation cost at most r-c, rather
than exactly. Extra relation rows are added to one original true piece,
without adding independent geometry or changing any physical marks. -/
theorem planLE2039 (N:List (Nat×Nat)) (hn:total N=r) (hk:costs N+c≤r)
    (h:∀z∈N,Part a b r z.1 z.2) : GridSpan a b c r := by
  cases N with
  | nil =>
    apply plan [] hn
    · have hz : r=0 := by simpa [total] using hn.symm
      simp [costs] at hk ⊢
      omega
    · exact h
  | cons v T =>
    let gap:=r-(costs (v::T)+c)
    let Z : List (Nat×Nat):=(v.1,v.2+gap)::T
    have hN : total Z=r := by simpa [Z,total] using hn
    have hK : costs Z+c=r := by
      have he : costs Z=costs (v::T)+gap := by simp [Z,costs,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]
      rw [he]
      unfold gap
      omega
    apply plan Z hN hK
    intro z hz
    change z∈(v.1,v.2+gap)::T at hz
    rcases List.mem_cons.mp hz with hz|hz
    · subst z
      exact partRowsMono2039 (Nat.le_add_right _ _) (h v (List.mem_cons_self))
    · exact h z (List.mem_cons_of_mem _ hz)

/-- A genuine repeated period of n marks and one remainder u, with
actual per-length Part proofs. The same common original mark/row
construction is provided by the old `Repeat.plan` theorem. -/
theorem periodPlusRemainder2039 {t u l : ℕ}
    (hn:t*n+u=r) (hk:t*k+l+c≤r)
    (main:Part a b r n k) (last:Part a b r u l) : GridSpan a b c r := by
  let N:=List.replicate t (n,k)++[(u,l)]
  apply planLE2039 N
  · simpa [N,total] using hn
  · simpa [N,costs] using hk
  · intro z hz
    change z∈List.replicate t (n,k)++[(u,l)] at hz
    rcases List.mem_append.mp hz with hz|hz
    · have he := List.eq_of_mem_replicate hz
      subst z
      exact main
    · simp only [List.mem_singleton] at hz
      subst z
      exact last

#print axioms partRowsMono2039
#print axioms planLE2039
#print axioms periodPlusRemainder2039
end
end FACombo

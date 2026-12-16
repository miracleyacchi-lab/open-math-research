import ShortEven
namespace RectangularH3.ShortJoint
noncomputable section
open scoped BigOperators
variable {b k : ℕ}
abbrev SharedV (k : ℕ) := (Fin k × Bool) ⊕ Unit
abbrev SharedLabel (b k : ℕ) := (Fin k × Fin b) ⊕ Fin ((b+1)/2)
def endpoint (h : Fin ((b+1)/2)) (e : Bool) : ℕ :=
  2*h.val + if e then 1 else 0

theorem endpoint_unique (h h' : Fin ((b+1)/2)) (e e' : Bool)
    (hh : endpoint h e = endpoint h' e') : h = h' ∧ e = e' := by
  unfold endpoint at hh
  constructor
  · apply Fin.ext
    cases e <;> cases e' <;> simp at hh <;> omega
  · cases e <;> cases e' <;> simp_all <;> omega

theorem singleton_projection (b : ℕ) (F : Fin b → ℂ) :
    ∃ f : Fin ((b+1)/2) → Bool → ℂ,
    ∀ j : Fin b, (∑ h : Fin ((b+1)/2),
       (f h true - slope j * f h false) *
       ((if endpoint h false = j.val then 1 else 0) +
        (if endpoint h true = j.val then 1 else 0))) = F j := by
  classical
  have h0 (h : Fin ((b+1)/2)) : endpoint h false < b := by
    unfold endpoint
    have := h.isLt
    simp only [Bool.false_eq_true,↓reduceIte,add_zero]
    omega
  have hf (h : Fin ((b+1)/2)) : ∃ f : Bool → ℂ, ∀ j : Fin b, ∀ e,
      endpoint h e = j.val → f true - slope j * f false = F j := by
    let i : Fin b := ⟨endpoint h false,h0 h⟩
    by_cases hh : endpoint h true < b
    · let l : Fin b := ⟨endpoint h true,hh⟩
      have hn : i ≠ l := by
        intro he
        have he' := congrArg Fin.val he
        change endpoint h false = endpoint h true at he'
        simp [endpoint] at he'
      obtain ⟨f,hi,hl⟩ := edge_pair i l hn (F i) (F l)
      refine ⟨f,?_⟩
      intro j e he
      cases e
      · have hij : i = j := Fin.ext he
        simpa only [hij] using hi
      · have hlj : l = j := Fin.ext he
        simpa only [hlj] using hl
    · refine ⟨fun e => if e then F i else 0,?_⟩
      intro j e he
      cases e
      · have hij : i = j := Fin.ext he
        simp [hij]
      · exact False.elim (hh (he ▸ j.isLt))
  choose f hfun using hf
  refine ⟨f,?_⟩
  intro j
  let h : Fin ((b+1)/2) := ⟨j.val/2,by have := j.isLt; omega⟩
  let e : Bool := decide (j.val%2 = 1)
  have he : endpoint h e = j.val := by
    unfold endpoint h e
    simp only [decide_eq_true_eq]
    split <;> omega
  rw [Fintype.sum_eq_single h]
  · rw [hfun h j e he]
    cases hE : e with
    | false =>
      have hne : endpoint h true ≠ j.val := fun hh => by
        have := (endpoint_unique h h true false (hh.trans ((hE ▸ he).symm))).2
        contradiction
      simp [← hE,he,hne]
    | true =>
      have hne : endpoint h false ≠ j.val := fun hh => by
        have := (endpoint_unique h h false true (hh.trans ((hE ▸ he).symm))).2
        contradiction
      simp [← hE,he,hne]
  · intro h' hh'
    have hn (e' : Bool) : endpoint h' e' ≠ j.val := fun he' =>
      hh' (endpoint_unique h' h e' e (he'.trans he.symm)).1
    simp [hn]
def sharedY (π : Equiv.Perm (Fin b)) (t : SharedLabel b k) (j : Fin b) : ℂ :=
  match t with
  | .inl (_,h) => (if h = j then 1 else 0) + (if π h = j then 1 else 0)
  | .inr h => (if endpoint h false = j.val then 1 else 0) +
              (if endpoint h true = j.val then 1 else 0)

def sharedZ (t : SharedLabel b k) (l : SharedV k) : ℂ :=
  match t,l with
  | .inl (q,h), .inl (q',e) => if q = q' then graph e h else 0
  | .inr _, .inr _ => 1
  | _,_ => 0

theorem shared_surj (π : Equiv.Perm (Fin b)) (hne : ∀ h, π h ≠ h)
    (F : Fin b → SharedV k → ℂ) :
    ∃ f : SharedLabel b k → Bool → ℂ, ∀ j l,
      (∑ t, (f t true - slope j * f t false) *
        (sharedY π t j * sharedZ t l)) = F j l := by
  classical
  choose f hf using fun q : Fin k => cycle_solution π hne (fun j e => F j (.inl (q,e)))
  obtain ⟨g,hg⟩ := singleton_projection b (fun j => F j (.inr ()))
  refine ⟨Sum.elim (fun (q,h) => f q h) g,?_⟩
  intro j l
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  rcases l with ⟨q,e⟩ | ⟨⟩
  · simp only [sharedZ, mul_zero,Finset.sum_const_zero,add_zero]
    rw [Fintype.sum_eq_single q]
    · simpa [sharedY] using hf q j e
    · intro x hx; simp [hx]
  · simpa [sharedZ,sharedY] using hg j

#print axioms singleton_projection
#print axioms shared_surj

end
end RectangularH3.ShortJoint

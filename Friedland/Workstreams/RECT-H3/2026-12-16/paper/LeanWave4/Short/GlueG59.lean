import ShortJoint
namespace RectangularH3.G59
noncomputable section
variable {I J : Type*}

/-- A subspace whose projection spans the quotient and which contains
every old-core vector is the whole enlarged tensor space. -/
theorem glue_core (S : Submodule ℂ (I ⊕ J → ℂ))
    (hcore : ∀ x : I → ℂ, Sum.elim x (fun _ : J => 0) ∈ S)
    (hquot : ∀ y : J → ℂ, ∃ f : I ⊕ J → ℂ, f ∈ S ∧ ∀ j, f (.inr j) = y j) :
    S = ⊤ := by
  apply top_unique
  intro f _
  obtain ⟨w,hw,he⟩ := hquot (fun j => f (.inr j))
  have h := S.add_mem (hcore (fun i => f (.inl i) - w (.inl i))) hw
  convert h using 1
  funext j
  cases j with
  | inl i => simp
  | inr j => simpa using (he j).symm

#print axioms glue_core
end
end RectangularH3.G59

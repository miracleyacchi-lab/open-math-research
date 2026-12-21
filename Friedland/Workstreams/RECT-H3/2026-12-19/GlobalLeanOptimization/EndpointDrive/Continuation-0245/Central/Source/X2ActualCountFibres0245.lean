import X2NormalizedFullFreeAction0203
import X2ExactCounts0113

namespace RectangularH3.X2
open RectangularH3.X1

variable {G : Type*} {B : G → Type*} [Fintype G] [DecidableEq G]
variable [∀ u,Fintype (B u)] [DecidableEq (rawBasic0134 (B:=B))]

def actualBasicFibre0245 (s : Finset (rawBasic0134 (B:=B))) (u : G) : Finset (B u) :=
  Finset.univ.filter (fun b => (⟨u,b⟩ : rawBasic0134 (B:=B)) ∈ s)

omit [DecidableEq G] in
theorem pack_actual_basic_fibres0245 (s : Finset (rawBasic0134 (B:=B))) :
    packBasicSelections0203 (actualBasicFibre0245 s) = s := by
  ext l
  rcases l with ⟨u,b⟩
  simp [packBasicSelections0203,actualBasicFibre0245,Finset.mem_sigma]

omit [Fintype G] in
theorem actual_basic_fibre_filter0245 (s : Finset (rawBasic0134 (B:=B))) (u : G) :
    (actualBasicFibre0245 s u).map (Function.Embedding.sigmaMk u) =
      s.filter (fun l => l.1=u) := by
  ext l
  rcases l with ⟨v,b⟩
  rw [Finset.mem_map,Finset.mem_filter]
  constructor
  · rintro ⟨d,hd,h⟩
    have h' : (⟨u,d⟩ : rawBasic0134 (B:=B)) = ⟨v,b⟩ := h
    have hu : (⟨u,d⟩ : rawBasic0134 (B:=B))∈s :=
      (Finset.mem_filter.mp hd).2
    exact ⟨h' ▸ hu,(congrArg Sigma.fst h').symm⟩
  · rintro ⟨hl,rfl⟩
    exact ⟨b,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hl⟩,rfl⟩

omit [Fintype G] in
theorem card_actual_basic_fibre0245 (s : Finset (rawBasic0134 (B:=B))) (u : G) :
    (actualBasicFibre0245 s u).card=ownerCounts0113 Sigma.fst s u := by
  rw [ownerCounts0113,← actual_basic_fibre_filter0245,Finset.card_map]

omit [Fintype G] [∀ u,Fintype (B u)] [DecidableEq (rawBasic0134 (B:=B))] in
theorem signed_count_function_of_fibres0245 (δ : Finset (rawBasic0134 (B:=B))→ℕ)
    (he : ∀ s t, ownerCounts0113 Sigma.fst s=ownerCounts0113 Sigma.fst t → δ s=δ t) :
    ∃ f : (G→ℕ)→ℤ, ∀ s, (δ s : ℤ)=f (ownerCounts0113 Sigma.fst s) := by
  classical
  let f (n : G→ℕ) : ℤ :=
    if h : ∃ s : Finset (rawBasic0134 (B:=B)), ownerCounts0113 Sigma.fst s=n then δ h.choose else 0
  refine ⟨f,?_⟩
  intro s
  have h : ∃ t : Finset (rawBasic0134 (B:=B)), ownerCounts0113 Sigma.fst t=ownerCounts0113 Sigma.fst s :=
    ⟨s,rfl⟩
  simp only [f,dif_pos h]
  exact congrArg Int.ofNat (he s h.choose h.choose_spec.symm)

#print axioms pack_actual_basic_fibres0245
#print axioms card_actual_basic_fibre0245
#print axioms signed_count_function_of_fibres0245
end RectangularH3.X2

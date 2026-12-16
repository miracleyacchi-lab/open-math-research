import MatchingSliceMatrix

namespace RectangularH3.Boundary.Matching
open MvPolynomial
noncomputable section

variable {I U V K C : Type*} [Fintype I] [Fintype U] [Fintype V]
  [Fintype K] [Fintype C] [DecidableEq U] [DecidableEq V]
  [DecidableEq K] [DecidableEq C]

/-- A local block exposing ordinary exterior coordinates and independently
batched matched residual coordinates. The same label cannot cover two
coordinate slots. No independence assumption across batches is needed. -/
def outsideProjected {X : I → Type*} (Y : ∀ i, X i → U → ℂ)
    (H : ∀ i, X i → C → ℂ) (x : ∀ i, X i) (z : I → V ⊕ K → ℂ) :
    Matrix ((U×V) ⊕ (K×C)) I ℂ :=
  fun s i => s.elim (fun uv => Y i (x i) uv.1 * z i (.inl uv.2))
    (fun kc => H i (x i) kc.2 * z i (.inr kc.1))

theorem outside_projected_witness {X : I → Type*} (Y : ∀ i, X i → U → ℂ)
    (H : ∀ i, X i → C → ℂ) (hY : ∀ i, Function.Surjective (Y i))
    (hH : ∀ i, Function.Surjective (H i))
    (hcount : Fintype.card U * Fintype.card V + Fintype.card K * Fintype.card C ≤ Fintype.card I) :
    ∃ (x : ∀ i, X i) (z : I → V ⊕ K → ℂ),
      Function.Surjective (outsideProjected Y H x z).mulVec := by
  classical
  let S := (U×V) ⊕ (K×C)
  obtain ⟨E⟩ : Nonempty (S ↪ I) := Function.Embedding.nonempty_of_card_le (by
    simpa only [S,Fintype.card_sum,Fintype.card_prod] using hcount)
  let target (s : S) (i : I) (v : X i) : Prop :=
    s.elim (fun uv => Y i v = fun u => if u=uv.1 then 1 else 0)
      (fun kc => H i v = fun c => if c=kc.2 then 1 else 0)
  have hX (i : I) : ∃ v : X i, ∀ s, E s=i → target s i v := by
    by_cases hi : i ∈ Set.range E
    · obtain ⟨s,rfl⟩ := hi
      suffices hh : ∃ v : X (E s), target s (E s) v by
        obtain ⟨v,hv⟩ := hh
        exact ⟨v,fun s' he => (E.injective he).symm ▸ hv⟩
      cases s with
      | inl uv => exact hY _ _
      | inr kc => exact hH _ _
    · obtain ⟨v,_⟩ := hY i 0
      exact ⟨v,fun s he => (hi ⟨s,he⟩).elim⟩
  choose x hx using hX
  let zValues (s : S) (j : V ⊕ K) : ℂ :=
    if j = s.elim (fun uv => .inl uv.2) (fun kc => .inr kc.1) then 1 else 0
  let z := Function.extend E zValues (fun _ _ => 0)
  have hz (s : S) : z (E s) = zValues s := E.injective.extend_apply _ _ _
  refine ⟨x,z,surjective_of_coordinate_columns _ ?_⟩
  intro s
  refine ⟨E s,?_⟩
  intro j
  have ht := hx (E s) s rfl
  cases s with
  | inl s =>
    change Y (E (.inl s)) (x (E (.inl s))) = (fun u => if u=s.1 then 1 else 0) at ht
    cases j with
    | inl j =>
      obtain ⟨su,sv⟩ := s
      obtain ⟨ju,jv⟩ := j
      by_cases h₁ : ju=su <;> by_cases h₂ : jv=sv <;>
        simp [outsideProjected,hz,zValues,ht,h₁,h₂]
    | inr j => simp [outsideProjected,hz,zValues]
  | inr s =>
    change H (E (.inr s)) (x (E (.inr s))) = (fun c => if c=s.2 then 1 else 0) at ht
    cases j with
    | inl j => simp [outsideProjected,hz,zValues]
    | inr j =>
      obtain ⟨sk,sc⟩ := s
      obtain ⟨jk,jc⟩ := j
      by_cases h₁ : jk=sk <;> by_cases h₂ : jc=sc <;>
        simp [outsideProjected,hz,zValues,ht,h₁,h₂]

#print axioms outside_projected_witness
end
end RectangularH3.Boundary.Matching

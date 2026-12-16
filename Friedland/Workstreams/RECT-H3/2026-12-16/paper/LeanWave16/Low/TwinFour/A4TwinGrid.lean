import A4TwinChart
import A4TwinTransport
import A4TwinFrame

namespace RectangularH3.OneSided.Twin
open scoped BigOperators
noncomputable section

private theorem four_basis_span :
    Submodule.span ℂ ({axis (0 : Fin 4),axis 1,axis 2,axis 3} : Set (Fin 4 → ℂ)) = ⊤ := by
  have e : pAxis (P:=Fin 4) = axis := rfl
  rw [← e]
  suffices hs : Set.range (pAxis (P:=Fin 4)) = {pAxis 0,pAxis 1,pAxis 2,pAxis 3} by
    rw [← hs]; exact p_axis_span
  ext f
  constructor
  · rintro ⟨i,rfl⟩
    fin_cases i <;> simp
  · intro h
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
    · exact ⟨3,rfl⟩

theorem grid_of_frames {b : ℕ} {T P U : Type*} [Fintype P] [DecidableEq P]
    [Fintype U] [DecidableEq U]
    (hb : Fintype.card P=b)
    (pindex : P ≃ Fin 2 ⊕ U) (jindex : Labels P ≃ U ⊕ Fin 4)
    (g : P → Fin 2) (recv : Fin 4 → T → P) (mark : Labels P → Fin 4)
    (ha : ∀ k, mark (jindex.symm (.inr k))=k)
    (hm : ∀ k i, mark (.inl (recv k i))=k)
    (color : P → Fin 2) (hc : ∀ d, color (pindex.symm (.inl d)) = d)
    (s : Option P → ℂ) (hs : Function.Injective s)
    (lam : P → ℂ) (hl : Function.Injective lam)
    (hG : ∀ k, Contact.Generic (Blocks g (some ∘ recv k) s lam))
    (hWitness : ∃ v, HKills color s v) :
    GridSpan 4 b (b+4) (2*b+2) := by
  let I := thirdI pindex color
  let Z := thirdZ jindex mark
  have hm' (k : Fin 4) (i : T) : Z (.inl (recv k i)) - thirdW k ∈
      Submodule.span ℂ (Set.range I) := by
    simpa only [hm] using third_mark pindex color hc jindex mark (.inl (recv k i))
  obtain ⟨v,hv⟩ := chart_annihilator (axis 0) (axis 1) (axis 2) (axis 3)
    four_basis_span I thirdW Z g recv lam hl s hs hG hm' (third_span_iw pindex color hc)
    color hWitness thirdPi thirdS third_section (third_ker jindex mark ha) (third_i_pi pindex color)
  let L := P ⊕ Labels P
  let x : L → Fin 4 → ℂ := Sum.elim (fun p => axis 1+lam p • axis 0)
    (fun j => axis 2+s (forget j) • axis 3+sharedV v (forget j) • axis 0)
  let y : L → P → ℂ := Sum.elim pAxis (middle g v)
  let z : L → Third U := Sum.elim I Z
  have hr : Fintype.card L = 2*b+2 := by
    simp [L,Labels,Fintype.card_sum,hb];omega
  have hz : Fintype.card (ThirdIndex U) = b+4 := by
    have h := Fintype.card_congr pindex
    simp [ThirdIndex,Fintype.card_sum,hb] at h ⊢
    omega
  exact transported_grid hb hz hr x y z (fun F h => hv F
    ⟨fun p t => h.armA (.inl p) t, fun p t => h.armB (.inl p) t, fun p t => h.armC (.inl p) t⟩
    ⟨fun j t => h.armA (.inr j) t, fun j t => h.armB (.inr j) t, fun j t => h.armC (.inr j) t⟩)

#print axioms grid_of_frames
end
end RectangularH3.OneSided.Twin

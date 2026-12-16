import ShearPoolTail34
import ShearLocal33

namespace RectangularH3.ShortPencil.Steiner.Directed.Shear
noncomputable section
variable {s d f h u : ℕ}

theorem strip_pad (hd : d≤s) :
    3*((f*(2*s+d)+2)/3) = f*(2*s+d)+(f%3*((s-d)%3))%3 := by
  have hp := Nat.mul_mod f (2*s+d) 3
  rcases (show f%3=0 ∨ f%3=1 ∨ f%3=2 by omega) with a|a|a <;>
    rw [a] at hp ⊢ <;> omega

theorem full_triples (a : Fin s) (hs : 4≤s) (hd : d≤s) (hne : (s-d)%3≠0)
    (j : Fin 3 → Col s d f) :
    Pack (2*s+d) (fun S : Lab s d f => Owned a S → ∀ i, Done S (j i)) := by
  obtain ⟨r,ne⟩ := colors a hs
  let u := (s-d)/3
  rcases (show s=d+3*u+1 ∨ s=d+3*u+2 by unfold u;omega) with he|he
  · exact Pack.with_count (solo_three a r ne he j) (by omega)
  have K := twin_group a r ne he (Function.Embedding.refl _) j
  rw [Fintype.card_fin] at K
  exact Pack.with_count K (by omega)

namespace Profile

theorem tail (P : Profile s d f h) (a : Fin s) (hs : 5≤s) (hd : d≤s)
    (hh : h≤2) (hg : 3≤h+(f%3*((s-d)%3))%3) (j : Fin (f%3) → Col s d f) :
    ∃ k, 3*k≤2*h+f%3*(2*s+d)+2 ∧ Pack k (P.Tail a j) := by
  let u := (s-d)/3
  rcases (show (s-d)%3=0 ∨ (s-d)%3=1 ∨ (s-d)%3=2 by omega) with e|e|e
  · rw [e,Nat.mul_zero] at hg;omega
  · rw [e,Nat.mul_one] at hg
    exact P.tail_singles (u:=u) a hs (by unfold u;omega) j hh (by omega) (by omega)
  · rw [e] at hg
    exact P.tail_twos (u:=u) a hs (by unfold u;omega) j hh (by omega) hg

/-- Settle all pending head debts together with the free-column strip.
The remaining total, rather than either separated part, is rounded. -/
theorem pool (P : Profile s d f h) (a : Fin s) (hs : 5≤s) (hd : d≤s)
    (hh : h≤2) (hg : 3≤h+(f%3*((s-d)%3))%3) :
    ∃ k, 3*k≤2*h+f*(2*s+d)+2 ∧
      Pack k (fun S => P.Prepared a S → FullHead a S ∧ Strip a S) := by
  let z : (Fin (f/3) × Fin 3 ⊕ Fin (f%3)) ≃ Fin f := Fintype.equivOfCardEq (by
    simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin];omega)
  let u (i : Fin (f/3)) (k : Fin 3) : Col s d f := .inr (z (.inl (i,k)))
  let v (i : Fin (f%3)) : Col s d f := .inr (z (.inr i))
  have hn : (s-d)%3≠0 := by intro t;rw [t,Nat.mul_zero] at hg;omega
  have A := Pack.each (fun i : Fin (f/3) => full_triples a (by omega) hd hn (u i))
  rw [Fintype.card_fin] at A
  obtain ⟨k,hk,K⟩ := P.tail a hs hd hh hg v
  refine ⟨f/3*(2*s+d)+k,?_,(A.zip K).map ?_⟩
  · calc
      _ = (f/3*3)*(2*s+d)+3*k := by ring
      _ ≤ (f/3*3)*(2*s+d)+(2*h+f%3*(2*s+d)+2) := Nat.add_le_add_left hk _
      _ = 2*h+(f/3*3+f%3)*(2*s+d)+2 := by ring
      _ = _ := by rw [show f/3*3+f%3=f by omega]
  rintro S ⟨l,g⟩ B
  refine ⟨fun H => (g B H).1 H,?_⟩
  intro H j
  obtain ⟨⟨i,k⟩|i,rfl⟩ := z.surjective j
  · exact l i H k
  · exact (g B H).2 i

end Profile
#print axioms strip_pad
#print axioms Profile.pool
end
end RectangularH3.ShortPencil.Steiner.Directed.Shear

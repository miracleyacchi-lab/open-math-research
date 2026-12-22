import M3TwoCapsBound0615
namespace RectangularH3.Backwards107.M3Check0534
open scoped BigOperators Nat
theorem high_total_two_caps0615 (w : Fin 7→ℕ) (ρ : Fin 7→Fin 7)
    (p q : Fin 7) (C : ℕ) (hpq : p≠q)
    (hN : ∀ g,g≠p→g≠q→need (owner w) g≤C) (h : highFeasible w ρ) :
    (∑ g,need (owner w) g)≤lowTotal (owner w) w+
      (min (need (owner w) p) (highMass (owner w) w ρ p)+
       min (need (owner w) q) (highMass (owner w) w ρ q)+
       ∑ i : Fin 7,if ρ i≠p ∧ ρ i≠q ∧ 0<(if 2≤w i then w i*owner w i else 0)
         then C else 0) := by
  let W (i : Fin 7) := if 2≤w i then w i*owner w i else 0
  let N := need (owner w)
  have hW (g : Fin 7) : packetMass0615 W ρ g=highMass (owner w) w ρ g := by
    unfold packetMass0615 highMass W
    apply Finset.sum_congr rfl
    intro i _
    by_cases hw : 2≤w i <;> by_cases hg : ρ i=g <;> simp [hw,hg]
  have hbound := two_caps_bound0615 N W ρ p q C hpq hN
  simp only [hW,N,W] at hbound
  have hres := h.2.2
  change (∑ g,residual (owner w) w ρ g)≤lowTotal (owner w) w at hres
  have hsplit : ∀ g,need (owner w) g=residual (owner w) w ρ g+
      min (need (owner w) g) (highMass (owner w) w ρ g) := by
    intro g
    unfold residual
    exact (Nat.sub_add_min_cancel _ _).symm
  calc
    (∑ g,need (owner w) g) =
      (∑ g,residual (owner w) w ρ g)+∑ g,min (need (owner w) g) (highMass (owner w) w ρ g) := by
        rw [←Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun g _=>hsplit g)
    _ ≤ _ := Nat.add_le_add hres hbound

#print axioms high_total_two_caps0615
end RectangularH3.Backwards107.M3Check0534

namespace RectangularH3.Backwards107.M3Check0534
open scoped BigOperators Nat

def wordVector0615 (l : List ℕ) : Fin 7→ℕ := fun i=>l[i.val]?.getD 0

def routeCode0615 (p q g : Fin 7) : Fin 3 :=
  if g=p then 0 else if g=q then 1 else 2

theorem routeCode_zero0615 (p q g : Fin 7) :
    routeCode0615 p q g=0 ↔ g=p := by
  by_cases hp : g=p
  · simp [routeCode0615,hp]
  · by_cases hq : g=q <;> simp [routeCode0615,hp,hq]

theorem routeCode_one0615 (p q g : Fin 7) (hpq : p≠q) :
    routeCode0615 p q g=1 ↔ g=q := by
  by_cases hp : g=p
  · subst g
    simp [routeCode0615,hpq]
  · by_cases hq : g=q
    · subst g
      simp [routeCode0615,hp]
    · simp [routeCode0615,hp,hq]

theorem routeCode_two0615 (p q g : Fin 7) :
    routeCode0615 p q g=2 ↔ g≠p ∧ g≠q := by
  by_cases hp : g=p
  · simp [routeCode0615,hp]
  · by_cases hq : g=q
    · subst g
      simp [routeCode0615,hp]
    · simp [routeCode0615,hp,hq]

#print axioms routeCode_zero0615
#print axioms routeCode_one0615
#print axioms routeCode_two0615
end RectangularH3.Backwards107.M3Check0534

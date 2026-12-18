import CoreRows153

/-! One global address chart realizes both sets of core/tail fits.
It rules out choosing per-receiver or per-row velocity families, and
different center labels may share an internal tail exponent. -/
namespace RectangularH3.SmallWide.Split153
open RectangularH3.Packet Filter Topology
noncomputable section

structure SplitAddress (a r : ℕ) where
  packet : Fin r → ℕ
  tail : Fin r → Option ℕ
  order : Fin r → ℕ
  ink : Fin r → Coords a
  width : ℕ → ℕ
  power : ℕ → ℕ
  power_gt : ∀ p, width p < power p
  order_inj : Function.Injective order
  tail_bounds : ∀ i h, tail i=some h → 0<h ∧ h≤width (packet i)
  tail_inj_local : ∀ i j h, packet i=packet j → tail i=some h → tail j=some h → i=j

namespace SplitAddress
variable {a r : ℕ} (D : SplitAddress a r)

def center (i : Fin r) : ℂ := D.packet i

def slope (ρ τ : ℂ) (i : Fin r) : ℂ :=
  let P := D.power (D.packet i)
  let q := D.width (D.packet i)
  match D.tail i with
  | none => τ^(P*q)*slopeAt (D.order i) ρ
  | some n => τ^(tailExp P q n)*1

def velocity (ρ τ : ℂ) (i : Fin r) : Coords a :=
  match D.tail i with
  | none => τ^(D.width (D.packet i)+1) • (ρ^(D.order i) • D.ink i)
  | some n => τ^n • D.ink i

def atTail (i j : Fin r) : TailRole a :=
  if j=i ∨ D.packet j ≠ D.packet i then .skip
  else match D.tail j with
    | none => .core (slopeAt (D.order j)) (fun ρ => ρ^(D.order j) • D.ink j)
    | some n => .tail n (D.ink j)

def atCore (i j : Fin r) : CoreRole a :=
  if j=i ∨ D.packet j ≠ D.packet i then .skip
  else match D.tail j with
    | none => .core (D.order j) (D.ink j)
    | some n => .tail n (D.ink j)

theorem tail_eval (i : Fin r) (h : ℕ) (hi : D.tail i=some h) :
    TailEvalFits D.slope D.velocity (D.power (D.packet i)) (D.width (D.packet i)) h i (D.ink i) := by
  constructor <;> intro ρ τ <;> simp [slope,velocity,hi]

theorem core_eval (i : Fin r) (hi : D.tail i=none) :
    CoreEvalFits D.slope D.velocity (D.power (D.packet i)) (D.width (D.packet i)) (D.order i) i (D.ink i) := by
  constructor <;> intro ρ τ <;> simp [slope,velocity,hi]

theorem tail_fit (i j : Fin r) (h : ℕ) (hi : D.tail i=some h) :
    RoleFits D.center D.slope D.velocity (D.power (D.packet i)) (D.width (D.packet i)) h i j (D.atTail i j) := by
  by_cases hb : j=i ∨ D.packet j≠D.packet i
  · rw [atTail,if_pos hb]
    exact hb.elim Or.inl (fun hn => Or.inr (fun he => hn (Nat.cast_injective he)))
  have hj : j≠i := fun he => hb (Or.inl he)
  have hp : D.packet j=D.packet i := not_ne_iff.mp (fun he => hb (Or.inr he))
  have hd : D.center j=D.center i := congrArg (fun p : ℕ => (p:ℂ)) hp
  rw [atTail,if_neg hb]
  cases ht : D.tail j with
  | none =>
    exact ⟨hd,fun ρ τ => by simp [slope,ht,hp],fun ρ τ => by simp [velocity,ht,hp]⟩
  | some n =>
    obtain ⟨hn0,hn⟩ := D.tail_bounds j n ht
    exact ⟨hn0,by simpa only [hp] using hn,fun he => hj (D.tail_inj_local j i n hp ht (he.symm ▸ hi)),
      hd,fun ρ τ => by simp [slope,ht,hp],fun ρ τ => by simp [velocity,ht]⟩

theorem core_fit (i j : Fin r) :
    CoreRoleFits D.center D.slope D.velocity (D.power (D.packet i)) (D.width (D.packet i))
      (D.order i) i j (D.atCore i j) := by
  by_cases hb : j=i ∨ D.packet j≠D.packet i
  · rw [atCore,if_pos hb]
    exact hb.elim Or.inl (fun hn => Or.inr (fun he => hn (Nat.cast_injective he)))
  have hj : j≠i := fun he => hb (Or.inl he)
  have hp : D.packet j=D.packet i := not_ne_iff.mp (fun he => hb (Or.inr he))
  have hd : D.center j=D.center i := congrArg (fun p : ℕ => (p:ℂ)) hp
  rw [atCore,if_neg hb]
  cases ht : D.tail j with
  | none =>
    exact ⟨D.order_inj.ne hj,hd,fun ρ τ => by simp [slope,ht,hp],fun ρ τ => by simp [velocity,ht,hp]⟩
  | some n =>
    obtain ⟨hn0,hn⟩ := D.tail_bounds j n ht
    exact ⟨hn0,by simpa only [hp] using hn,
      hd,fun ρ τ => by simp [slope,ht,hp],fun ρ τ => by simp [velocity,ht]⟩

/-- Every literal pair has the separation actually needed by the
global front and tangent pivots. Distinct centers need not have
different internal monomials. -/
theorem localGaps {J : Type*} [Fintype J] (i j : J → Fin r) :
    ∀ᶠ ρ in 𝓝[≠] (0 : ℂ), ∀ᶠ τ in 𝓝[≠] (0 : ℂ),
      ∀ l, j l=i l ∨ D.center (j l)≠D.center (i l) ∨ D.slope ρ τ (j l)≠D.slope ρ τ (i l) := by
  have hl (l : J) :
      ∀ᶠ ρ in 𝓝[≠] (0 : ℂ), ∀ᶠ τ in 𝓝[≠] (0 : ℂ),
        j l=i l ∨ D.center (j l)≠D.center (i l) ∨ D.slope ρ τ (j l)≠D.slope ρ τ (i l) := by
    have hP : 0<D.power (D.packet (i l)) :=
      lt_of_le_of_lt (Nat.zero_le _) (D.power_gt _)
    cases he : D.tail (i l) with
    | none =>
      exact core_local_gap D.center D.slope D.velocity hP (i l) (j l) (D.ink (i l))
        (D.atCore (i l) (j l)) (D.core_eval (i l) he) (D.core_fit (i l) (j l))
    | some h =>
      have hh := D.tail_bounds (i l) h he
      exact Eventually.of_forall fun ρ =>
        role_local_gap D.center D.slope D.velocity hP hh.1 hh.2 (i l) (j l) (D.ink (i l))
          (D.atTail (i l) (j l)) (D.tail_eval (i l) h he) (D.tail_fit (i l) (j l) h he) ρ
  exact (eventually_all.mpr hl).mono (fun _ hρ => eventually_all.mpr hρ)

theorem literal_front {b c : ℕ} {J : Type*} [Fintype J]
    (x : ListOf r a) (y : ListOf r b) (z : ListOf r c) (f : ListOf r a)
    (s : Fin r → ℂ) (p : Plan J x f s) :
    front x y z f s p ≤ splitActual x y z f D.center D.slope D.velocity :=
  front_splitActual_local x y z f D.center D.slope D.velocity s p (D.localGaps p.eval p.mid)

#print axioms literal_front
#print axioms tail_fit
#print axioms core_fit
end SplitAddress
end
end RectangularH3.SmallWide.Split153

import NearLiteralSeats132
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.EquivFin

/-! One real collection of packet centers, label orders, and colors.
A packet can contribute to both receivers without creating two copies
of any underlying motion parameter. -/
namespace RectangularH3.SmallWide.Near132
noncomputable section

variable {P : Type*} [Fintype P] {len : P → ℕ} {r : ℕ}
variable (raw : (Σ p, Fin (len p)) ≃ Fin r)

def code (p : P) : ℕ := (Fintype.equivFin P p).val

theorem code_injective : Function.Injective (code (P:=P)) :=
  fun _ _ h => (Fintype.equivFin P).injective (Fin.ext h)

def commonCenter (i : Fin r) : ℂ := (code (raw.symm i).1 : ℂ)

def localOffset (u : Σ p, Fin (len p)) : ℕ := u.2.val

def commonOrder (i : Fin r) : ℕ :=
  code (raw.symm i).1 * (r+1) + localOffset (raw.symm i)

def commonInk {V : Type*} (paint : (Σ p, Fin (len p)) → V) (i : Fin r) : V :=
  paint (raw.symm i)

@[simp] theorem commonCenter_on (p : P) (v : Fin (len p)) :
    commonCenter raw (raw ⟨p,v⟩) = (code p : ℂ) := by simp [commonCenter]

theorem commonCenter_eq_iff (i j : Fin r) :
    commonCenter raw i = commonCenter raw j ↔ (raw.symm i).1 = (raw.symm j).1 := by
  constructor
  · intro h
    exact code_injective (Nat.cast_injective h)
  · intro h
    simp [commonCenter,h]

theorem sameCenter_member (p : P) (v : Fin (len p)) (i : Fin r)
    (h : commonCenter raw i = commonCenter raw (raw ⟨p,v⟩)) :
    ∃ w : Fin (len p), raw ⟨p,w⟩ = i := by
  have hp := (commonCenter_eq_iff raw i (raw ⟨p,v⟩)).mp h
  rw [raw.symm_apply_apply] at hp
  rw [← raw.apply_symm_apply i]
  conv_rhs => rw [← Sigma.eta (raw.symm i)]
  generalize hi : raw.symm i = j at hp ⊢
  rcases j with ⟨q,j⟩
  change q=p at hp
  subst q
  exact ⟨j,rfl⟩

omit [Fintype P] in
@[simp] theorem commonInk_on {V : Type*} (paint : (Σ p, Fin (len p)) → V)
    (p : P) (v : Fin (len p)) : commonInk raw paint (raw ⟨p,v⟩) = paint ⟨p,v⟩ := by
  simp [commonInk]

@[simp] theorem commonOrder_on (p : P) (v : Fin (len p)) :
    commonOrder raw (raw ⟨p,v⟩) = code p*(r+1)+v.val := by
  unfold commonOrder
  rw [raw.symm_apply_apply]
  rfl

theorem commonOrder_packet (p : P) :
    StrictMono (fun v : Fin (len p) => commonOrder raw (raw ⟨p,v⟩)) := by
  intro v w h
  simpa only [commonOrder_on] using (show
    code p*(r+1)+v.val < code p*(r+1)+w.val from Nat.add_lt_add_left h _)

theorem commonOrder_injective : Function.Injective (commonOrder raw) := by
  intro i j h
  obtain ⟨⟨p,v⟩,rfl⟩ := raw.surjective i
  obtain ⟨⟨q,w⟩,rfl⟩ := raw.surjective j
  simp only [commonOrder_on] at h
  have bound (p : P) (v : Fin (len p)) : v.val < r+1 := by
    have hz := Fintype.card_le_of_embedding ((Function.Embedding.sigmaMk p).trans raw.toEmbedding)
    simp only [Fintype.card_fin] at hz
    exact (v.isLt.trans_le hz).trans (Nat.lt_succ_self _)
  have hs {p q : P} (hpq : code p < code q) (v : Fin (len p)) (w : Fin (len q)) :
      code p*(r+1)+v.val < code q*(r+1)+w.val := by
    have le : (code p+1)*(r+1) ≤ code q*(r+1) :=
      Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hpq)
    rw [Nat.add_mul,Nat.one_mul] at le
    have hv := bound p v
    omega
  have hpq : code p = code q := by
    rcases lt_trichotomy (code p) (code q) with hh | hh | hh
    · exact False.elim ((ne_of_lt (hs hh v w)) h)
    · exact hh
    · exact False.elim ((ne_of_lt (hs hh w v)) h.symm)
  have hpq' := code_injective hpq
  subst q
  have he : v=w := Fin.ext (Nat.add_left_cancel h)
  rw [he]

#print axioms commonCenter_eq_iff
#print axioms commonOrder_injective
#print axioms sameCenter_member
end
end RectangularH3.SmallWide.Near132

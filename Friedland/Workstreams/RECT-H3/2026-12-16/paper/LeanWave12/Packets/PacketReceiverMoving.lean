import PacketReceiverRaw
import PacketOverflowFrames
import Mathlib.Algebra.MvPolynomial.Monad

namespace RectangularH3.Packet.VariableReceiver
open Matrix MvPolynomial
noncomputable section
variable {P W : Type*} {b c k e n s : ℕ}
abbrev Local (M : P → ℕ) (W : Type*) (n b c : ℕ) :=
  W ⊕ ((Labels M ⊕ Fin n) × (Fin b ⊕ Fin c))

def numerators (M : P → ℕ)
    (Y : Matrix (Fin k) (Fin b) (MvPolynomial W ℂ))
    (Z : Matrix (Fin e) (Fin c) (MvPolynomial W ℂ)) :
    Raw M n k e → MvPolynomial (Local M W n b c) ℂ
  | (t,.inl j) => ∑ i, rename Sum.inl (Y j i) * X (.inr (t,.inl i))
  | (t,.inr j) => ∑ i, rename Sum.inl (Z j i) * X (.inr (t,.inr i))

def value (M : P → ℕ)
    (Y : Matrix (Fin k) (Fin b) (MvPolynomial W ℂ))
    (Z : Matrix (Fin e) (Fin c) (MvPolynomial W ℂ))
    (dy dz : MvPolynomial W ℂ)
    (p : Local M W n b c → ℂ) (j : Raw M n k e) : ℂ :=
  eval p (numerators M Y Z j) /
    eval p (rename Sum.inl (j.2.elim (fun _ => dy) (fun _ => dz)))

theorem local_moving (M : P → ℕ) (Cross : Fin s ↪ Edges M)
    (mid : Labels M ↪ Fin k) (hb : ∀ i, M i≤e) (hn : k*e≤s+n)
    (Y : Matrix (Fin k) (Fin b) (MvPolynomial W ℂ))
    (Z : Matrix (Fin e) (Fin c) (MvPolynomial W ℂ))
    (dy dz : MvPolynomial W ℂ) (w : W → ℂ)
    (hdy : eval w dy ≠ 0) (hdz : eval w dz ≠ 0)
    (hY : Function.Surjective ((Y.map (eval w)).map (fun z => z / eval w dy)).mulVec)
    (hZ : Function.Surjective ((Z.map (eval w)).map (fun z => z / eval w dz)).mulVec) :
    Chart (fun p : Local M W n b c → ℂ =>
      eval p (rename Sum.inl (dy*dz)) ≠ 0 ∧
      Function.Surjective ((productMatrix M Cross).map (eval (value M Y Z dy dz p))).mulVec) := by
  let A := productMatrix M (n:=n) (k:=k) (e:=e) Cross
  let T := fun p : Local M W n b c → ℂ => A.map (eval (value M Y Z dy dz p))
  let F : MvPolynomial (Local M W n b c) ℂ := rename Sum.inl (dy*dz)
  let B := A.map (bind₁ (numerators M Y Z))
  have hclear (p : Local M W n b c → ℂ) (hp : eval p F ≠ 0) :
      B.map (eval p) = Overflow.rowClear (fun _ => eval p F) (T p) := by
    have h : eval p (rename Sum.inl dy) ≠ 0 ∧ eval p (rename Sum.inl dz) ≠ 0 := by
      simpa [F] using hp
    ext i j
    have hEval (Q : MvPolynomial (Raw M n k e) ℂ) :
        eval p (bind₁ (numerators M Y Z) Q) =
          eval (fun i => eval p (numerators M Y Z i)) Q := by
      simpa only [aeval_eq_eval] using (aeval_bind₁ p (numerators M Y Z) Q)
    rcases i with ⟨i,q⟩
    rcases j with j|j <;>
      simp only [B,Matrix.map_apply,hEval,A,productMatrix,map_mul,eval_X,
        Overflow.rowClear,T,F,value,Sum.elim_inl,Sum.elim_inr] <;> field_simp [h.1,h.2]
  obtain ⟨q,hq⟩ := (chart M Cross mid hb hn).ex
  choose u hu using fun i : Labels M ⊕ Fin n => hY (fun j => q (i,.inl j))
  choose v hv using fun i : Labels M ⊕ Fin n => hZ (fun j => q (i,.inr j))
  let z : Local M W n b c → ℂ :=
    Sum.elim w (fun (i,j) => j.elim (u i) (v i))
  have hz : value M Y Z dy dz z = q := by
    funext ⟨i,j⟩
    rcases j with j|j
    · have he := congrFun (hu i) j
      rw [Matrix.mulVec_apply_eq_sum] at he
      simpa [value,numerators,z,eval_rename,map_sum,Matrix.map_apply,
        div_eq_mul_inv,Finset.sum_mul,mul_right_comm,Function.comp_def] using he
    · have he := congrFun (hv i) j
      rw [Matrix.mulVec_apply_eq_sum] at he
      simpa [value,numerators,z,eval_rename,map_sum,Matrix.map_apply,
        div_eq_mul_inv,Finset.sum_mul,mul_right_comm,Function.comp_def] using he
  have hz₀ : eval z F ≠ 0 := by
    simp [F,z,eval_rename,Function.comp_def,hdy,hdz]
  have hz₁ : Function.Surjective (T z).mulVec := by
    simpa only [T,hz] using hq
  exact (Overflow.moving_rank F (fun _ => F) B T hclear z hz₀ (fun _ => hz₀) hz₁).mono
    (fun _ h => ⟨h.1,h.2.2⟩)

#print axioms local_moving
end
end RectangularH3.Packet.VariableReceiver

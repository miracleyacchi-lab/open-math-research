import PathConstruction
/-! §5. A single endomorphism implements all prescribed terminal
columns, regardless of the unequal lengths of the paths. -/
namespace ResearchVerification.Friedland.RectH2.Chain
open Module LinearMap Finset
noncomputable section
set_option maxHeartbeats 1500000
variable {I : Type} [Fintype I] [DecidableEq I] {s : I → ℕ}
abbrev Positions (s : I → ℕ) := (i : I) → Fin (s i+1) → ℂ

def along (s : I → ℕ) (i : I) (k : ℕ) : Positions s :=
  fun j v => if i=j ∧ k=v.val then 1 else 0

def terminalShift (v : I → Positions s) : Module.End ℂ (Positions s) where
  toFun x j u :=
    (if u.val=0 then 0 else x j ⟨u.val-1,by omega⟩) +
      ∑ i, x i (Fin.last (s i)) * v i j u
  map_add' x y := by
    funext j u
    simp only [Pi.add_apply,add_mul,sum_add_distrib]
    split <;> ring
  map_smul' a x := by
    funext j u
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_add,mul_sum, mul_assoc]
    split <;> ring

theorem step_along (v : I → Positions s) (i : I) (k : ℕ) (hk : k < s i) :
    terminalShift v (along s i k)=along s i (k+1) := by
  funext j u
  have h (a : I) : along s i k a (Fin.last (s a))=0 := by
    unfold along
    exact if_neg (by rintro ⟨rfl,h⟩;simp at h;omega)
  simp only [terminalShift,coe_mk,AddHom.coe_mk,h,zero_mul,sum_const_zero,add_zero]
  unfold along
  split_ifs <;> first | rfl | (exfalso; grind)

theorem terminal_along (v : I → Positions s) (i : I) :
    terminalShift v (along s i (s i))=v i := by
  funext j u
  have h (a : I) : along s i (s i) a (Fin.last (s a))=if i=a then 1 else 0 := by
    by_cases ha : i=a
    · subst a;simp [along]
    simp [along,ha]
  have h' : along s i (s i) j ⟨u.val-1,by omega⟩=0 ∨ u.val=0 := by
    by_cases hu : u.val=0
    · exact Or.inr hu
    left
    unfold along
    exact if_neg (by rintro ⟨rfl,hj⟩;simp at hj;omega)
  simp only [terminalShift,coe_mk,AddHom.coe_mk,h,ite_mul,one_mul,zero_mul,sum_ite_eq,mem_univ,if_true]
  rcases h' with h'|h' <;> simp [h']

theorem prescribe (v : I → Positions s) (i : I) :
    (terminalShift v ^ (s i+1)) (along s i 0) = v i := by
  have hp (k : ℕ) (hk : k≤ s i) :
      (terminalShift v ^ k) (along s i 0)=along s i k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ',Module.End.mul_apply,ih (by omega),step_along v i k (by omega)]
  rw [pow_succ',Module.End.mul_apply,hp _ le_rfl,terminal_along]

theorem donor_terminal (v : I → Positions s) (t : ℕ) (i : I) (hs : s i=t+1) :
    (terminalShift v ^ (t+2)) (along s i 0)=v i := by
  rw [show t+2=s i+1 by omega,prescribe]
#print axioms step_along
#print axioms donor_terminal
end
end ResearchVerification.Friedland.RectH2.Chain

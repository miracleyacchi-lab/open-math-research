import FAV24BaselineBoxes2039
import FAV24InitialReceiver2039

open RectangularH3 Matrix
open scoped BigOperators
namespace RectangularH3.FA2039S
noncomputable section
variable {a b c : ℕ}

lemma box_vecMul_left2039 {I : Type*} [Fintype I] (x : Fin a→ℂ)
    (Y : Matrix I (Fin b) ℂ) (v : I→ℂ) (z : Fin c→ℂ) :
    Packet.box x (Matrix.vecMul v Y) z=∑i,v i • Packet.box x (Y i) z := by
  ext p
  rcases p with ⟨i,j,k⟩
  simp only [Packet.box,Matrix.vecMul,dotProduct,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  ring

lemma box_vecMul_right2039 {I : Type*} [Fintype I] (x : Fin a→ℂ)
    (y : Fin b→ℂ) (Z : Matrix I (Fin c) ℂ) (v : I→ℂ) :
    Packet.box x y (Matrix.vecMul v Z)=∑i,v i • Packet.box x y (Z i) := by
  ext p
  rcases p with ⟨i,j,k⟩
  simp only [Packet.box,Matrix.vecMul,dotProduct,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  ring

lemma box_add_left2039 (x : Fin a→ℂ) (y y' : Fin b→ℂ) (z : Fin c→ℂ) :
    Packet.box x (y+y') z=Packet.box x y z+Packet.box x y' z := by
  ext p
  simp [Packet.box,add_mul,mul_add]

/-- Both actual baseline quotient kernels are filled in one submodule.
No quotient direction is added twice; the predecessor C products use the
same physical Y_prev rows plus the own Y_g kernel already available. -/
theorem baseline_kernels2039 {ng np : ℕ}
    (S : Submodule ℂ (Packet.Ambient a b c)) (g : Fin a)
    (U : Matrix (Fin ng) (Fin b) ℂ) (V : Matrix (Fin np) (Fin b) ℂ)
    (Zg : Matrix (Fin ng) (Fin c) ℂ) (Zp : Matrix (Fin np) (Fin c) ℂ)
    (P : Matrix (Fin b) (Fin (b-ng)) ℂ)
    (Q : Matrix (Fin c) (Fin (c-(ng+np))) ℂ)
    (hP : Packet.QuotientSplit U P)
    (hQ : Packet.QuotientSplit
      (fun i j=>Sum.elim (fun t=>Zg t j) (fun t=>Zp t j) (finSumFinEquiv.symm i)) Q)
    (far : Packet.farRank (V*P)) (hk : b-ng≤np)
    (ownY : ∀i w,Packet.box (Packet.axis g) (U i) w∈S)
    (ownZ : ∀i v,Packet.box (Packet.axis g) v (Zg i)∈S)
    (pred : ∀i j,Packet.box (Packet.axis g) (V i) (Zp j)∈S) :
    (∀ v,Matrix.vecMul v P=0→∀ w,Packet.box (Packet.axis g) v w∈S) ∧
    (∀ w,Matrix.vecMul w Q=0→∀ v,Packet.box (Packet.axis g) v w∈S) := by
  classical
  have hY (v : Fin b→ℂ) (h : Matrix.vecMul v P=0) (w : Fin c→ℂ) :
      Packet.box (Packet.axis g) v w∈S := by
    obtain ⟨u,hu⟩ := (hP.exact _).mp h
    rw [←hu,box_vecMul_left2039]
    exact Submodule.sum_mem _ (fun i _=>Submodule.smul_mem _ _ (ownY i w))
  have prevFill (j : Fin np) (v : Fin b→ℂ) :
      Packet.box (Packet.axis g) v (Zp j)∈S := by
    obtain ⟨u,w,eq⟩ := adjacent_owner_cover2039 U V P hP far hk v
    rw [eq,box_add_left2039,box_vecMul_left2039,box_vecMul_left2039]
    exact Submodule.add_mem _ (Submodule.sum_mem _ (fun i _=>Submodule.smul_mem _ _ (ownY i _)))
      (Submodule.sum_mem _ (fun i _=>Submodule.smul_mem _ _ (pred i j)))
  refine ⟨hY,?_⟩
  intro w h v
  obtain ⟨z,hz⟩ := (hQ.exact _).mp h
  let Zall : Matrix (Fin (ng+np)) (Fin c) ℂ :=
    fun i j=>Sum.elim (fun t=>Zg t j) (fun t=>Zp t j) (finSumFinEquiv.symm i)
  change Matrix.vecMul z Zall=w at hz
  rw [←hz,box_vecMul_right2039 (Z:=Zall)]
  apply Submodule.sum_mem _
  intro i _
  apply Submodule.smul_mem _
  cases h' : finSumFinEquiv.symm i with
  | inl j => simpa [Zall,h'] using ownZ j v
  | inr j => simpa [Zall,h'] using prevFill j v

#print axioms baseline_kernels2039
end
end RectangularH3.FA2039S

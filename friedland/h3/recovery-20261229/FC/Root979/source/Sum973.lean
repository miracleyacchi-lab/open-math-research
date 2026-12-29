import Upper957
namespace RectangularH3.PaperPencil
open Matrix Module LinearMap Submodule MvPolynomial RectangularH3.SharedSpine
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 14000000
set_option maxRecDepth 64000
theorem steep973 {v:ℕ→ℕ} (last:v 9=0) (one:v 1=1511)
    (mono:∀j<10,v (j+1)≤v j)
    (dec:∀j<9,v (j+1)-v (j+2)≤v j-v (j+1)) :
    100≤v 1-v 2 := by
  have d1:=dec 1 (by decide)
  have m1:=mono 1 (by decide)
  have d2:=dec 2 (by decide)
  have m2:=mono 2 (by decide)
  have d3:=dec 3 (by decide)
  have m3:=mono 3 (by decide)
  have d4:=dec 4 (by decide)
  have m4:=mono 4 (by decide)
  have d5:=dec 5 (by decide)
  have m5:=mono 5 (by decide)
  have d6:=dec 6 (by decide)
  have m6:=mono 6 (by decide)
  have d7:=dec 7 (by decide)
  have m7:=mono 7 (by decide)
  have d8:=dec 8 (by decide)
  have m8:=mono 8 (by decide)
  simp only [Nat.reduceAdd] at *
  omega

theorem sum973 {v H P:ℕ→ℕ} (last:v 9=0) (one:v 1=1511)
    (mono:∀j<10,v (j+1)≤v j)
    (dec:∀j<9,v (j+1)-v (j+2)≤v j-v (j+1))
    (amount:∀j,0<j→j<9→0<v j→j*2≤H j)
    (base:H 0=0)
    (first:(v 1-v 2)*18+P 1<P 0)
    (step:∀j,j<9→ (v (j+1)-v (j+2))*18 + (v j-v (j+1)-(v (j+1)-v (j+2)))*H j+P (j+1)≤P j)
    (cap:P 0≤30220) : False := by
  let f (j:ℕ):=(v (j+1)-v (j+2))*18 + (v j-v (j+1)-(v (j+1)-v (j+2)))*H j
  have strict (n:ℕ) (hn:n+1≤9) : ∑j∈Finset.range (n+1),f j + P (n+1)<P 0:=by
    induction n with
    | zero=> simpa only [Nat.reduceAdd,Finset.sum_range_one,f,base,mul_zero,add_zero] using first
    | succ n ih=>
      rw [Finset.sum_range_succ,add_assoc]
      exact lt_of_le_of_lt (Nat.add_le_add_left (step _ hn) _) (ih (by omega))
  have low:∀j<9,v (j+1)-v (j+2)<v j-v (j+1)→j*2≤H j:=by
    intro j hj h
    by_cases z:j=0
    · subst j;omega
    exact amount j (by omega) hj (by omega)
  have h:(∑j∈Finset.range 9,f j)+P 9 < P 0:=strict 8 le_rfl
  have high:∑j∈Finset.range 9,f j≤30219:=by omega
  have t:=paper_terminal_weighted49_true_drops0031 9 18 2 30219 v H mono last dec low high
  omega
#print axioms sum973
end
end RectangularH3.PaperPencil

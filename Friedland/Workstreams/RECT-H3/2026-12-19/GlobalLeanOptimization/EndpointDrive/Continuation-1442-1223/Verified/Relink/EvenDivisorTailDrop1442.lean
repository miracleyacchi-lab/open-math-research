import EvenDivisorOrdinaryDrop1405
import EvenDivisorOneDrop1405
import EvenDivisorLineResidual1405
namespace RectangularH3.EvenDivisor
open Matrix
open scoped BigOperators Matrix

/-- The actual two ordinary conditions contain the first one; keeping
both cannot cost less rank than the one-row elimination. -/
theorem usual_two_ker_le_one1442 {V W:Type*}
    [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    [AddCommGroup W] [Module ℂ W] {k:ℕ}
    (D:Submodule ℂ (V→ₗ[ℂ] (Fin k→ℂ)))
    (P Q:W→ₗ[ℂ] (Fin k→ℂ)) (x:V) (y:W) :
    Module.finrank ℂ (LinearMap.ker (usualTwoConditions1405 D P Q x y))≤
      Module.finrank ℂ (LinearMap.ker (ordinaryFirstCondition1405 D P x y)) := by
  apply Submodule.finrank_mono
  intro F h
  change ordinaryFirstCondition1405 D P x y F=0
  have hh := congrFun (LinearMap.mem_ker.mp h) (0:Fin 2)
  exact hh

/-- V24 §6.160 actual finite iteration.  Prefix maximality says that the
chosen next pair leaves no larger solution space than any candidate
pair at the same current D.  The normal-row spans and general-position
third factors are required on the actual prefixes.  The theorem
consumes those geometric facts; it does not assume an abstract
two-drop conclusion or a rank-one alternative. -/
theorem ordinary_tail_elimination1442 {V W:Type*}
    [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    [AddCommGroup W] [Module ℂ W] {k l m N:ℕ} (hk:0<k)
    (P Q:W→ₗ[ℂ] (Fin k→ℂ)) (hP:Function.Surjective P)
    (hPQ:∀ c:ℂ,Function.Surjective (Q-c • P))
    (D:ℕ→Submodule ℂ (V→ₗ[ℂ] (Fin k→ℂ)))
    (hV:Module.finrank ℂ V=l)
    (z:∀ j:ℕ,Fin (m+j)→V) (y:∀ j:ℕ,Fin (m+j)→W)
    (hTests:∀ j≤N,∀ (F:D j) i,
      dotProduct (F.val (z j i)) (P (y j i))=0 ∧
      dotProduct (F.val (z j i)) (Q (y j i))=0)
    (hSpan:∀ j≤N, ∀ T:Finset (Fin (m+j)), T.card=(k+1)/2 →
      ∀ u:Fin k→ℂ, (∀ i∈T,dotProduct u (P (y j i))=0 ∧
        dotProduct u (Q (y j i))=0) → u=0)
    (hGP:∀ j≤N, ∀ T:Finset (Fin (m+j)), T.card≤l →
      LinearIndependent ℂ (fun i:T=>z j i.val))
    (hN:l+(k-1)/2≤m+N)
    (hInit:Module.finrank ℂ (D 0)≤2*N)
    (hMax:∀ j<N,∀ x y,
      Module.finrank ℂ (D (j+1))≤
      Module.finrank ℂ (LinearMap.ker (usualTwoConditions1405 (D j) P Q x y))) :
    D N=⊥ := by
  have hstep (j:ℕ) (hj:j<N) (hD:Module.finrank ℂ (D j)≤2*(N-j)) :
      Module.finrank ℂ (D (j+1))≤2*(N-(j+1)) := by
    by_cases hz:Module.finrank ℂ (D j)=0
    · have hh:=hMax j hj 0 0
      have hle:Module.finrank ℂ (LinearMap.ker (usualTwoConditions1405 (D j) P Q 0 0))≤
          Module.finrank ℂ (D j) := Submodule.finrank_le _
      omega
    by_cases hn:Module.finrank ℂ (D j)≤N-j
    · obtain ⟨x0,y0,hd⟩:=ordinary_one_drop1405 (D j) P hP (by omega)
      have hh:=hMax j hj x0 y0
      have he:=usual_two_ker_le_one1442 (D j) P Q x0 y0
      omega
    · have h2:2≤Module.finrank ℂ (D j) := by omega
      have hex:∃ (F G:D j) (x:V) (i t:Fin k),
          F.val x i*G.val x t-F.val x t*G.val x i≠0 := by
        by_contra! hNo
        have hb:=no_two_values_residual_bound1405 hk (D j) hV h2 hNo
          P Q (z j) (y j) (hTests j (by omega)) (hSpan j (by omega))
          (hGP j (by omega)) (N:=N-j) (by omega)
        omega
      obtain ⟨F,G,x,i,t,hh⟩:=hex
      obtain ⟨y0,_,hd⟩:=ordinary_two_drop1405 (D j) P Q hP hPQ F G x i t hh
      have hle:=hMax j hj x y0
      omega
  have hall:∀ j≤N,Module.finrank ℂ (D j)≤2*(N-j) := by
    intro j hj
    induction j with
    | zero =>simpa using hInit
    | succ j ih=>exact hstep j (by omega) (ih (by omega))
  apply Submodule.finrank_eq_zero.mp
  have h:=hall N le_rfl
  omega
#print axioms usual_two_ker_le_one1442
#print axioms ordinary_tail_elimination1442
end RectangularH3.EvenDivisor

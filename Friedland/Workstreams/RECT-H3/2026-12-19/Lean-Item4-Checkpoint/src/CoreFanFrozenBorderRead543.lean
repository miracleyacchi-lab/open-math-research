import CoreFanFrozenBorderWord542

namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial LinearMap RectangularH3.Contact
noncomputable section

theorem frozen_word_stack_eval543 {a b c r : ℕ} {σ : Type*}
    (e : Arm293 a b c r → σ) (f : Fiber293 a b c → MvPolynomial σ ℂ) (x : σ → ℂ) :
    let u := x ∘ e
    let m := literalMarkOf294 u
    let T := slices293 (fun p => eval x (f p))
    (extendedStack308 e f).map (eval x) =
      frozenWordStack542 (fun i => (pairPoly300 (c:=c) i).map (eval u))
        T (T*(Matrix.of m.z).transpose) := by
  classical
  dsimp only
  let u := x ∘ e
  let m := literalMarkOf294 u
  let T := slices293 (fun p => eval x (f p))
  let Z := (Matrix.of m.z).transpose
  let P (i : Fin r) := (pairPoly300 (c:=c) i).map (eval u)
  let g : Fiber293 a b c → MvPolynomial (Arm293 a b c r) ℂ := fun p => C (eval x (f p))
  have hTest (i : Fin r) : (contactTests300 i g).map (eval u)=T.transpose*P i := by
    rw [contactTests300,Matrix.map_mul]
    congr 1
    apply Matrix.ext
    intro j k
    simp [g,T,slices293]
  have hHess (i : Fin r) : (hessianPoly300 i g).map (eval u)=
      Matrix.of (fun s t => match s,t with
        | .inl j,.inr k | .inr k,.inl j => (T*Z) (j,k) i
        | _,_ => 0) := by
    apply Matrix.ext
    intro s t
    cases s <;> cases t <;>
      simp [hessianPoly300,g,T,Z,m,slices293,Matrix.mul_apply,literalMarkOf294,
        Matrix.map_apply,u]
  have hBorder (i : Fin r) : (literalBorder300 i g).map (eval u)=
      frozenWordBorder542 (P i) T ((T*Z).col i) := by
    rw [literal_border_eval300,hTest,hHess]
    rfl
  rw [extendedStack_eval308]
  apply Matrix.ext
  rintro ⟨i,v⟩ (⟨j,w⟩|j)
  · by_cases h : i=j
    · subst j
      simpa only [stackBorder302,frozenWordStack542,Matrix.map_apply,Matrix.of_apply,if_true]
        using congrFun (congrFun (hBorder i) v) w
    · simp [stackBorder302,frozenWordStack542,Matrix.map_apply,h]
  · simp [stackBorder302,frozenWordStack542,Matrix.map_apply]

#print axioms frozen_word_stack_eval543
end
end RectangularH3.FortyEight.SmallWide

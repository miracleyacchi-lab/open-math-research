import Target
namespace RectangularH3.WidthStep
open Matrix MvPolynomial
open scoped BigOperators

abbrev Ten (A B C : Type*) := A×B×C
abbrev Arms (E A B C : Type*) := E×(A⊕(B⊕C))

/-- Literal tangent, with arbitrary finite index types so that the two
new axes are literal disjoint unions. -/
def tangent1140 {R A B C E : Type*} [Semiring R]
    [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (x : E→A→R) (y : E→B→R) (z : E→C→R) :
    Matrix (Ten A B C) (Arms E A B C) R :=
  fun (i,j,k) (e,s) => match s with
    | .inl h => if h=i then y e j*z e k else 0
    | .inr (.inl h) => if h=j then x e i*z e k else 0
    | .inr (.inr h) => if h=k then x e i*y e j else 0

theorem tangent_map1140 {R S A B C E : Type*} [Semiring R] [Semiring S]
    [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (f : R→+*S) (x : E→A→R) (y : E→B→R) (z : E→C→R) :
    (tangent1140 x y z).map f = tangent1140 (fun e i=>f (x e i))
      (fun e j=>f (y e j)) (fun e k=>f (z e k)) := by
  ext ⟨i,j,k⟩ ⟨e,s|s|s⟩ <;> simp only [Matrix.map_apply,tangent1140] <;> split <;> simp

theorem tangent_action1140 {R A B C E : Type*} [CommSemiring R]
    [Fintype A] [Fintype B] [Fintype C] [Fintype E]
    [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (x : E→A→R) (y : E→B→R) (z : E→C→R) (q : Arms E A B C→R)
    (i : A) (j : B) (k : C) :
    (tangent1140 x y z).mulVec q (i,j,k) =
      ∑ e, (q (e,.inl i)*(y e j*z e k) +
        x e i*(q (e,.inr (.inl j))*z e k) + x e i*(y e j*q (e,.inr (.inr k)))) := by
  change (∑ s : Arms E A B C, tangent1140 x y z (i,j,k) s * q s) = _
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro e _
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp [tangent1140,ite_mul,Finset.sum_ite_eq']
  ring

abbrev Plus (B : Type*) := B⊕Fin 2
abbrev NewTen (A B C : Type*) :=
  A×((B×Fin 2)⊕((Fin 2×C)⊕(Fin 2×Fin 2)))
abbrev AllArms (E A B C : Type*) := Arms (E⊕A) A (Plus B) (Plus C)
abbrev FullRaw (E A B C : Type*) :=
  (E×A)⊕((E×B)⊕((E×C)⊕((A×B)⊕(A×C))))

def newTenEmbed1140 {A B C : Type*} : NewTen A B C→Ten A (Plus B) (Plus C)
  | (i,.inl (j,k)) => (i,.inl j,.inr k)
  | (i,.inr (.inl (j,k))) => (i,.inr j,.inl k)
  | (i,.inr (.inr (j,k))) => (i,.inr j,.inr k)

noncomputable def rawX1140 {E A B C : Type*} [DecidableEq A] :
    E⊕A→A→MvPolynomial (FullRaw E A B C) ℂ
  | .inl e,i => X (.inl (e,i))
  | .inr j,i => if j=i then 1 else 0

noncomputable def rawY1140 {E A B C : Type*} (s : A→ℂ) :
    E⊕A→Plus B→MvPolynomial (FullRaw E A B C) ℂ
  | .inl e,.inl j => X (.inr (.inl (e,j)))
  | .inl _,.inr _ => 0
  | .inr i,.inl j => X (.inr (.inr (.inr (.inl (i,j)))))
  | .inr i,.inr j => if j=0 then 1 else MvPolynomial.C (s i)

noncomputable def rawZ1140 {E A B C : Type*} (s : A→ℂ) :
    E⊕A→Plus C→MvPolynomial (FullRaw E A B C) ℂ
  | .inl e,.inl j => X (.inr (.inr (.inl (e,j))))
  | .inl _,.inr _ => 0
  | .inr i,.inl j => X (.inr (.inr (.inr (.inr (i,j)))))
  | .inr i,.inr j => if j=0 then 1 else MvPolynomial.C (s i)

noncomputable def fullTangent1140 {E A B C : Type*}
    [DecidableEq A] [DecidableEq B] [DecidableEq C] (s : A→ℂ) :
    Matrix (Ten A (Plus B) (Plus C)) (AllArms E A B C)
      (MvPolynomial (FullRaw E A B C) ℂ) :=
  tangent1140 rawX1140 (rawY1140 s) (rawZ1140 s)

noncomputable def quotientTangent1140 {E A B C : Type*}
    [DecidableEq A] [DecidableEq B] [DecidableEq C] (s : A→ℂ) :
    Matrix (NewTen A B C) (AllArms E A B C) (MvPolynomial (FullRaw E A B C) ℂ) :=
  (fullTangent1140 s).submatrix newTenEmbed1140 id

noncomputable def oldTangent1140 {E A B C : Type*}
    [DecidableEq A] [DecidableEq B] [DecidableEq C] :
    Matrix (Ten A B C) (Arms E A B C) (MvPolynomial (FullRaw E A B C) ℂ) :=
  tangent1140 (fun e i=>X (.inl (e,i))) (fun e j=>X (.inr (.inl (e,j))))
    (fun e k=>X (.inr (.inr (.inl (e,k)))))

/-- Exact zero extension of old velocities. -/
def liftOld1140 {E A B C : Type*} (q : Arms E A B C→ℂ) :
    AllArms E A B C→ℂ
  | (.inl e,.inl i) => q (e,.inl i)
  | (.inl e,.inr (.inl (.inl j))) => q (e,.inr (.inl j))
  | (.inl e,.inr (.inr (.inl k))) => q (e,.inr (.inr k))
  | _ => 0

/-- Old velocities in the full map produce the old tensor and exactly
zero on every new row. This is independent of the actual old witness. -/
theorem liftOld_action1140 {E A B C : Type*}
    [Fintype E] [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (s : A→ℂ) (v : FullRaw E A B C→ℂ)
    (q : Arms E A B C→ℂ) (i : A) (j : Plus B) (k : Plus C) :
    ((fullTangent1140 s).map (eval v)).mulVec (liftOld1140 q) (i,j,k) =
      match j,k with
      | .inl b,.inl c => (oldTangent1140.map (eval v)).mulVec q (i,b,c)
      | _,_ => 0 := by
  rw [fullTangent1140,tangent_map1140,tangent_action1140,Fintype.sum_sum_type]
  rcases j with j|j <;> rcases k with k|k
  · change _=(oldTangent1140.map (eval v)).mulVec q (i,j,k)
    rw [oldTangent1140,tangent_map1140,tangent_action1140]
    simp [liftOld1140,rawX1140,rawY1140,rawZ1140]
  all_goals simp [liftOld1140,rawX1140,rawY1140,rawZ1140]

theorem quotient_action1140 {E A B C : Type*}
    [Fintype E] [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (s : A→ℂ) (v : FullRaw E A B C→ℂ)
    (q : AllArms E A B C→ℂ) (k : NewTen A B C) :
    ((quotientTangent1140 s).map (eval v)).mulVec q k =
      ((fullTangent1140 s).map (eval v)).mulVec q (newTenEmbed1140 k) := rfl

/-- Actual same-raw full tangent, not the direct sum of two independent
configurations. The new block is hit first, then old velocities repair
only the old coordinates. -/
theorem full_actual_of_old_quotient1140 {E A B C : Type*}
    [Fintype E] [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (s : A→ℂ) (v : FullRaw E A B C→ℂ)
    (hO : Function.Surjective (oldTangent1140.map (eval v)).mulVec)
    (hN : Function.Surjective ((quotientTangent1140 s).map (eval v)).mulVec) :
    Function.Surjective ((fullTangent1140 s).map (eval v)).mulVec := by
  intro T
  let M := (fullTangent1140 s).map (eval v)
  obtain ⟨q,hq⟩ := hN (fun k=>T (newTenEmbed1140 k))
  obtain ⟨p,hp⟩ := hO (fun (i,j,k)=>T (i,.inl j,.inl k)-M.mulVec q (i,.inl j,.inl k))
  refine ⟨liftOld1140 p+q,?_⟩
  rw [Matrix.mulVec_add]
  funext ⟨i,j,k⟩
  change M.mulVec (liftOld1140 p) (i,j,k) + M.mulVec q (i,j,k)=T (i,j,k)
  change ((fullTangent1140 s).map (eval v)).mulVec (liftOld1140 p) (i,j,k) + M.mulVec q (i,j,k)=T (i,j,k)
  rw [liftOld_action1140]
  rcases j with j|j <;> rcases k with k|k
  · dsimp only
    rw [congrFun hp (i,j,k)]
    exact sub_add_cancel _ _
  · have hh := congrFun hq (i,.inl (j,k))
    rw [quotient_action1140] at hh
    dsimp only [newTenEmbed1140] at hh
    simpa only [zero_add] using hh
  · have hh := congrFun hq (i,.inr (.inl (j,k)))
    rw [quotient_action1140] at hh
    dsimp only [newTenEmbed1140] at hh
    simpa only [zero_add] using hh
  · have hh := congrFun hq (i,.inr (.inr (j,k)))
    rw [quotient_action1140] at hh
    dsimp only [newTenEmbed1140] at hh
    simpa only [zero_add] using hh

#print axioms tangent_map1140
#print axioms tangent_action1140
#print axioms liftOld_action1140
#print axioms quotient_action1140
#print axioms full_actual_of_old_quotient1140
end RectangularH3.WidthStep

import ResearchVerification.Friedland.SquareH2.SimplifiedSubmissionProjectedHead

/-! The two border pivots of adapted-factor-border, section 2. -/
namespace ResearchVerification.Friedland.SquareH2.ProjectedBorder
open Matrix LiteralParameterGlue LiteralAdaptedEquations ProjectedHead
open scoped BigOperators

variable {K : Type} [Field K] {a q h k : ℕ} {D : Data K a q h k} {b : Fin q}
abbrev Edge (h : ℕ) := Unit ⊕ (Fin h ⊕ Fin h)
abbrev Border (K : Type) (a h : ℕ) := Edge h × Fin a → K
abbrev MixedRow (k : ℕ) := Fin k × (Fin 2 ⊕ Fin 2)
abbrev Core (K : Type) (a h : ℕ) := Fin (nc a h) → K
abbrev freeCount (a h : ℕ) := 2*h+2-a

def getBorder (M : ShortForm K a h) : Border K a h
  | (.inl _,p) => M p (.inl ()) (.inl ())
  | (.inr (.inl j),p) => M p (.inl ()) (.inr j)
  | (.inr (.inr i),p) => M p (.inr i) (.inl ())

def fill (_C : Chart D b) (v : Core K a h) (z : Border K a h) : ShortForm K a h
  | p,.inl _,.inl _ => z (.inl (),p)
  | p,.inl _,.inr j => z (.inr (.inl j),p)
  | p,.inr i,.inl _ => z (.inr (.inr i),p)
  | p,.inr i,.inr j => ∑ l, firstMatrix D b p l * v (crCode (l,i,j))

def coeff (x y : AxisP h → K) : Edge h → K
  | .inl _ => x (.inl ()) * y (.inl ())
  | .inr (.inl j) => x (.inl ()) * y (.inr j)
  | .inr (.inr i) => x (.inr i) * y (.inl ())

def weightRow (C : Chart D b) (p : Fin a) (u w : LA h → K) : Edge h → K :=
  coeff (project (C.i p) (pureY D b p) u) (project (C.j p) (pureZ D b p) w)

theorem expand (C : Chart D b) (v : Core K a h) (z : Border K a h)
    (p : Fin a) (u w : LA h → K) :
    test C p u w (fill C v z p) =
      (∑ j, weightRow C p u w j * z (j,p)) + test C p u w (fill C v 0 p) := by
  simp only [test, pairEval, Fintype.sum_sum_type, Fintype.sum_unique, weightRow,
    coeff, fill, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero,
    mul_zero, zero_add, Finset.mul_sum, mul_add, Finset.sum_add_distrib]
  simp only [mul_left_comm, mul_comm]
  ring

def radial (C : Chart D b) (p : Fin a) : Matrix (Fin a) (Edge h) K :=
  fun t => weightRow C p (pureY D b t) (pureZ D b t)

def radialCore (C : Chart D b) (v : Core K a h) (tp : Fin a × Fin a) : K :=
  test C tp.2 (pureY D b tp.1) (pureZ D b tp.1) (fill C v 0 tp.2)

def mixedArgs (D : Data K a q h k) : MixedRow k → (LA h → K) × (LA h → K)
  | (t,.inl l) => (Pi.single (.inl l) 1,markZ D t)
  | (t,.inr l) => (markY D t,Pi.single (.inl l) 1)

def mixMat (C : Chart D b) (e : Fin k → Fin a) :
    Matrix (MixedRow k) (Edge h × Fin a) K :=
  fun t j => C.U (e t.1) j.2 * weightRow C j.2 (mixedArgs D t).1 (mixedArgs D t).2 j.1

def mixCore (C : Chart D b) (e : Fin k → Fin a) (v : Core K a h) (t : MixedRow k) : K :=
  mixed C (fill C v 0) (e t.1) (mixedArgs D t).1 (mixedArgs D t).2

theorem fill_eq {C : Chart D b} {e : Fin k → Fin a} {M : ShortForm K a h}
    {v : Core K a h} (H : Rows C e v M) : fill C v (getBorder M) = M := by
  funext p i j
  rcases i with _|i <;> rcases j with _|j
  · rfl
  · rfl
  · rfl
  · exact (H.core p i j).symm

theorem equal_radial (C : Chart D b) (p : Fin a) (M : AxisP h → AxisP h → K) :
    test C p (pureY D b p) (pureZ D b p) M = 0 := by
  have hz : project (C.i p) (pureY D b p) (pureY D b p) = 0 := by
    funext i
    simp [project,cut,C.yp p]
  simp [test,hz,pairEval]

theorem linear_radial {C : Chart D b} {e : Fin k → Fin a} {M : ShortForm K a h}
    {v : Core K a h} (H : Rows C e v M) :
    blockDiagonal (radial C) *ᵥ getBorder M = - radialCore C v := by
  funext ⟨t,p⟩
  have hr : test C p (pureY D b t) (pureZ D b t) (M p)=0 := by
    by_cases he : t=p
    · subst t
      exact equal_radial C p _
    · exact H.radial p t he
  have hx := expand C v (getBorder M) p (pureY D b t) (pureZ D b t)
  rw [fill_eq H,hr] at hx
  change (∑ j, blockDiagonal (radial C) (t,p) j * getBorder M j) = _
  rw [Fintype.sum_prod_type]
  simp only [blockDiagonal_apply',ite_mul,zero_mul,Finset.sum_ite_eq,
    Finset.mem_univ,if_true]
  exact eq_neg_of_add_eq_zero_left hx.symm

theorem linear_mixed {C : Chart D b} {e : Fin k → Fin a} {M : ShortForm K a h}
    {v : Core K a h} (H : Rows C e v M) :
    mixMat C e *ᵥ getBorder M = - mixCore C e v := by
  funext t
  have hr : mixed C M (e t.1) (mixedArgs D t).1 (mixedArgs D t).2=0 := by
    rcases t with ⟨i,l|l⟩
    · exact H.y i l
    · exact H.z i l
  apply eq_neg_of_add_eq_zero_left
  rw [← hr]
  change (∑ j, mixMat C e t j * getBorder M j)+_=_
  rw [Fintype.sum_prod_type_right]
  unfold mixCore mixed
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  have hx := expand C v (getBorder M) p (mixedArgs D t).1 (mixedArgs D t).2
  rw [fill_eq H] at hx
  rw [hx,mul_add,Finset.mul_sum]
  simp only [mixMat,mul_assoc]

/-- A rank witness at each of the two eliminations. All identities concern
the actual coefficient matrices. No residual rank is assumed here. -/
structure Pivots (C : Chart D b) (e : Fin k → Fin a) where
  P : Fin a → Matrix (Edge h) (Fin a) K
  N : Fin a → Matrix (Edge h) (Fin (freeCount a h)) K
  F : Fin a → Matrix (Fin (freeCount a h)) (Edge h) K
  first : ∀ p, P p * radial C p + N p * F p = 1
  T : Matrix (Fin (freeCount a h) × Fin a) (MixedRow k) K
  second : T * (mixMat C e * blockDiagonal N) = 1

section Algebra
variable {X Y Z W : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype W]
  [DecidableEq X] [DecidableEq Z]

theorem two_stage (A : Matrix Y X K) (B : Matrix W X K)
    (P : Matrix X Y K) (N : Matrix X Z K) (F : Matrix Z X K) (T : Matrix Z W K)
    (hP : P*A+N*F=1) (hT : T*(B*N)=1)
    (x : X → K) (u : Y → K) (w : W → K)
    (ha : A *ᵥ x = -u) (hb : B *ᵥ x = -w) :
    x = N *ᵥ (T *ᵥ (B *ᵥ (P *ᵥ u) - w)) - P *ᵥ u := by
  have hx := congrArg (fun M : Matrix X X K => M *ᵥ x) hP
  rw [add_mulVec,← mulVec_mulVec,← mulVec_mulVec,ha,mulVec_neg,one_mulVec] at hx
  have hz : N *ᵥ (F *ᵥ x) = x + P *ᵥ u := by
    rw [← sub_eq_iff_eq_add]
    rw [sub_eq_add_neg,add_comm]
    exact hx
  have hw : (B*N) *ᵥ (F *ᵥ x) = B *ᵥ (P *ᵥ u) - w := by
    rw [← mulVec_mulVec,hz,mulVec_add,hb]
    abel
  rw [← hw,mulVec_mulVec _ T,hT,one_mulVec,hz,add_sub_cancel_right]

end Algebra

variable {C : Chart D b} {e : Fin k → Fin a}

def recover (S : Pivots C e) (v : Core K a h) : Border K a h :=
  let y := blockDiagonal S.P *ᵥ radialCore C v
  blockDiagonal S.N *ᵥ (S.T *ᵥ (mixMat C e *ᵥ y - mixCore C e v)) - y

theorem forced (S : Pivots C e) {M : ShortForm K a h} {v : Core K a h}
    (H : Rows C e v M) : M = fill C v (recover S v) := by
  have hP : blockDiagonal S.P * blockDiagonal (radial C) +
      blockDiagonal S.N * blockDiagonal S.F = 1 := by
    rw [← blockDiagonal_mul,← blockDiagonal_mul,← blockDiagonal_add]
    have heq : (fun p => S.P p * radial C p) + (fun p => S.N p * S.F p) = 1 :=
      funext S.first
    rw [heq, blockDiagonal_one]
  have hz : getBorder M = recover S v :=
    two_stage _ _ _ _ _ _ hP S.second _ _ _ (linear_radial H) (linear_mixed H)
  rw [← hz,fill_eq H]

theorem recover_zero (S : Pivots C e) : recover S 0 = 0 := by
  have he : fill C 0 0 = 0 := by
    funext p i j
    rcases i with _|i <;> rcases j with _|j <;> simp [fill]
  have hr : radialCore C 0 = 0 := by
    funext i
    simp [radialCore,he,test,pairEval]
  have hm : mixCore C e 0 = 0 := by
    funext i
    simp [mixCore,he,mixed,test,pairEval]
  simp [recover,hr,hm]

theorem rows_zero (S : Pivots C e) {M : ShortForm K a h}
    (H : Rows C e 0 M) : M=0 := by
  rw [forced S H,recover_zero]
  funext p i j
  rcases i with _|i <;> rcases j with _|j <;> simp [fill]

local instance primeInst : Fact (Nat.Prime 1009) := ⟨CompactElimination1009.prime1009⟩

theorem bounded_of_core (a m q h k : ℕ) (ha : 2 ≤ a)
    (hm : m=q*2+h) (hr : SquareWidthAnchors.expected a m=q*a+k)
    (A : Data ℤ a q h k)
    (C : ∀ b, Chart (mapData (Int.castRingHom (ZMod 1009)) A) b)
    (e : Fin k → Fin a) (he : CoordinateMarks (mapData (Int.castRingHom (ZMod 1009)) A) e)
    (S : ∀ b, Pivots (C b) e)
    (hcore : ∀ v, (coreMatrix (mapData (Int.castRingHom (ZMod 1009)) A)).mulVec v=0 →
      (∀ b, Rows (C b) e v (fill (C b) v (recover (S b) v))) → v=0) :
    SquareWidthAnchors.BoundedSquare a m := by
  apply bounded_of_rows a m q h k ha hm hr A C e he
  intro v M hv hM
  have h0 : v = 0 := by
    apply hcore v hv
    intro b
    rw [← forced (S b) (hM b)]
    exact hM b
  subst v
  exact ⟨rfl,fun b => rows_zero (S b) (hM b)⟩

#print axioms expand
#print axioms linear_radial
#print axioms linear_mixed
#print axioms two_stage
#print axioms forced
#print axioms recover_zero
#print axioms rows_zero
#print axioms bounded_of_core
end ResearchVerification.Friedland.SquareH2.ProjectedBorder

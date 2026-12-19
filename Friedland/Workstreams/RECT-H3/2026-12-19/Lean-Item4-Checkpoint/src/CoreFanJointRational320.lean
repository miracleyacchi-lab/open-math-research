import CoreFanJointSource311
import CoreFanJointDenom318

namespace RectangularH3.FortyEight.SmallWide
open MvPolynomial Matrix
open scoped BigOperators
noncomputable section
variable {G : Type} [Fintype G] [DecidableEq G]
variable {n q R : G → ℕ} {p k s B h : ℕ} {σ : Type}

abbrev JointVars320 (mark : Fin k ↪ Fin p) (s h B : ℕ) (σ : Type) :=
  σ ⊕ (Slot301 mark (s:=s) (h:=h) × Fin B)

def jointCoreCoeff320 (W : Matrix (Out149 q) (PairIndex156 n p) (MultiP290 σ))
    (w : Fin B ≃ Col149 n) (i : Fin p) (d : Out149 q) (b : Fin B) : MultiP290 σ :=
  W d (i,w b)

def jointScalarPoly320 (mark : Fin k ↪ Fin p)
    (W : Matrix (Out149 q) (PairIndex156 n p) (MultiP290 σ))
    (w : Fin B ≃ Col149 n) (incl : Fin h ↪ Fin p) (lam : ℂ)
    (a : ReserveNonmark192 mark s) (d : Out149 q) :
    MvPolynomial (JointVars320 mark s h B σ) ℂ :=
  ∑ i : Fin h, ∑ b : Fin B,
    (rename Sum.inl (match a with
      | .inl _ => 0
      | .inr x => jointCoreCoeff320 W w x.val.1 d b) +
    C lam * rename Sum.inl (jointCoreCoeff320 W w (incl i) d b)) * X (.inr ((a,i),b))

omit [DecidableEq G] in
theorem jointScalar_eval320 (mark : Fin k ↪ Fin p)
    (W : Matrix (Out149 q) (PairIndex156 n p) (MultiP290 σ))
    (w : Fin B ≃ Col149 n) (incl : Fin h ↪ Fin p) (lam : ℂ)
    (u : JointVars320 mark s h B σ → ℂ) (a : ReserveNonmark192 mark s) (d : Out149 q) :
    let F (i : Fin p) : Matrix (Out149 q) (Fin B) ℂ :=
      fun d b => (W.map (eval (u ∘ Sum.inl))) d (i,w b)
    eval u (jointScalarPoly320 mark W w incl lam a d) =
      (fanScalarVelocity281 lam (fun i => F (incl i)) (baseScalarRow197 F)
        (fun a ib => u (.inr ((a,ib.1),ib.2)))) a d := by
  classical
  dsimp only
  rcases a with a | x <;>
    simp [jointScalarPoly320,jointCoreCoeff320,eval_rename,fanScalarVelocity281,
      baseScalarRow197,Matrix.mulVec,dotProduct,Fintype.sum_prod_type]

omit [DecidableEq G] in
theorem jointScalar_vertical320 (mark : Fin k ↪ Fin p)
    (W : Matrix (Out149 q) (PairIndex156 n p) (MultiP290 σ))
    (w : Fin B ≃ Col149 n) (incl : Fin h ↪ Fin p) (lam : ℂ) (z : σ → ℂ)
    (v u : ReserveNonmark192 mark s → Fin h × Fin B → ℂ)
    (a : ReserveNonmark192 mark s) (d : Out149 q) :
    let F (i : Fin p) : Matrix (Out149 q) (Fin B) ℂ :=
      fun d b => (W.map (eval z)) d (i,w b)
    HasDerivAt
      (fun t : ℂ => eval (Sum.elim z (fun b => (v+t • u) b.1.1 (b.1.2,b.2)))
        (jointScalarPoly320 mark W w incl lam a d))
      (fanScalarVelocity281 lam (fun i => F (incl i)) (baseScalarRow197 F) u a d) 0 := by
  dsimp only
  let F (i : Fin p) : Matrix (Out149 q) (Fin B) ℂ := fun d b => (W.map (eval z)) d (i,w b)
  have H := reserve_scalar_slot_partial301 mark (fun i => F (incl i)) (baseScalarRow197 F) lam v u a d
  have he : (fun t : ℂ => eval (Sum.elim z (fun b => (v+t • u) b.1.1 (b.1.2,b.2)))
        (jointScalarPoly320 mark W w incl lam a d)) =
      (fun t => fanScalarVelocity281 lam (fun i => F (incl i)) (baseScalarRow197 F) (v+t • u) a d) := by
    funext t
    rw [jointScalar_eval320]
    rfl
  rw [he]
  exact H

abbrev JointGraph320 (p : ℕ) (n q : G → ℕ) :=
  Fin p × Col149 n × Out149 q

theorem joint_graph_read320 (D : Blocks149 n q R p)
    (P : Fin p → Matrix (Col149 n) (Out149 q) ℂ)
    (W : Matrix (Out149 q) (PairIndex156 n p) (MultiP290 σ))
    (h0 : multiZero290 W = flatCore156 (seedCore156 D))
    (z : σ → ℂ) (t : JointGraph320 p n q) :
    let i := t.1
    let A := markedMatrix156 W i
    let Dg := if i.val < k then multiGraphDenom292 A (P i) else 1
    let Ng := if i.val < k then multiGraphNumer292 A (P i) t.2.2 t.2.1 else 0
    (eval z Dg ≠ 0 ↔ i.val < k → (P i * markedMatrix156 (W.map (eval z)) i).det ≠ 0) ∧
    eval z Ng / eval z Dg = actualGraph156 D P k (W.map (eval z)) i t.2.1 t.2.2 := by
  classical
  dsimp only
  rcases t with ⟨i,j,d⟩
  by_cases hi : i.val < k
  · simp only [hi,if_true,true_implies,actualGraph156]
    let A := markedMatrix156 W i
    have hA : multiZero290 A = markedMatrix156 (flatCore156 (seedCore156 D)) i := by
      change markedMatrix156 (multiZero290 W) i = _
      rw [h0]
    have he : A.map (eval z) = markedMatrix156 (W.map (eval z)) i := rfl
    obtain ⟨hD,hN⟩ := multi_graph_eval294 A (P i) z
    rw [he] at hD hN
    have hM : 1 - multiZero290 A * P i = markProjMatrix156 D P i := by
      rw [hA]
      rfl
    rw [hM] at hN
    have hv := congrFun (congrFun hN d) j
    change eval z (multiGraphNumer292 A (P i) d j) = _ at hv
    rw [show markedMatrix156 W i = A from rfl,hD,hv]
    exact ⟨Iff.rfl,rfl⟩
  · simp [hi,actualGraph156]

theorem fan_joint_rational_readout320 (D : Blocks149 n q R p)
    (P : Fin p → Matrix (Col149 n) (Out149 q) ℂ)
    (W : Matrix (Out149 q) (PairIndex156 n p) (MultiP290 σ))
    (h0 : multiZero290 W = flatCore156 (seedCore156 D))
    (w : Fin B ≃ Col149 n) (incl : Fin h ↪ Fin p) (lam : ℂ) (mark : Fin k ↪ Fin p) :
    ∃ (den : MvPolynomial (JointVars320 mark s h B σ) ℂ)
      (num : (ScalarGuardIndex199 mark s (Out149 q) ⊕ JointGraph320 p n q) →
        MvPolynomial (JointVars320 mark s h B σ) ℂ),
      (∀ u, eval u den ≠ 0 ↔
        ∀ i : Fin p, i.val < k →
          (P i * markedMatrix156 (W.map (eval (u ∘ Sum.inl))) i).det ≠ 0) ∧
      (∀ u, eval u den ≠ 0 →
        (∀ a d, eval u (num (.inl (a,d))) / eval u den =
          eval u (jointScalarPoly320 mark W w incl lam a d)) ∧
        ∀ t : JointGraph320 p n q, eval u (num (.inr t)) / eval u den =
          actualGraph156 D P k (W.map (eval (u ∘ Sum.inl))) t.1 t.2.1 t.2.2) := by
  classical
  let piv (i : Fin p) : MvPolynomial (JointVars320 mark s h B σ) ℂ :=
    rename Sum.inl (if i.val < k then multiGraphDenom292 (markedMatrix156 W i) (P i) else 1)
  let gnum (t : JointGraph320 p n q) : MvPolynomial (JointVars320 mark s h B σ) ℂ :=
    rename Sum.inl (if t.1.val < k then
      multiGraphNumer292 (markedMatrix156 W t.1) (P t.1) t.2.2 t.2.1 else 0)
  let den := ∏ i, piv i
  let num : (ScalarGuardIndex199 mark s (Out149 q) ⊕ JointGraph320 p n q) →
      MvPolynomial (JointVars320 mark s h B σ) ℂ :=
    Sum.elim (fun a => jointScalarPoly320 mark W w incl lam a.1 a.2 * den)
      (fun t => gnum t * ∏ i ∈ Finset.univ.erase t.1, piv i)
  have hPiv (u : JointVars320 mark s h B σ → ℂ) (i : Fin p) :
      eval u (piv i) ≠ 0 ↔ i.val < k →
        (P i * markedMatrix156 (W.map (eval (u ∘ Sum.inl))) i).det ≠ 0 := by
    unfold piv
    rw [eval_rename]
    by_cases hi : i.val < k
    · simp only [hi,if_true,true_implies]
      rw [(multi_graph_eval294 (markedMatrix156 W i) (P i) (u ∘ Sum.inl)).1]
      rfl
    · simp [hi]
  have hn (u : JointVars320 mark s h B σ → ℂ) : eval u den ≠ 0 ↔
      ∀ i, eval u (piv i) ≠ 0 := by
    simp only [den,map_prod,Finset.prod_ne_zero_iff,Finset.mem_univ,true_implies]
  refine ⟨den,num,fun u => (hn u).trans (forall_congr' (hPiv u)),?_⟩
  intro u hu
  constructor
  · intro a d
    change eval u (jointScalarPoly320 mark W w incl lam a d * den) / eval u den = _
    rw [map_mul,mul_div_cancel_right₀ _ hu]
  · intro t
    let d := ∏ i ∈ Finset.univ.erase t.1, piv i
    have hd : d * piv t.1 = den := Finset.prod_erase_mul _ _ (Finset.mem_univ t.1)
    have hprod : eval u d * eval u (piv t.1) = eval u den := by rw [← map_mul,hd]
    have hdz : eval u d ≠ 0 := left_ne_zero_of_mul (hprod.symm ▸ hu)
    have hdz' := (hn u).mp hu t.1
    calc
      eval u (num (.inr t)) / eval u den = eval u (gnum t) / eval u (piv t.1) := by
        change eval u (gnum t * d) / eval u den = _
        rw [map_mul,← hprod]
        field_simp [hdz,hdz']
      _ = actualGraph156 D P k (W.map (eval (u ∘ Sum.inl))) t.1 t.2.1 t.2.2 := by
        simpa only [gnum,piv,eval_rename] using (joint_graph_read320 (k:=k) D P W h0 (u ∘ Sum.inl) t).2

#print axioms fan_joint_rational_readout320
#print axioms jointScalar_eval320
#print axioms jointScalar_vertical320
end
end RectangularH3.FortyEight.SmallWide

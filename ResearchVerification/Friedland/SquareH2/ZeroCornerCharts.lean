import ResearchVerification.Friedland.SquareH2.ZeroCornerStripRank
import ResearchVerification.Friedland.SquareH2.AffineRowRankChart

/-! Finite polynomial charts for the zero marked-corner matrix.
A chart selects actual bases of the two strips and of the remaining
core. The other three pieces of the core are free. Its count is the
residualCost in PairIncidenceArithmetic, before projectivization.
This is a chart of actual matrices, not a free choice of Schur entries. -/

namespace ResearchVerification.Friedland.SquareH2.ZeroCornerCharts

open MvPolynomial Matrix
open scoped BigOperators Matrix Classical

variable {I J U V : Type} {x y z : ℕ}

abbrev Out {k : ℕ} {T : Type} (e : Fin k ↪ T) := KernelPivotChart.Outside e

structure Pattern (U V : Type) (x y z : ℕ) where
  e : Fin x ↪ V
  f : Fin y ↪ U
  h : Fin z ↪ Out f

abbrev FreeCore (w : Pattern U V x y z) :=
  (Fin y × Fin x) ⊕ ((Fin y × Out w.e) ⊕ (Out w.f × Fin x))

abbrev Param (I J : Type) (w : Pattern U V x y z) :=
  AffineRowRankChart.Param (J:=I) w.e ⊕
    (AffineRowRankChart.Param (J:=J) w.f ⊕
      (FreeCore w ⊕ AffineRowRankChart.Param (J:=Out w.e) w.h))

def liftB (w : Pattern U V x y z) :
    AffineRowRankChart.Param (J:=I) w.e → Param I J w := Sum.inl

def liftC (w : Pattern U V x y z) :
    AffineRowRankChart.Param (J:=J) w.f → Param I J w := fun a => .inr (.inl a)

def liftH (w : Pattern U V x y z) :
    AffineRowRankChart.Param (J:=Out w.e) w.h → Param I J w :=
  fun a => .inr (.inr (.inr a))

noncomputable def Bp (w : Pattern U V x y z) :
    Matrix I (Fin x) (MvPolynomial (Param I J w) ℂ) :=
  fun i a => rename (liftB w) (AffineRowRankChart.second w.e a i)

noncomputable def Cp (w : Pattern U V x y z) :
    Matrix (Fin y) J (MvPolynomial (Param I J w) ℂ) :=
  fun a j => rename (liftC w) (AffineRowRankChart.second w.f a j)

noncomputable def R (w : Pattern U V x y z) :
    Matrix (Fin x) (Out w.e) (MvPolynomial (Param I J w) ℂ) :=
  fun a j => X (liftB w (.inl (j,a)))

noncomputable def L (w : Pattern U V x y z) :
    Matrix (Out w.f) (Fin y) (MvPolynomial (Param I J w) ℂ) :=
  fun i a => X (liftC w (.inl (i,a)))

noncomputable def D11 (w : Pattern U V x y z) :
    Matrix (Fin y) (Fin x) (MvPolynomial (Param I J w) ℂ) :=
  fun i j => X (.inr (.inr (.inl (.inl (i,j)))))

noncomputable def D12 (w : Pattern U V x y z) :
    Matrix (Fin y) (Out w.e) (MvPolynomial (Param I J w) ℂ) :=
  fun i j => X (.inr (.inr (.inl (.inr (.inl (i,j))))))

noncomputable def D21 (w : Pattern U V x y z) :
    Matrix (Out w.f) (Fin x) (MvPolynomial (Param I J w) ℂ) :=
  fun i j => X (.inr (.inr (.inl (.inr (.inr (i,j))))))

noncomputable def H (w : Pattern U V x y z) :
    Matrix (Out w.f) (Out w.e) (MvPolynomial (Param I J w) ℂ) :=
  fun i j => rename (liftH w) (AffineRowRankChart.chart w.h i j)

noncomputable def D22 (w : Pattern U V x y z) :
    Matrix (Out w.f) (Out w.e) (MvPolynomial (Param I J w) ℂ) :=
  H w+L w*D12 w+(D21 w-L w*D11 w)*R w

noncomputable def reordered (w : Pattern U V x y z) :
    Matrix (I ⊕ (Fin y ⊕ Out w.f)) (J ⊕ (Fin x ⊕ Out w.e))
      (MvPolynomial (Param I J w) ℂ) :=
  let b := Bp (I:=I) (J:=J) w
  let c := Cp (I:=I) (J:=J) w
  let rr := R (I:=I) (J:=J) w
  let ll := L (I:=I) (J:=J) w
  fromBlocks 0
    (fun i j => j.elim (b i) ((b*rr) i))
    (fun i j => i.elim (fun a => c a j) (fun a => (ll*c) a j))
    (fromBlocks (D11 w) (D12 w) (D21 w) (D22 w))

noncomputable def chart (w : Pattern U V x y z) :
    Matrix (I ⊕ U) (J ⊕ V) (MvPolynomial (Param I J w) ℂ) :=
  (reordered w).submatrix
    ((Equiv.refl I).sumCongr (SelectedSchurPivot.split w.f).symm)
    ((Equiv.refl J).sumCongr (SelectedSchurPivot.split w.e).symm)

def pack (w : Pattern U V x y z)
    (b : AffineRowRankChart.Param (J:=I) w.e → ℂ)
    (c : AffineRowRankChart.Param (J:=J) w.f → ℂ)
    (A : Matrix (Fin y) (Fin x) ℂ) (B : Matrix (Fin y) (Out w.e) ℂ)
    (C : Matrix (Out w.f) (Fin x) ℂ)
    (h : AffineRowRankChart.Param (J:=Out w.e) w.h → ℂ) :
    Param I J w → ℂ :=
  Sum.elim b (Sum.elim c (Sum.elim
    (Sum.elim (fun q => A q.1 q.2)
      (Sum.elim (fun q => B q.1 q.2) (fun q => C q.1 q.2))) h))

open scoped Classical in
/-- The affine parameter count, with each real core entry counted
once. In particular no variables are charged for the inverse matrices
used solely in the rank proof. -/
theorem card_param [Fintype I] [Fintype J] [Fintype U] [Fintype V]
    (w : Pattern U V x y z) :
    Nat.card (Param I J w)=
      x*(Fintype.card V+Fintype.card I-x)+
      y*(Fintype.card U+Fintype.card J-y)+
      (y*x+y*(Fintype.card V-x)+(Fintype.card U-y)*x)+
      z*((Fintype.card U-y)+(Fintype.card V-x)-z) := by
  classical
  have he := MultiRadialFiniteCover.outside_card w.e
  have hf := MultiRadialFiniteCover.outside_card w.f
  have hb := AffineRowRankChart.card_param (J:=I) w.e
  have hc := AffineRowRankChart.card_param (J:=J) w.f
  have hh := AffineRowRankChart.card_param (J:=Out w.e) w.h
  let A := AffineRowRankChart.Param (J:=I) w.e
  let B := AffineRowRankChart.Param (J:=J) w.f
  let C := FreeCore w
  let D := AffineRowRankChart.Param (J:=Out w.e) w.h
  have hsum : Nat.card (Param I J w)=Nat.card A+(Nat.card B+(Nat.card C+Nat.card D)) := by
    change Nat.card (A ⊕ (B ⊕ (C ⊕ D)))=_
    rw [Nat.card_sum (α:=A) (β:=B ⊕ (C ⊕ D)),
      Nat.card_sum (α:=B) (β:=C ⊕ D),Nat.card_sum (α:=C) (β:=D)]
  have hC : Nat.card C=y*x+y*(Fintype.card V-x)+(Fintype.card U-y)*x := by
    change Nat.card ((Fin y × Fin x) ⊕ ((Fin y × Out w.e) ⊕ (Out w.f × Fin x)))=_
    rw [Nat.card_eq_fintype_card]
    simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,
      MultiRadialFiniteCover.outside_card,Nat.add_assoc]
  have hD : Nat.card D=z*((Fintype.card U-y)+(Fintype.card V-x)-z) := by
    rw [show Nat.card D=Nat.card (AffineRowRankChart.Param (J:=Out w.e) w.h) from rfl,hh,hf,he]
  rw [hsum,show Nat.card A=_ from hb,show Nat.card B=_ from hc,hC,hD]
  ring

/-- The reconstructed fourth core block is exactly the actual one.
This elementary identity is separate from the rank argument. -/
theorem reconstruct_core {X Y U' V' : Type} [Fintype X] [Fintype Y]
    (L : Matrix U' Y ℂ) (R : Matrix X V' ℂ)
    (A : Matrix Y X ℂ) (B : Matrix Y V' ℂ)
    (C : Matrix U' X ℂ) (D : Matrix U' V' ℂ) :
    ZeroCornerStripRank.core L R A B C D+L*B+(C-L*A)*R=D := by
  unfold ZeroCornerStripRank.core
  abel

set_option maxHeartbeats 5000000 in
/-- Actual chart coverage for the zero-corner stratum. The chosen
strip ranks are B.rank and C.rank, and the residual core has the
actual remaining rank. -/
theorem covers_bounded [Fintype I] [Fintype J] [Fintype U] [Fintype V]
    (B : Matrix I V ℂ) (C : Matrix U J ℂ) (D : Matrix U V ℂ) :
    ∃ (z : ℕ) (w : Pattern U V B.transpose.rank C.rank z)
      (u : Param I J w → ℂ),
      (fromBlocks (0 : Matrix I J ℂ) B C D).rank=B.rank+C.rank+z ∧
      z ≤ Fintype.card U-C.rank ∧ z ≤ Fintype.card V-B.transpose.rank ∧
      ∀ i j,eval u (chart w i j)=(fromBlocks (0 : Matrix I J ℂ) B C D) i j := by
  classical
  obtain ⟨e,BR,Bbasis,hB,hBe,_⟩ := RowRankCharts.row_factor B.transpose
  obtain ⟨f,CL,Cbasis,hC,hCf,_⟩ := RowRankCharts.row_factor C
  let B₀ : Matrix I (Fin B.transpose.rank) ℂ := fun i a => Bbasis a i
  let C₀ : Matrix (Fin C.rank) J ℂ := Cbasis
  let R₀ : Matrix (Fin B.transpose.rank) (Out e) ℂ := fun a j => BR j.val a
  let L₀ : Matrix (Out f) (Fin C.rank) ℂ := fun i a => CL i.val a
  let A₁₁ : Matrix (Fin C.rank) (Fin B.transpose.rank) ℂ := D.submatrix f e
  let A₁₂ : Matrix (Fin C.rank) (Out e) ℂ := D.submatrix f Subtype.val
  let A₂₁ : Matrix (Out f) (Fin B.transpose.rank) ℂ := D.submatrix Subtype.val e
  let A₂₂ : Matrix (Out f) (Out e) ℂ := D.submatrix Subtype.val Subtype.val
  let H₀ := ZeroCornerStripRank.core L₀ R₀ A₁₁ A₁₂ A₂₁ A₂₂
  let z := H₀.rank
  obtain ⟨h,v,hH⟩ := AffineRowRankChart.covers H₀
  let w : Pattern U V B.transpose.rank C.rank z := ⟨e,f,h⟩
  let b := AffineRowRankChart.pack e BR Bbasis
  let c := AffineRowRankChart.pack f CL Cbasis
  let u := pack w b c A₁₁ A₁₂ A₂₁ v
  let M := fromBlocks (0 : Matrix I J ℂ) B C D
  let E := (Equiv.refl I).sumCongr (SelectedSchurPivot.split f)
  let F := (Equiv.refl J).sumCongr (SelectedSchurPivot.split e)
  have hBr (i : I) (a : Fin B.transpose.rank) : B i (e a)=B₀ i a := by
    have H := hB (e a) i
    simpa [B₀,hBe] using H
  have hCr (a : Fin C.rank) (j : J) : C (f a) j=C₀ a j := by
    have H := hC (f a) j
    simpa [C₀,hCf] using H
  let BR₀ : Matrix (Fin B.transpose.rank) V ℂ := fun a j => BR j a
  let CL₀ : Matrix U (Fin C.rank) ℂ := CL
  have hBf : B=B₀*BR₀ := by
    ext i j
    rw [Matrix.mul_apply]
    simpa [B₀,BR₀,mul_comm] using hB j i
  have hCf' : C=CL₀*C₀ := by
    ext i j
    exact hC i j
  have hB0 : B₀.rank=Fintype.card (Fin B.transpose.rank) := by
    apply le_antisymm B₀.rank_le_card_width
    have H := congrArg Matrix.rank hBf
    rw [Fintype.card_fin]
    exact (Matrix.rank_transpose B).le.trans (H.le.trans (Matrix.rank_mul_le_left B₀ BR₀))
  have hC0 : C₀.rank=Fintype.card (Fin C.rank) := by
    apply le_antisymm C₀.rank_le_card_height
    have H := congrArg Matrix.rank hCf'
    rw [Fintype.card_fin]
    exact H.le.trans (Matrix.rank_mul_le_right CL₀ C₀)
  obtain ⟨LB,hLB⟩ := AffineRowRankChart.left_inverse B₀ hB0
  obtain ⟨RC,hRC⟩ := AffineRowRankChart.right_inverse C₀ hC0
  have hM : M.submatrix E F=
      ZeroCornerStripRank.expanded B₀ C₀ L₀ R₀ A₁₁ A₁₂ A₂₁ A₂₂ := by
    ext i j
    rcases i with i|i|i <;> rcases j with j|j|j
    · rfl
    · exact hBr i j
    · change B i j.val=(B₀*R₀) i j
      exact congrFun (congrFun hBf i) j.val
    · exact hCr i j
    · rfl
    · rfl
    · change C i.val j=(L₀*C₀) i j
      exact congrFun (congrFun hCf' i.val) j
    · rfl
    · rfl
  have hr := ZeroCornerStripRank.expanded_rank B₀ C₀ L₀ R₀
    A₁₁ A₁₂ A₂₁ A₂₂ LB RC hLB hRC
  rw [← hM,Matrix.rank_submatrix] at hr
  have hRank : M.rank=B.rank+C.rank+z := by
    simp only [Fintype.card_fin] at hr
    have H := Matrix.rank_transpose B
    change M.rank=B.transpose.rank+C.rank+z at hr
    omega
  have hmapB : (Bp (I:=I) (J:=J) w).map (eval u)=B₀ := by
    ext i j
    simp [Bp,AffineRowRankChart.second,u,pack,b,w,liftB,AffineRowRankChart.pack,B₀]
  have hmapC : (Cp (I:=I) (J:=J) w).map (eval u)=C₀ := by
    ext i j
    simp [Cp,AffineRowRankChart.second,u,pack,c,w,liftC,AffineRowRankChart.pack,C₀]
  have hmapL : (L (I:=I) (J:=J) w).map (eval u)=L₀ := by
    ext i j
    simp [L,u,pack,c,w,liftC,AffineRowRankChart.pack,L₀]
  have hmapR : (R (I:=I) (J:=J) w).map (eval u)=R₀ := by
    ext i j
    simp [R,u,pack,b,w,liftB,AffineRowRankChart.pack,R₀]
  have hm11 : (D11 (I:=I) (J:=J) w).map (eval u)=A₁₁ := by
    ext i j
    simp [D11,u,pack]
  have hm12 : (D12 (I:=I) (J:=J) w).map (eval u)=A₁₂ := by
    ext i j
    simp [D12,u,pack]
  have hm21 : (D21 (I:=I) (J:=J) w).map (eval u)=A₂₁ := by
    ext i j
    simp [D21,u,pack]
  have hmH : (H (I:=I) (J:=J) w).map (eval u)=H₀ := by
    ext i j
    have he : u ∘ liftH w=v := rfl
    simpa only [H,Matrix.map_apply,eval_rename,he,w] using hH i j
  have hBentry (i : I) (j : Fin B.transpose.rank) : eval u (Bp w i j)=B₀ i j :=
    congrFun (congrFun hmapB i) j
  have hCentry (i : Fin C.rank) (j : J) : eval u (Cp w i j)=C₀ i j :=
    congrFun (congrFun hmapC i) j
  have hLentry (i : Out f) (j : Fin C.rank) : eval u (L w i j)=L₀ i j :=
    congrFun (congrFun hmapL i) j
  have hRentry (i : Fin B.transpose.rank) (j : Out e) : eval u (R w i j)=R₀ i j :=
    congrFun (congrFun hmapR i) j
  have h11 (i : Fin C.rank) (j : Fin B.transpose.rank) : eval u (D11 w i j)=A₁₁ i j :=
    congrFun (congrFun hm11 i) j
  have h12 (i : Fin C.rank) (j : Out e) : eval u (D12 w i j)=A₁₂ i j :=
    congrFun (congrFun hm12 i) j
  have h21 (i : Out f) (j : Fin B.transpose.rank) : eval u (D21 w i j)=A₂₁ i j :=
    congrFun (congrFun hm21 i) j
  have hHe (i : Out f) (j : Out e) : eval u (H w i j)=H₀ i j :=
    congrFun (congrFun hmH i) j
  have hBR (i : I) (j : Out e) : eval u (((Bp (I:=I) (J:=J) w) * (R (I:=I) (J:=J) w) : Matrix I (Out w.e) (MvPolynomial (Param I J w) ℂ)) i j)=(B₀*R₀) i j := by
    change eval u (∑ k : Fin B.transpose.rank,Bp w i k*R w k j)=
      ∑ k : Fin B.transpose.rank,B₀ i k*R₀ k j
    simp only [map_sum,map_mul,hBentry,hRentry]
  have hLC (i : Out f) (j : J) : eval u (((L (I:=I) (J:=J) w) * (Cp (I:=I) (J:=J) w) : Matrix (Out w.f) J (MvPolynomial (Param I J w) ℂ)) i j)=(L₀*C₀) i j := by
    change eval u (∑ k : Fin C.rank,L w i k*Cp w k j)=
      ∑ k : Fin C.rank,L₀ i k*C₀ k j
    simp only [map_sum,map_mul,hLentry,hCentry]
  have hm22 (i : Out f) (j : Out e) : eval u (D22 w i j)=A₂₂ i j := by
    change eval u (H w i j+(∑ k : Fin C.rank,L w i k*D12 w k j)+
      ∑ k : Fin B.transpose.rank,(D21 w i k-(∑ l : Fin C.rank,L w i l*D11 w l k))*R w k j)=_
    simp only [map_add,map_sub,map_sum,map_mul,hHe,hLentry,h12,h21,h11,hRentry]
    exact congrFun (congrFun (reconstruct_core L₀ R₀ A₁₁ A₁₂ A₂₁ A₂₂) i) j
  have hEval : (reordered (I:=I) (J:=J) w).map (eval u)=M.submatrix E F := by
    rw [hM]
    ext i j
    rcases i with i|i|i <;> rcases j with j|j|j
    · change eval u 0=0
      exact map_zero _
    · exact hBentry i j
    · exact hBR i j
    · exact hCentry i j
    · exact h11 i j
    · exact h12 i j
    · exact hLC i j
    · exact h21 i j
    · exact hm22 i j
  have hzU : z ≤ Fintype.card U-C.rank := by
    have H := H₀.rank_le_card_height
    rw [MultiRadialFiniteCover.outside_card] at H
    exact H
  have hzV : z ≤ Fintype.card V-B.transpose.rank := by
    have H := H₀.rank_le_card_width
    rw [MultiRadialFiniteCover.outside_card] at H
    exact H
  refine ⟨z,w,u,hRank,hzU,hzV,?_⟩
  intro i j
  change eval u (reordered w (E.symm i) (F.symm j))=M i j
  have H := congrFun (congrFun hEval (E.symm i)) (F.symm j)
  change eval u (reordered w (E.symm i) (F.symm j))=
      M (E (E.symm i)) (F (F.symm j)) at H
  simpa only [Equiv.apply_symm_apply] using H

#print axioms card_param
#print axioms reconstruct_core
theorem covers [Fintype I] [Fintype J] [Fintype U] [Fintype V]
    (B : Matrix I V ℂ) (C : Matrix U J ℂ) (D : Matrix U V ℂ) :
    ∃ (z : ℕ) (w : Pattern U V B.transpose.rank C.rank z)
      (u : Param I J w → ℂ),
      (fromBlocks (0 : Matrix I J ℂ) B C D).rank=B.rank+C.rank+z ∧
      ∀ i j,eval u (chart w i j)=(fromBlocks (0 : Matrix I J ℂ) B C D) i j := by
  obtain ⟨z,w,u,hr,_,_,hu⟩ := covers_bounded B C D
  exact ⟨z,w,u,hr,hu⟩

#print axioms covers_bounded
#print axioms covers

end ResearchVerification.Friedland.SquareH2.ZeroCornerCharts

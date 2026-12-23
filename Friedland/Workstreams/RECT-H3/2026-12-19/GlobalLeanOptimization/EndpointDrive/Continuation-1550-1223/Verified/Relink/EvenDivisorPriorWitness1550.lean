import EvenDivisorJointPrior1550
namespace RectangularH3.EvenDivisor
open Matrix RectangularH3.Contact
open scoped BigOperators Matrix
noncomputable section

/-- Coordinates for the original first q receivers: the f=q*s reserved
rows are disjoint, and the two ordinary coordinates read the same
constant row. -/
def priorSpecial1550 {B q s:ℕ} (ρ:Fin q×Fin s↪Fin B) (i₀:Fin B) :
    Fin q→Matrix (Fin (s+2)) (Fin 2×Fin B) ℂ :=
  fun g r hb=> Fin.addCases
    (fun j:Fin s=>if hb.1=0 ∧ hb.2=ρ (g,j) then 1 else 0)
    (fun j:Fin 2=>if hb.1=j ∧ hb.2=i₀ then 1 else 0) r

theorem priorSpecial_read_left1550 {B q s:ℕ} (ρ:Fin q×Fin s↪Fin B) (i₀:Fin B)
    (g:Fin q) (j:Fin s) (h:Fin 2) (v:Fin B→ℂ) :
    (∑ b,priorSpecial1550 ρ i₀ g (Fin.castAdd 2 j) (h,b)*v b)=
      if h=0 then v (ρ (g,j)) else 0 := by
  by_cases hh:h=0 <;> simp [priorSpecial1550,Fin.addCases_left,hh]

theorem priorSpecial_read_right1550 {B q s:ℕ} (ρ:Fin q×Fin s↪Fin B) (i₀:Fin B)
    (g:Fin q) (j h:Fin 2) (v:Fin B→ℂ) :
    (∑ b,priorSpecial1550 ρ i₀ g (Fin.natAdd s j) (h,b)*v b)=
      if h=j then v i₀ else 0 := by
  by_cases hh:h=j <;> simp [priorSpecial1550,Fin.addCases_right,hh]

/-- Local full rank on the true same-source stacked constraint, not
just the restriction to the earlier quotients. -/
theorem prior_test_surj_of_local1550 {m B q k:ℕ}
    (t:Fin m→ℂ) (Y:Matrix (Fin B) (Fin m) ℂ)
    (G:Fin q→Matrix (Fin k) (Fin 2×Fin B) ℂ) (i:Fin m)
    (hY:Function.Surjective Y.mulVec)
    (hLocal:∀ z:Fin q×Fin k→ℂ,∃ v:PriorCols1550 m q→ℂ,
      (priorTest1550 t Y G i).mulVec v=Sum.elim (fun _=>0) z) :
    Function.Surjective (priorTest1550 t Y G i).mulVec := by
  intro z
  obtain ⟨u,hu⟩:=hY (z∘Sum.inl)
  let v₀:PriorCols1550 m q→ℂ:=Sum.elim u (fun _=>0)
  let A:=priorTest1550 t Y G i
  have hh (b:Fin B):A.mulVec v₀ (.inl b)=z (.inl b):=by
    unfold A
    rw [priorTest_read1550]
    exact congrFun hu b
  obtain ⟨v,hv⟩:=hLocal (fun gr=>z (.inr gr)-A.mulVec v₀ (.inr gr))
  refine ⟨v₀+v,?_⟩
  rw [Matrix.mulVec_add]
  change A.mulVec v₀+A.mulVec v=z
  rw [show A.mulVec v=Sum.elim (fun _=>0) (fun gr=>z (.inr gr)-A.mulVec v₀ (.inr gr)) from hv]
  funext r
  cases r with
  | inl b=>simp [hh]
  | inr gr=>simp

/-- Original §6.157 prior recipients are independently onto on the
same Y,w,t, even with the reserved marks kept in the roster. -/
theorem prior_special_surj1550 {m B q s:ℕ}
    (t:Fin m→ℂ) (Y:Matrix (Fin B) (Fin m) ℂ)
    (ρ:Fin q×Fin s↪Fin B) (i₀:Fin B) (hsep:∀g j,ρ (g,j)≠i₀)
    (hY:Function.Surjective Y.mulVec) (h0:∀i,Y i₀ i=1)
    (w:Fin q×Fin s→Fin m→ℂ)
    (hw:∀ j,Y.mulVec (w j)=0)
    (hd:∀ j,Y.mulVec (fun i=>t i*w j i)=fun b=>if b=ρ j then 1 else 0)
    (i:Fin m) :
    Function.Surjective (priorTest1550 t Y (priorSpecial1550 ρ i₀) i).mulVec := by
  classical
  apply prior_test_surj_of_local1550 _ _ _ _ hY
  intro z
  let c1 (g:Fin q):ℂ:=z (g,Fin.natAdd s (0:Fin 2))
  let c2 (g:Fin q):ℂ:=z (g,Fin.natAdd s (1:Fin 2))
  let coeff (gj:Fin q×Fin s):ℂ:=z (gj.1,Fin.castAdd 2 gj.2)-c1 gj.1*Y (ρ gj) i
  let v:Fin m→ℂ:=∑ gj,coeff gj • w gj
  let V:PriorCols1550 m q→ℂ:=Sum.elim v (fun gh=>Fin.cases (c1 gh.1) (fun _=>c2 gh.1) gh.2)
  have hv:Y.mulVec v=0:=by
    change Y.mulVecLin v=0
    unfold v
    rw [map_sum]
    simp [map_smul,hw]
  have hscale:(fun j=>t j*v j)=∑ gj,coeff gj • (fun j=>t j*w gj j):=by
    funext j
    simp only [v,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl;intro r _;ring
  have hvd:Y.mulVec (fun j=>t j*v j)=∑ gj,coeff gj • (fun b=>if b=ρ gj then (1:ℂ) else 0):=by
    rw [hscale]
    change Y.mulVecLin _=_
    rw [map_sum]
    apply Finset.sum_congr rfl;intro r _
    rw [map_smul]
    exact congrArg (coeff r • ·) (hd r)
  have hpred (gj:Fin q×Fin s):(Y.mulVec (fun j=>t j*v j)) (ρ gj)=coeff gj:=by
    rw [hvd]
    simp [Finset.sum_apply,Pi.smul_apply,ρ.injective.eq_iff]
  have hz:(Y.mulVec (fun j=>t j*v j)) i₀=0:=by
    rw [hvd]
    have hh (gj:Fin q×Fin s):i₀≠ρ gj:=Ne.symm (hsep gj.1 gj.2)
    simp [Finset.sum_apply,Pi.smul_apply,hh]
  refine ⟨V,?_⟩
  rw [priorTest_read1550]
  funext row
  rcases row with b|⟨g,r⟩
  · exact congrFun hv b
  · refine Fin.addCases ?_ ?_ r
    · intro j
      change (∑ b,priorSpecial1550 ρ i₀ g (Fin.castAdd 2 j) (0,b)*
        (Y.mulVec (fun l=>t l*v l)) b)+
        ∑ h:Fin 2,(∑ b,priorSpecial1550 ρ i₀ g (Fin.castAdd 2 j) (h,b)*Y b i)*
          (Fin.cases (c1 g) (fun _=>c2 g) h)=z (g,Fin.castAdd 2 j)
      simp_rw [priorSpecial_read_left1550]
      rw [hpred,Fin.sum_univ_two]
      simp [coeff]; ring
    · intro j
      change (∑ b,priorSpecial1550 ρ i₀ g (Fin.natAdd s j) (0,b)*
        (Y.mulVec (fun l=>t l*v l)) b)+
        ∑ h:Fin 2,(∑ b,priorSpecial1550 ρ i₀ g (Fin.natAdd s j) (h,b)*Y b i)*
          (Fin.cases (c1 g) (fun _=>c2 g) h)=z (g,Fin.natAdd s j)
      simp_rw [priorSpecial_read_right1550]
      rw [hz,Fin.sum_univ_two]
      fin_cases j
      · simp [h0,c1,c2]
      · simp [h0,c1,c2];rfl

theorem prior_special_kernel1550 {m B q s:ℕ}
    (t:Fin m→ℂ) (Y:Matrix (Fin B) (Fin m) ℂ)
    (ρ:Fin q×Fin s↪Fin B) (i₀:Fin B) (v:Fin m→ℂ)
    (hv:Y.mulVec v=0)
    (hρ:∀ gj,(Y.mulVec (fun j=>t j*v j)) (ρ gj)=0)
    (h₀:(Y.mulVec (fun j=>t j*v j)) i₀=0) (i:Fin m) :
    (priorTest1550 t Y (priorSpecial1550 ρ i₀) i).mulVec
      (Sum.elim v (fun _=>0))=0 := by
  rw [priorTest_read1550]
  funext r
  rcases r with b|⟨g,r⟩
  · exact congrFun hv b
  · refine Fin.addCases ?_ ?_ r
    · intro j
      change (∑ b,priorSpecial1550 ρ i₀ g (Fin.castAdd 2 j) (0,b)*
        (Y.mulVec (fun l=>t l*v l)) b)+
        ∑ h:Fin 2,(∑ b,priorSpecial1550 ρ i₀ g (Fin.castAdd 2 j) (h,b)*Y b i)*(0:ℂ)=0
      simp [priorSpecial_read_left1550,hρ]
    · intro j
      change (∑ b,priorSpecial1550 ρ i₀ g (Fin.natAdd s j) (0,b)*
        (Y.mulVec (fun l=>t l*v l)) b)+
        ∑ h:Fin 2,(∑ b,priorSpecial1550 ρ i₀ g (Fin.natAdd s j) (h,b)*Y b i)*(0:ℂ)=0
      simp [priorSpecial_read_right1550,h₀]
#print axioms priorSpecial_read_left1550
#print axioms priorSpecial_read_right1550
#print axioms prior_test_surj_of_local1550
#print axioms prior_special_surj1550
#print axioms prior_special_kernel1550
end
end RectangularH3.EvenDivisor

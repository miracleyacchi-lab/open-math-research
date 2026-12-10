import ResearchVerification.Friedland.GroupedPolynomialAssembly

/-! Submission-path bridge: literal local tests imply surjectivity
of the actual common-parameter local matrix, under coordinate
equivalences. Cross tests refer to actual receiver groups only. -/

namespace ResearchVerification.Friedland.SquareH2.ActualLocalMatrixBridge

open Matrix MvPolynomial GroupedCollisionGlue GroupedPolynomialAssembly
open scoped BigOperators

variable {I J R G A B : Type}

def cellEquiv (block : I → ℕ) (b : ℕ)
    (e : A ≃ {i : I // block i=b}) (f : B ≃ J) :
    (A × B × B) ≃ LocalCell block b J J where
  toFun q := ⟨((e q.1).val,f q.2.1,f q.2.2),(e q.1).property⟩
  invFun q := (e.symm ⟨q.val.1,q.property⟩,f.symm q.val.2.1,f.symm q.val.2.2)
  left_inv := by rintro ⟨i,j,k⟩; simp
  right_inv := by rintro ⟨⟨i,j,k⟩,hi⟩; apply Subtype.ext; simp

def Test [Fintype A] [Fintype B]
    (owner : R → ℕ) (group : R → G) (b : ℕ)
    (X : R → A → ℂ) (Y Z : R → B → ℂ) : Prop :=
  ∀ F : A × B × B → ℂ,
    (∀ t u,eval3 F u (Y t) (Z t)=0) →
    (∀ t,owner t=b →
      (∀ v,eval3 F (X t) v (Z t)=0) ∧
      (∀ w,eval3 F (X t) (Y t) w=0)) →
    (∀ s t,owner s=b+1 → owner t=b+1 → group s=group t →
      eval3 F (fun i => X s i-X t i) (Y t) (Z s)=0) →
    F=0

set_option maxHeartbeats 1000000 in
theorem surj [Fintype I] [Fintype J] [Fintype R]
    [Fintype A] [Fintype B]
    (block : I → ℕ) (owner : R → ℕ) (group : R → G) (scale : R → ℂ)
    (b : ℕ) (e : A ≃ {i : I // block i=b}) (f : B ≃ J)
    (v : P I J J R G → ℂ)
    (hdet : Test owner group b
      (fun t i => eval v (xp block owner group scale t (e i).val))
      (fun t j => eval v (yp t (f j)))
      (fun t k => eval v (zp t (f k)))) :
    Function.Surjective ((localMatrix (J:=J) (C:=J)
      block owner group scale b).map (eval v)).mulVec := by
  classical
  let M := (localMatrix (J:=J) (C:=J) block owner group scale b).map (eval v)
  let x (t : R) (i : I) := eval v (xp block owner group scale t i)
  let y (t : R) (j : J) := eval v (yp t j)
  let z (t : R) (k : J) := eval v (zp t k)
  let X (t : R) (i : A) := x t (e i).val
  let Y (t : R) (j : B) := y t (f j)
  let Z (t : R) (k : B) := z t (f k)
  let E := cellEquiv block b e f
  have he (i j : A) : (e i).val=(e j).val ↔ i=j := by
    constructor
    · intro H
      exact e.injective (Subtype.ext H)
    · rintro rfl
      rfl
  have hind : LinearIndependent ℂ M.row := by
    rw [Fintype.linearIndependent_iff]
    intro c hc q
    let F : A × B × B → ℂ := c ∘ E
    have hcol (j : EqCol I J J R) :
        (∑ p : LocalCell block b J J,c p*M p j)=0 := by
      simpa [Matrix.row] using congrFun hc j
    have hcol' (j : EqCol I J J R) :
        (∑ p : A × B × B,F p*
          atom owner group b x y z (E p).val j)=0 := by
      calc
        _ = ∑ q : LocalCell block b J J,c q*
            atom owner group b x y z q.val j :=
          E.sum_comp (fun q => c q*atom owner group b x y z q.val j)
        _ = 0 := by
          simpa only [M,localMatrix,Matrix.map_apply,eval_atom,x,y,z] using hcol j
    have hrad (t : R) (u : A → ℂ) : eval3 F u (Y t) (Z t)=0 := by
      let W (p : A × B × B) := F p*Y t p.2.1*Z t p.2.2
      have H (i : A) : (∑ p : A × B × B,if p.1=i then W p else 0)=0 := by
        calc
          _ = ∑ p : A × B × B,F p*atom owner group b x y z (E p).val
              (.inl (t,.inl (e i).val)) := by
            apply Finset.sum_congr rfl
            intro p _
            by_cases hp : p.1=i
            · simp [atom,E,cellEquiv,W,Y,Z,hp] <;> ring
            · simp [atom,E,cellEquiv,he,hp,Ne.symm hp]
          _ = 0 := hcol' _
      calc
        eval3 F u (Y t) (Z t)=∑ p : A × B × B,W p*u p.1 := by
          unfold eval3
          apply Finset.sum_congr rfl
          intro p _
          dsimp [W]
          ring
        _ = 0 := weighted_eval_zero W Prod.fst H u
    have hown (t : R) (ht : owner t=b) :
        (∀ w : B → ℂ,eval3 F (X t) w (Z t)=0) ∧
        (∀ w : B → ℂ,eval3 F (X t) (Y t) w=0) := by
      constructor
      · intro w
        let W (p : A × B × B) := F p*X t p.1*Z t p.2.2
        have H (j : B) : (∑ p : A × B × B,if p.2.1=j then W p else 0)=0 := by
          calc
            _ = ∑ p : A × B × B,F p*atom owner group b x y z (E p).val
                (.inl (t,.inr (.inl (f j)))) := by
              apply Finset.sum_congr rfl
              intro p _
              by_cases hp : p.2.1=j
              · simp [atom,E,cellEquiv,W,X,Z,ht,hp] <;> ring
              · simp [atom,E,cellEquiv,ht,f.injective.eq_iff,hp,Ne.symm hp]
            _ = 0 := hcol' _
        calc
          eval3 F (X t) w (Z t)=∑ p : A × B × B,W p*w p.2.1 := by
            unfold eval3
            apply Finset.sum_congr rfl
            intro p _
            dsimp [W]
            ring
          _ = 0 := weighted_eval_zero W (fun p => p.2.1) H w
      · intro w
        let W (p : A × B × B) := F p*X t p.1*Y t p.2.1
        have H (j : B) : (∑ p : A × B × B,if p.2.2=j then W p else 0)=0 := by
          calc
            _ = ∑ p : A × B × B,F p*atom owner group b x y z (E p).val
                (.inl (t,.inr (.inr (f j)))) := by
              apply Finset.sum_congr rfl
              intro p _
              by_cases hp : p.2.2=j
              · simp [atom,E,cellEquiv,W,X,Y,ht,hp] <;> ring
              · simp [atom,E,cellEquiv,ht,f.injective.eq_iff,hp,Ne.symm hp]
            _ = 0 := hcol' _
        exact weighted_eval_zero W (fun p => p.2.2) H w
    have hcross (s t : R) (hs : owner s=b+1) (ht : owner t=b+1)
        (hg : group s=group t) :
        eval3 F (fun i => X s i-X t i) (Y t) (Z s)=0 := by
      calc
        _ = ∑ p : A × B × B,F p*atom owner group b x y z (E p).val
            (.inr (s,t)) := by
          unfold eval3
          apply Finset.sum_congr rfl
          intro p _
          simp [atom,E,cellEquiv,X,Y,Z,hs,ht,hg] <;> ring
        _ = 0 := hcol' _
    have hz : F=0 := hdet F hrad hown hcross
    obtain ⟨a,ha⟩ := E.surjective q
    simpa only [F,Function.comp_apply,ha,Pi.zero_apply] using congrFun hz a
  have hdim : Module.finrank ℂ (LinearMap.range M.mulVecLin)=
      Module.finrank ℂ (LocalCell block b J J → ℂ) := by
    rw [Module.finrank_fintype_fun_eq_card]
    exact hind.rank_matrix
  exact LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq hdim)

#print axioms cellEquiv
#print axioms surj

end ResearchVerification.Friedland.SquareH2.ActualLocalMatrixBridge

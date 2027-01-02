import MultiCorrection
namespace RectangularH3.EvenDivisor
open Matrix RectangularH3.Four.V24
open scoped BigOperators Matrix
noncomputable section
set_option maxHeartbeats 9000000
set_option maxRecDepth 40000
set_option Elab.async false

theorem virtual_multi {a B c r m k q:ℕ}
    (J:Fin m↪Fin r) (H:Fin q→Fin m↪Fin r) (T:Fin r→ℂ)
    (ht:Function.Injective (T∘J)) (htH:∀ g,Function.Injective (T∘H g))
    (e1 e2:Fin a→ℂ) (E:Fin q→Fin 2→Fin a→ℂ)
    (x p0:Fin r→Fin a→ℂ) (y:Fin r→Fin B→ℂ) (z:Fin r→Fin c→ℂ)
    (hX:∀ j a,x (J j) a=e1 a+T (J j)*e2 a)
    (hXH:∀ g j a,x (H g j) a=E g 0 a+T (H g j)*E g 1 a)
    (hp0:∀ j a,p0 (J j) a=T (J j)^2*(∑ g,E g 0 a))
    (hYH:∀ g,Function.Surjective (Matrix.of (fun b i=>y (H g i) b)).mulVec)
    (Q:Fin q→Matrix (Fin k) (Fin 2×Fin B) ℂ)
    (hQ:∀ g,Function.Surjective (Q g).mulVec)
    (hKer:∀ g,LinearMap.range (pairMatrix1302 (T∘H g) (fun i=>y (H g i))).mulVecLin=
      LinearMap.ker (Q g).mulVecLin)
    (i:Fin m) (g0:Fin q)
    (hPrior:Function.Surjective (priorTest1550 (T∘J)
      (Matrix.of (fun b j=>y (J j) b)) Q i).mulVec) :
    ∃ V:Matrix (ArmIndex a B c r) (Fin k) ℂ,
      tangentMatrix x y z*V=0 ∧
      ∀ (h:Fin 2) (v:Fin B→ℂ),
        ∃ (u0:ArmIndex a B c r→ℂ) (u1:Fin k→ℂ),
          (tangentMatrix x y z).mulVec u0+
          ((tangentMatrix (fun j a=>x j a+p0 j a) y z-tangentMatrix x y z)*V).mulVec u1=
            fun (a,b,f)=>E g0 h a*v b*z (J i) f := by
  classical
  let M := tangentMatrix x y z
  let N := tangentMatrix (fun j a=>x j a+p0 j a) y z-M
  let Y:Matrix (Fin B) (Fin m) ℂ:=Matrix.of (fun b j=>y (J j) b)
  have hS:Function.Surjective (priorTest1550 (T∘J) Y Q i).mulVec := hPrior
  choose w hw using fun j:Fin k=>hS
    (Sum.elim (fun _ : Fin B=>0) (fun p : Fin q×Fin k=>if p=(g0,j) then 1 else 0))
  let v : Fin k→Fin m→ℂ := fun j l=>w j (.inl l)
  have hY (j:Fin k) : Y.mulVec (v j)=0 := by
    have h:=hw j
    rw [priorTest_read1550] at h
    funext b
    exact congrFun h (.inl b)
  have hY' (j:Fin k) (b:Fin B) : (∑ l,v j l*y (J l) b)=0 := by
    simpa only [Matrix.mulVec,dotProduct,Y,Matrix.of_apply,mul_comm,Pi.zero_apply] using congrFun (hY j) b
  let V : Matrix (ArmIndex a B c r) (Fin k) ℂ := fun a j=>
    evenDivisorDependency1225 T (Function.extend J (v j) (fun _=>0)) e2 y z (J i) a
  have hLift (j:Fin k) : M.mulVec (fun a=>V a j)=0 ∧
      ∃ c0:ArmIndex a B c r→ℂ,
        M.mulVec c0+N.mulVec (fun a=>V a j)=
        fun (a,b,f)=>(∑ g,E g 0 a)*
          (∑ l,evenDivisorCompletedPower1302 (T∘J) i l 2*v j l*y (J l) b)*z (J i) f :=
    physical_mark_completed_lift2039 J T ht x p0 y z e1 e2 (fun a=>∑ g,E g 0 a) 2 hX hp0 v hY' j i
  have hV : M*V=0 := by
    ext a j
    change M.mulVec (fun a=>V a j) a=0
    exact congrFun (hLift j).1 a
  refine ⟨V,hV,?_⟩
  intro h u
  let A := Matrix.fromCols M (N*V)
  let U : TensorIndex a B c→ℂ:=fun (a,b,f)=>E g0 h a*u b*z (J i) f
  have hMem : U∈LinearMap.range A.mulVecLin := by
    apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).mp
    intro Φ hΦ
    have hAnn (v:(ArmIndex a B c r⊕Fin k)→ℂ) : Φ (A.mulVec v)=0 :=
      (Submodule.mem_dualAnnihilator Φ).mp hΦ _ ⟨v,rfl⟩
    have hMAnn (v:ArmIndex a B c r→ℂ) : Φ (M.mulVec v)=0 := by
      have hh:=hAnn (Sum.elim v (fun _=>0))
      have he : A.mulVec (Sum.elim v (fun _=>0))=M.mulVec v := by
        funext row
        simp [A,Matrix.mulVec,dotProduct,Fintype.sum_sum_type,
          Matrix.fromCols_apply_inl,Matrix.fromCols_apply_inr]
      rw [he] at hh
      exact hh
    have hNAnn (v:Fin k→ℂ) : Φ ((N*V).mulVec v)=0 := by
      have hh:=hAnn (Sum.elim (fun _=>0) v)
      have he : A.mulVec (Sum.elim (fun _=>0) v)=(N*V).mulVec v := by
        funext row
        simp [A,Matrix.mulVec,dotProduct,Fintype.sum_sum_type,
          Matrix.fromCols_apply_inl,Matrix.fromCols_apply_inr]
      rw [he] at hh
      exact hh
    have hNCol (j:Fin k):Φ (N.mulVec (fun a=>V a j))=0 := by
      have hh:=hNAnn (Pi.single j 1)
      have he : V.mulVec (Pi.single j (1:ℂ))=(fun a=>V a j) := by
        funext a
        simp [Matrix.mulVec,dotProduct,Pi.single_apply,mul_ite]
      rw [← Matrix.mulVec_mulVec,he] at hh
      exact hh
    choose X hRead using fun g => multiRead (H g) T (htH g) (E g) x y z (hXH g) (hYH g)
      (Q g) (hQ g) (hKer g) (J i) Φ hMAnn
    have hOrd (g:Fin q) (h:Fin 2) : dotProduct (X g) (fun r=>∑ b,Q g r (h,b)*Y b i)=0 := by
      obtain ⟨a,ha⟩:=physical_first_arm_lift2039 x y z (J i) (E g h)
      have h:=hMAnn a
      rw [ha,hRead] at h
      exact h
    let mom (j:Fin k) := Y.mulVec (fun l=>(T∘J) l*v j l)
    have hLead (j:Fin k) : (∑ g,dotProduct (X g) (fun r=>∑ b,Q g r (0,b)*mom j b))=0 := by
      obtain ⟨c0,hc⟩:=(hLift j).2
      have hv:=congrArg Φ hc
      rw [map_add,hMAnn,hNCol,zero_add] at hv
      have hMoment (b:Fin B) :
          (∑ l,evenDivisorCompletedPower1302 (T∘J) i l 2*v j l*y (J l) b)=
          (Y.mulVec (fun l=>(T∘J) l*v j l)) b := by
        have hh:=markedMoment_two1550 (T∘J) Y v hY j i b
        simpa [markedMoment1405,evenDivisorCompletedPower1302,Y,Matrix.of_apply,
          mul_comm,mul_left_comm,mul_assoc] using hh
      simp_rw [hMoment] at hv
      have he : ((fun (a,b,f)=>(∑ g,E g 0 a)*mom j b*z (J i) f) : TensorIndex a B c→ℂ) =
          ∑ g:Fin q, ((fun (a,b,f)=>E g 0 a*mom j b*z (J i) f) : TensorIndex a B c→ℂ) := by
        funext ⟨a,b,f⟩
        simp only [Finset.sum_apply,Finset.sum_mul]
      rw [he,map_sum] at hv
      simp_rw [hRead] at hv
      exact hv.symm
    have heq (j:Fin k) (g:Fin q) :
        dotProduct (X g) (fun r=>∑ b,Q g r (0,b)*mom j b) =
          if g=g0 then X g j else 0 := by
      have hRow (r:Fin k) :
          (if (g,r)=(g0,j) then (1:ℂ) else 0)=
          (∑ b,Q g r (0,b)*mom j b)+
            ∑ h:Fin 2,(∑ b,Q g r (h,b)*Y b i)*w j (.inr (g,h)) := by
        have hh:=hw j
        rw [priorTest_read1550] at hh
        exact (congrFun hh (.inr (g,r))).symm
      have hComp : (∑ r,X g r*(∑ h:Fin 2,(∑ b,Q g r (h,b)*Y b i)*w j (.inr (g,h))))=0 := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_eq_zero
        intro h _
        calc
          _=(∑ r,X g r*(∑ b,Q g r (h,b)*Y b i))*w j (.inr (g,h)) := by
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro r _
            ring
          _=0 := by rw [show (∑ r,X g r*(∑ b,Q g r (h,b)*Y b i))=0 from hOrd g h,zero_mul]
      have hr : (∑ r,X g r*(if (g,r)=(g0,j) then (1:ℂ) else 0)) =
          if g=g0 then X g j else 0 := by
        by_cases hg:g=g0 <;> simp [hg,mul_ite]
      simp_rw [hRow,mul_add,Finset.sum_add_distrib] at hr
      rw [hComp,add_zero] at hr
      exact hr
    have hX0:X g0=0 := by
      funext j
      have hh:=hLead j
      simp_rw [heq j] at hh
      simpa using hh
    change Φ (fun (a,b,f)=>E g0 h a*u b*z (J i) f)=0
    rw [hRead,hX0,zero_dotProduct]
  obtain ⟨v,hv⟩:=hMem
  refine ⟨fun a=>v (.inl a),fun j=>v (.inr j),?_⟩
  funext row
  have hh:=congrFun hv row
  change A.mulVec v row=U row at hh
  simpa only [A,Matrix.mulVec,dotProduct,Fintype.sum_sum_type,
    Matrix.fromCols_apply_inl,Matrix.fromCols_apply_inr,Pi.add_apply] using hh

#print axioms virtual_multi
end
end RectangularH3.EvenDivisor

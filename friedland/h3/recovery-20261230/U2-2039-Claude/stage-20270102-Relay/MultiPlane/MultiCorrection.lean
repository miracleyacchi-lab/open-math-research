import EvenDivisorGlobalStagePV2039
namespace RectangularH3.EvenDivisor
open Matrix RectangularH3.Four.V24
open scoped BigOperators Matrix
noncomputable section
set_option maxHeartbeats 9000000
set_option maxRecDepth 40000
set_option Elab.async false

theorem multiRead {a B c r m k:ℕ}
    (H:Fin m↪Fin r) (T:Fin r→ℂ) (htH:Function.Injective (T∘H))
    (E:Fin 2→Fin a→ℂ) (x:Fin r→Fin a→ℂ) (y:Fin r→Fin B→ℂ) (z:Fin r→Fin c→ℂ)
    (hXH:∀ j a,x (H j) a=E 0 a+T (H j)*E 1 a)
    (hYH:Function.Surjective (Matrix.of (fun b i=>y (H i) b)).mulVec)
    (Q:Matrix (Fin k) (Fin 2×Fin B) ℂ)
    (hQ:Function.Surjective Q.mulVec)
    (hKer:LinearMap.range (pairMatrix1302 (T∘H) (fun i=>y (H i))).mulVecLin=
      LinearMap.ker Q.mulVecLin)
    (ix:Fin r)
    (Φ:(TensorIndex a B c→ℂ)→ₗ[ℂ]ℂ)
    (hMAnn:∀ v,Φ ((tangentMatrix x y z).mulVec v)=0) :
    ∃ X:Fin k→ℂ,∀ h (v:Fin B→ℂ),Φ (fun (a,b,f)=>E h a*v b*z ix f)=
      dotProduct X (fun r=>∑ b,Q r (h,b)*v b) := by
  classical
  let κ:(Fin 0⊕Fin c)≃Fin c:=finSumFinEquiv.trans (finCongr (by omega : 0+c=c))
  let Z:Fin c→Fin c→ℂ:=fun f j=>if f=j then 1 else 0
  have hOwn:=physical_own_plane1716 H (T∘H) htH E x y z hXH hYH Φ hMAnn
  obtain ⟨F,hReader⟩:=physical_pair_Q_frame_contraction1716 κ Z E (T∘H)
    (fun j=>y (H j)) Q hQ hKer Φ (fun j=>Fin.elim0 j)
    (fun f j=>hOwn.2 (Z f) j)
  let X:Fin k→ℂ:=F (fun j=>z ix (κ (.inr j)))
  have hRead (h:Fin 2) (v:Fin B→ℂ) :
      Φ (fun (a,b,f)=>E h a*v b*z ix f)=
        dotProduct X (fun r=>∑ b,Q r (h,b)*v b) := by
    have hh:=hReader h v (z ix)
    have hz (j:Fin c):(∑ f,z ix f*Z f j)=z ix j := by simp [Z,mul_ite]
    simp_rw [hz] at hh
    exact hh
  exact ⟨X,hRead⟩

theorem correct_multi {a B c r m k q:ℕ}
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
    (i:Fin m) (w:PriorCols1550 m q→ℂ)
    (hw:(priorTest1550 (T∘J) (Matrix.of (fun b j=>y (J j) b))
      Q i).mulVec w=0) :
    let W:=Function.extend J (w∘Sum.inl) (fun _=>0)
    let d:=evenDivisorDependency1225 T W e2 y z (J i)
    ∃ c0,(tangentMatrix x y z).mulVec c0=
      (tangentMatrix (fun j a=>x j a+p0 j a) y z-tangentMatrix x y z).mulVec d := by
  classical
  dsimp only
  let Y:Matrix (Fin B) (Fin m) ℂ:=Matrix.of (fun b j=>y (J j) b)
  let pE:Fin q→Fin a→ℂ:=fun g=>E g 0
  have hp : ∀ j a,p0 (J j) a=∑ g:Fin q,pE g a*T (J j)^2 := by
    intro j a
    rw [hp0,←Finset.sum_mul]
    exact mul_comm _ _
  refine physical_prior_correction_column1716 J T ht Y pE e1 e2 x p0 y z
    (fun _ _=>rfl) hX hp Q i w hw ?_
  intro Φ hAnn
  choose X hRead using fun g => multiRead (H g) T (htH g) (E g) x y z (hXH g) (hYH g)
      (Q g) (hQ g) (hKer g) (J i) Φ hAnn
  refine ⟨X,?_,?_⟩
  · intro g h
    obtain ⟨v,hv⟩:=physical_first_arm_lift2039 x y z (J i) (E g h)
    have hh:=hAnn v
    rw [hv,hRead] at hh
    exact hh
  · intro g v
    exact hRead g 0 v

theorem correct_multi_matrix {a B c r m k q R:ℕ}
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
    (w:Fin R→Fin m→PriorCols1550 m q→ℂ)
    (hw:∀ j i,(priorTest1550 (T∘J) (Matrix.of (fun b j=>y (J j) b))
      Q i).mulVec (w j i)=0) :
    let W:Matrix (ArmIndex a B c r) (Fin R×Fin m) ℂ:=fun a p=>
      evenDivisorDependency1225 T (Function.extend J (w p.1 p.2∘Sum.inl) (fun _=>0)) e2 y z (J p.2) a
    ∃ C:Matrix (ArmIndex a B c r) (Fin R×Fin m) ℂ,
      (tangentMatrix (fun j a=>x j a+p0 j a) y z-tangentMatrix x y z)*W=
        tangentMatrix x y z*C := by
  classical
  dsimp only
  have h (p:Fin R×Fin m) :=
    correct_multi J H T ht htH e1 e2 E x p0 y z
      hX hXH hp0 hYH Q hQ hKer p.2 (w p.1 p.2) (hw p.1 p.2)
  choose C hC using h
  refine ⟨fun a p=>C p a,?_⟩
  ext a p
  exact (congrFun (hC p) a).symm

#print axioms multiRead
#print axioms correct_multi_matrix
end
end RectangularH3.EvenDivisor

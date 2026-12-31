import FAV24IncidenceVandermonde2039
open RectangularH3 Matrix
open scoped BigOperators
namespace RectangularH3.FA2039S
noncomputable section
variable {a b r:Nat} (P:IncPlan a b r)

set_option maxHeartbeats 1200000 in
theorem incMomentA_nonzero (Y:Fin r→Fin b→ℂ) (i:Fin a) (j:Fin (P.M i))
 (s:Fin (P.M i)→ℂ) (hs:Function.Injective s)
 (G:Fin (P.f i)→{g:Fin a//g∈P.full i})
 (L0:∀_g:{g:Fin a//g∈P.full i},(Fin b→ℂ)→ₗ[ℂ]ℂ)
 (L1:Fin (P.f i)→((Fin b→ℂ)→ₗ[ℂ]ℂ))
 (h0:∀g h,L0 g (Y (incPoint P i h))=1)
 (h1:∀t h,L1 t (Y (incPoint P i h))=(s h)^(t.val+1))
 (hOwn0:∀g u,L0 g (Y (incPoint P g.val u))=0)
 (hOwn1:∀t u,L1 t (Y (incPoint P (G t).val u))=0)
 (hOwn:∀(g:{g:Fin a//g∈P.full i}) (α:Fin (P.M g.val)→ℂ),
   (∑u:Fin (P.M g.val),α u • Y (incPoint P g.val u))=0→α=0) :
 (incLocalA P Y i j).det≠0 := by
 classical
 let A:=incLocalA P Y i j
 let p:Fin (P.f i)→Fin (P.M i):=fun t=>((P.split i j) (.inl t)).val
 have pInj:Function.Injective p:=by
   intro t u he
   have hh:(P.split i j) (.inl t)=(P.split i j) (.inl u):=Subtype.ext he
   exact Sum.inl.inj ((P.split i j).injective hh)
 have pNe:∀t,p t≠j:=fun t=>((P.split i j) (.inl t)).property
 let pivot:Fin (P.f i+1)→Fin (P.M i):=Fin.cases j p
 have hpivot:Function.Injective pivot:=by
   intro v
   refine Fin.cases ?_ (fun t=>?_) v
   · intro w
     refine Fin.cases ?_ (fun u=>?_) w
     · intro _; rfl
     · intro he
       exact False.elim (pNe u (by simpa [pivot] using he.symm))
   · intro w
     refine Fin.cases ?_ (fun u=>?_) w
     · intro he
       exact False.elim (pNe t (by simpa [pivot] using he))
     · intro he
       exact congrArg Fin.succ (pInj (by simpa [pivot] using he))
 have ker:∀x:IncRows P i→ℂ,A.mulVec x=0→x=0:=by
   intro x hx
   let l:Fin (P.f i)→ℂ:=fun t=>x (P.piv i (.inl t))
   let o (g:{g:Fin a//g∈P.full i}):ℂ:=x (P.piv i (.inr ⟨g,.inl ()⟩))
   let own (g:{g:Fin a//g∈P.full i}) (u:Fin (P.M g.val)):ℂ:=
      x (P.piv i (.inr ⟨g,.inr u⟩))
   have row (g:{g:Fin a//g∈P.full i}) :
       (∑t:Fin (P.f i),l t • Y (incPoint P i (p t)))+
       (o g • Y (incPoint P i j)+∑u:Fin (P.M g.val),own g u • Y (incPoint P g.val u))=0 := by
     funext k
     have hh:=congrFun hx ⟨g,k⟩
     change (incLocalA P Y i j).mulVec x ⟨g,k⟩=0 at hh
     rw [incLocalRowGeneral] at hh
     change (∑t:Fin (P.f i),l t • Y (incPoint P i (p t))) k +
        ((o g • Y (incPoint P i j)) k + (∑u:Fin (P.M g.val),own g u • Y (incPoint P g.val u)) k)=0
     simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
     have e1:(∑t:Fin (P.f i),l t*Y (incPoint P i (p t)) k)=
          ∑t:Fin (P.f i),Y (incPoint P i (p t)) k*l t := by
       apply Finset.sum_congr rfl;intro t _;exact mul_comm _ _
     have e2:(∑u:Fin (P.M g.val),own g u*Y (incPoint P g.val u) k)=
          ∑u:Fin (P.M g.val),Y (incPoint P g.val u) k*own g u := by
       apply Finset.sum_congr rfl;intro u _;exact mul_comm _ _
     rw [e1,e2,mul_comm (o g)]
     exact hh
   have ord (g:{g:Fin a//g∈P.full i}): (∑t:Fin (P.f i),l t)+o g=0 := by
     have h:=congrArg (L0 g) (row g)
     simpa [map_add,map_sum,map_smul,h0,hOwn0,smul_eq_mul] using h
   have pow (t:Fin (P.f i)) :
       (∑u:Fin (P.f i),l u*(s (p u))^(t.val+1))+
         o (G t)*(s j)^(t.val+1)=0 := by
     have h:=congrArg (L1 t) (row (G t))
     simpa [map_add,map_sum,map_smul,h1,hOwn1,smul_eq_mul] using h
   let z:Fin (P.f i+1)→ℂ:=fun k=>s (pivot k)
   let β:Fin (P.f i+1)→ℂ:=Fin.cases (-(∑t:Fin (P.f i),l t)) l
   have hb (k:Fin (P.f i+1)) :
       (∑u:Fin (P.f i+1),(z u)^k.val*β u)=0 := by
     refine Fin.cases ?_ (fun t=>?_) k
     · rw [Fin.sum_univ_succ]
       simp [z,pivot,β]
     · have ho:o (G t)=-(∑u:Fin (P.f i),l u):=by
         have h:=ord (G t)
         linear_combination h
       have hp:=pow t
       rw [ho] at hp
       rw [Fin.sum_univ_succ]
       simp only [z,pivot,β,Fin.cases_zero,Fin.cases_succ,Fin.val_succ]
       rw [add_comm]
       -- Match the identical sums with scalar times on the left.
       have he:(∑u:Fin (P.f i),(s (p u))^(t.val+1)*l u)=
           ∑u:Fin (P.f i),l u*(s (p u))^(t.val+1) := by
         apply Finset.sum_congr rfl; intro u _; exact mul_comm _ _
       rw [he,mul_comm ((s j)^(t.val+1)) _]
       exact hp
   have hβ:=incPowerMatrix_kernel z (hs.comp hpivot) β hb
   have l0:∀t,l t=0:=fun t=>congrFun hβ t.succ
   have o0:∀g,o g=0:=by
     intro g
     simpa [l0] using ord g
   have own0:∀g,own g=0:=by
     intro g
     apply hOwn g (own g)
     simpa [l0,o0] using row g
   funext k
   change x k=0
   rw [←(P.piv i).apply_symm_apply k]
   rcases (P.piv i).symm k with t|⟨g,tag⟩
   · exact l0 t
   · rcases tag with uu|u
     · cases uu; exact o0 g
     · exact congrFun (own0 g) u
 have hinj:Function.Injective A.mulVec:=by
   intro x y h
   have hz:A.mulVec (x-y)=0:=by rw [Matrix.mulVec_sub,h,sub_self]
   exact sub_eq_zero.mp (ker (x-y) hz)
 exact ((Matrix.isUnit_iff_isUnit_det A).mp
   (Matrix.mulVec_injective_iff_isUnit.mp hinj)).ne_zero

#print axioms incMomentA_nonzero
end
end RectangularH3.FA2039S

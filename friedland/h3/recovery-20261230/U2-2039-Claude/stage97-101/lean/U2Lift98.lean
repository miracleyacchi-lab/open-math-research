import U2Poly97
import U2Drop62
open RectangularH3 RectangularH3.DuetU2 Submodule Matrix Module
namespace RectangularH3.U2Jan
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 40000
variable {a b c r K l:ℕ} {prv nxt:Fin a→Fin a} {d f:Fin a→ℕ}

def draw98 (C:Mix97 prv d f) (D:ID57 d f→Fin K→ℂ) (t:IBPt prv d f):=
  ∑ k:Lab prv d f t.1,C t.1 t.2 k • D (tag57 (prv:=prv) t.1 k)

theorem basis98 (C:Mix97 prv d f) (D:ID57 d f→Fin K→ℂ):
    draw98 C D = yC (fun i j=>D (.inl ⟨i,j⟩)) (fun i j=>D (.inr ⟨i,j⟩)) C:=by
  funext t
  unfold draw98 yC
  apply Finset.sum_congr rfl
  rintro (k|k|k) _ <;> rfl

theorem lift98 (g:Fin a) (ne:prv g≠g) (dim:b=d g+d (prv g)+f g+K)
    (C:Mix97 prv d f) (D:ID57 d f→Fin K→ℂ) (unit:C g=1)
    (zero:∀k:Lab prv d f g,D (tag57 (prv:=prv) g k)=0):
    ∃ (X:∀i,Fin (d i)→Fin b→ℂ) (F:∀i,Fin (f i)→Fin b→ℂ) (P:Matrix (Fin K) (Fin b) ℂ),
      (∀v,P.mulVec v=0→v∈span ℂ ((yC X F C) '' {t:IBPt prv d f|t.1=g})) ∧
      (∀t,P.mulVec (yC X F C t)=draw98 C D t):=by
  classical
  let tag:Lab prv d f g→ID57 d f:=tag57 (prv:=prv) g
  have h:b=Fintype.card (Set.range tag)+K:=by
    have tg:Function.Injective tag:=tagInj57 g ne
    rw [←Fintype.card_congr (Equiv.ofInjective tag tg)]
    simpa only [Lab,Fintype.card_sum,Fintype.card_fin,Nat.add_assoc] using dim
  obtain ⟨z,P,_,ker,pr⟩:=drop62 (Set.range tag) h D (by rintro _ ⟨k,rfl⟩;exact zero k)
  refine ⟨fun i j=>z (.inl ⟨i,j⟩),fun i j=>z (.inr ⟨i,j⟩),P,?_,?_⟩
  · intro v hv
    apply (show span ℂ (z '' Set.range tag)≤_ from ?_) (ker v hv)
    rw [←basis98]
    apply span_mono
    rintro _ ⟨_,⟨k,rfl⟩,rfl⟩
    refine ⟨⟨g,k⟩,rfl,?_⟩
    simp [draw98,unit,Matrix.one_apply,tag]
  intro t
  rw [←basis98]
  change P.mulVecLin (draw98 C z t)=_
  unfold draw98
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [map_smul]
  exact congrArg (fun y=>C t.1 t.2 k • y) (pr _)

section
variable {I:Type} [Fintype I] [DecidableEq I]
theorem jvec98 (lc uo vsc:I→ℂ) (P:Matrix (Fin K) (Fin b) ℂ)
    (y:I→Fin b→ℂ) (Y:I→Fin K→ℂ) (proj:∀i,P.mulVec (y i)=Y i)
    (u:I) (w:I→ℂ) :
    P.mulVec (jvec lc uo vsc y u w)=jvec lc uo vsc Y u w:=by
  change P.mulVecLin _=_
  unfold jvec
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul]
  change _ • P.mulVec (y i)=_
  rw [proj]
end

#print axioms lift98
#print axioms jvec98
end
end RectangularH3.U2Jan

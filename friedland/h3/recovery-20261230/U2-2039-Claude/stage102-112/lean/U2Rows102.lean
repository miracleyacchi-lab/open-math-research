import U2Fit100
open RectangularH3 RectangularH3.DuetU2 Submodule Matrix Module
namespace RectangularH3.U2Jan
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 40000
variable {a b c r K l:ℕ} {prv nxt:Fin a→Fin a} {d f:Fin a→ℕ}
variable {I J:Type} [Fintype I] [Fintype J]

theorem complement102 (e:J↪I) :
    ∃(n:ℕ) (φ:J ⊕ Fin n≃I),∀j,φ (.inl j)=e j:=by
  classical
  let p:I→Prop:=fun i=>i∈Set.range e
  let R:={i:I // ¬p i}
  let t:=Equiv.ofInjective e e.injective
  let φ:J ⊕ Fin (Fintype.card R)≃I:=
    (Equiv.sumCongr t (Fintype.equivFin R).symm).trans (Equiv.sumCompl p)
  exact ⟨_,φ,fun _=>rfl⟩

theorem complete102 [DecidableEq I] (e:J↪I) (v:J→I→ℂ) (li:LinearIndependent ℂ v):
    ∃C:Matrix I I ℂ,C.det≠0 ∧ ∀j,C (e j)=v j:=by
  obtain ⟨n,φ,hφ⟩:=complement102 e
  let S:=span ℂ (Set.range v)
  have dim:finrank ℂ (⊤:Submodule ℂ (I→ℂ))=finrank ℂ S+n:=by
    rw [finrank_top,Module.finrank_pi,show S=span ℂ (Set.range v) from rfl,finrank_span_eq_card li,
      ←Fintype.card_congr φ,Fintype.card_sum,Fintype.card_fin]
  obtain ⟨u,_,hu⟩:=extend_li S ⊤ le_top n dim
  have hu':=li_sum_of_quot S v (fun j=>subset_span ⟨j,rfl⟩) li u hu
  let C:Matrix I I ℂ:=Matrix.of (Sum.elim v u ∘ φ.symm)
  have cli:LinearIndependent ℂ (fun i=>C i):=hu'.comp φ.symm φ.symm.injective
  refine ⟨C,?_,fun j=>?_⟩
  · intro zero
    obtain ⟨w,hw,he⟩:=Matrix.exists_vecMul_eq_zero_iff.mpr zero
    apply hw
    rw [Matrix.vecMul_eq_sum] at he
    funext i
    exact Fintype.linearIndependent_iff.mp cli w he i
  rw [←hφ]
  funext i
  simp [C]

/-- Embed P-tuples as rows supported on a chosen set of basis positions. -/
def put102 [DecidableEq I] (e:J↪I):(J→ℂ)→ₗ[ℂ](I→ℂ) where
  toFun v i:=∑j,if e j=i then v j else 0
  map_add' v w:=by
    funext i
    simp only [Pi.add_apply,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    split <;>simp
  map_smul' c v:=by
    funext i
    simp only [Pi.smul_apply,RingHom.id_apply,smul_eq_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    split <;>simp

omit [Fintype I] in
theorem read102 [DecidableEq I] (e:J↪I) (v:J→ℂ) (j:J):put102 e v (e j)=v j:=by
  change (∑i,if e i = e j then v i else 0) = v j
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hi;exact if_neg (fun a=>hi (e.injective a))
  simp

omit [Fintype I] in
theorem inj102 [DecidableEq I] (e:J↪I):Function.Injective (put102 e):=by
  intro u v eq
  funext i
  rw [←read102 e u i,eq,read102]

theorem pair102 [DecidableEq I] (e:J↪I) (v:J→ℂ) (w:I→ℂ):
    (∑i,put102 e v i*w i)=∑j,v j*w (e j):=by
  simp only [put102,LinearMap.coe_mk,AddHom.coe_mk,Finset.sum_mul]
  rw [Finset.sum_comm]
  simp

theorem pairV102 [DecidableEq I] (e:J↪I) (v:J→ℂ) (w:I→Fin K→ℂ):
    (∑i,put102 e v i • w i)=∑j,v j • w (e j):=by
  funext k
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  exact pair102 e v (fun i=>w i k)

#print axioms complete102
#print axioms inj102
#print axioms pairV102
end
end RectangularH3.U2Jan

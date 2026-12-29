import Guard692
namespace RectangularH3.SharedSpine
end RectangularH3.SharedSpine
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 650000
set_option linter.unusedSimpArgs false
local instance (a b r : ℕ) : Fintype (RectangularH3.SharedSpine.MarkPairArm a b r) := by
  unfold RectangularH3.SharedSpine.MarkPairArm
  infer_instance

-- Paper724RankTwoExclusionReallyAddsAPairAtTheOriginalPhysicalPoint1620.lean
namespace RectangularH3.PaperPencil
open Module LinearMap Matrix Submodule
noncomputable section
/-- A single physical two-row minor suffices for independence of the pair.
No principle about arbitrary moving marks or unrelated parameters. -/
theorem paper724_two_vectors_independent_of_a_coordinate_minor1620 {m:ℕ}
    (v w:Fin m→ℂ)(i j:Fin m)(nz:v i*w j≠v j*w i):
    LinearIndependent ℂ (![v,w]:Fin 2→(Fin m→ℂ)):=by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro z h l
  have row(k:Fin m):z 0*v k+z 1*w k=0:=by
    have e:=congrFun h k
    simpa only [Fin.sum_univ_two,Pi.add_apply,Pi.zero_apply,Pi.smul_apply,
      smul_eq_mul,Matrix.cons_val_zero,Matrix.cons_val_one] using e
  have n:v i*w j-v j*w i≠0:=sub_ne_zero.mpr nz
  have z0:z 0=0:=by
    have eq:z 0*(v i*w j-v j*w i)=0:=calc
      _=(z 0*v i+z 1*w i)*w j-(z 0*v j+z 1*w j)*w i:=by ring
      _=0:=by rw [row,row];ring
    exact (mul_eq_zero.mp eq).resolve_right n
  have z1:z 1=0:=by
    have eq:z 1*(v i*w j-v j*w i)=0:=calc
      _=(z 0*v j+z 1*w j)*v i-(z 0*v i+z 1*w i)*v j:=by ring
      _=0:=by rw [row,row];ring
    exact (mul_eq_zero.mp eq).resolve_right n
  fin_cases l
  · exact z0
  · exact z1

/-- Apply the already checked 7.61 rank-two open to all quotients, not a
new rank-two exclusion proof. If both quotient arms survive and their
actual joint image has dimension ≥2, one of the ORIGINAL r labels
adds independent vectors; no fictitious pair (x_j,y_l) is selected. -/
theorem paper724_one_more_genuine_joint_pair_in_any_surviving_quotient1620 {a b c:ℕ}
    (ha:7≤a)(hb:a≤b)(hc:a+b-2+5≤c):
    let r:=expected a b c
    Contact.Generic (fun z:PaperPairOnly2135 a b r→ℂ=>∀(n:ℕ)
      (A:Fin n→Fin a→ℂ)(C:Fin n→Fin b→ℂ),A≠0→C≠0→
      1<finrank ℂ (span ℂ (Set.range (fun x:Fin a=>fun i:Fin n=>A i x))⊔
        span ℂ (Set.range (fun y:Fin b=>fun i:Fin n=>C i y)) :Submodule ℂ (Fin n→ℂ))→
      ∃k:Fin r,LinearIndependent ℂ (![fun i=>∑x,A i x*z (.inl (k,x)),
                                         fun i=>∑y,C i y*z (.inr (k,y))]:Fin 2→Fin n→ℂ)):=by
  classical
  dsimp only
  obtain ⟨g,hg,guard⟩:=twoDirections692 ha hb hc
  refine ⟨g,hg,?_⟩;intro z hz n A C ha0 hc0 dim
  by_contra! no
  have minors(k:Fin (expected a b c))(i j:Fin n):
      (∑x,A i x*z (.inl (k,x)))*(∑y,C j y*z (.inr (k,y)))=
      (∑x,A j x*z (.inl (k,x)))*(∑y,C i y*z (.inr (k,y))):=by
    by_contra neq
    exact no k (paper724_two_vectors_independent_of_a_coordinate_minor1620
      (fun i=>∑x,A i x*z (.inl (k,x))) (fun i=>∑y,C i y*z (.inr (k,y))) i j neq)
  rcases guard z hz n A C minors with a0|c0|⟨v,hv,alongA,alongC⟩
  · exact ha0 a0
  · exact hc0 c0
  · let line:=span ℂ ({v}:Set (Fin n→ℂ))
    have arm {I:Type}(s:I→Fin n→ℂ)(along:∀x,∃d:ℂ,∀i,s x i=d*v i):
        span ℂ (Set.range s)≤line:=by
      apply span_le.mpr
      rintro _ ⟨x,rfl⟩
      obtain ⟨d,eq⟩:=along x
      have e:s x=d • v:=funext eq
      rw [e]
      exact line.smul_mem d (subset_span (Set.mem_singleton _))
    have le:=Submodule.finrank_mono (sup_le
      (arm (fun x i=>A i x) alongA) (arm (fun y i=>C i y) alongC))
    have one:finrank ℂ line=1:=finrank_span_singleton hv
    omega
end
end RectangularH3.PaperPencil

-- Paper724OneOriginalMarksGuardWorksBeforeChoosingThePhysicalTwoArmSubspace1645.lean
namespace RectangularH3.PaperPencil
open Module Submodule LinearMap
noncomputable section
/-- No lifted coordinate arrays are supplied at the consumer. On the same
old 7.61 open, take the quotient by an arbitrary fixed prefix in the actual
complex two-arm ambient space. The new pair consists of original
simultaneously labelled marked X and Y values, before taking coordinates. -/
theorem paper724_one_mark_guard_precedes_every_raw_dependent_ambient_and_prefix1645
    {a b c:ℕ}
    (ha:7≤a)(hb:a≤b)(hc:a+b-2+5≤c):
    let r:=expected a b c
    Contact.Generic (fun z:PaperPairOnly2135 a b r→ℂ=>∀(V:Type)[AddCommGroup V][Module ℂ V][Module.Finite ℂ V](A:Fin a→V)(C:Fin b→V)
      (N:Submodule ℂ V), span ℂ (Set.range A)⊔span ℂ (Set.range C)=⊤→
      (¬span ℂ (Set.range A)≤N)→(¬span ℂ (Set.range C)≤N)→1<finrank ℂ (V⧸N)→
      ∃k:Fin r,LinearIndependent ℂ
        (N.mkQ ∘ (![∑x,z (.inl (k,x)) • A x,∑y,z (.inr (k,y)) • C y]:Fin 2→V))):=by
  classical
  dsimp only
  obtain ⟨q,hq,hit⟩:=paper724_one_more_genuine_joint_pair_in_any_surviving_quotient1620 ha hb hc
  refine ⟨q,hq,?_⟩;intro z hz V vadd vmod vfin A C N total aliveA aliveC room
  let n:=finrank ℂ (V⧸N)
  let e:(V⧸N)≃ₗ[ℂ](Fin n→ℂ):=(Module.finBasis ℂ (V⧸N)).equivFun
  let t:=e.toLinearMap.comp N.mkQ
  have onto:Function.Surjective t:=e.surjective.comp N.mkQ_surjective
  have surviving {I:Type}(u:I→V)(notIn:¬span ℂ (Set.range u)≤N):
      (fun i j=>(t (u j)) i)≠0:=by
    intro eq;apply notIn;apply span_le.mpr
    rintro _ ⟨j,rfl⟩
    apply (Submodule.Quotient.mk_eq_zero N).mp
    apply e.injective
    rw [map_zero]
    funext i
    exact congrFun (congrFun eq i) j
  have whole:span ℂ (Set.range (t ∘ A))⊔span ℂ (Set.range (t ∘ C))=⊤:=by
    have hh:=congrArg (Submodule.map t) total
    simpa only [Submodule.map_sup,Submodule.map_span,←Set.range_comp,Submodule.map_top,
      range_eq_top.mpr onto] using hh
  have cd:1<finrank ℂ (span ℂ (Set.range (t ∘ A))⊔span ℂ (Set.range (t ∘ C)):Submodule ℂ (Fin n→ℂ)):=by
    rw [whole,finrank_top];simpa [n] using room
  obtain ⟨k,ind⟩:=hit z hz n (fun i x=>(t (A x)) i) (fun i y=>(t (C y)) i)
    (surviving A aliveA) (surviving C aliveC) cd
  refine ⟨k,LinearIndependent.of_comp e.toLinearMap ?_⟩
  convert ind using 1
  funext j i
  have cases2 : j=0 ∨ j=1 := (by decide : ∀ j:Fin 2, j=0 ∨ j=1) j
  rcases cases2 with rfl|rfl <;>
    simp only [Function.comp_apply,Matrix.cons_val_one,Matrix.cons_val_zero,
      LinearMap.coe_comp,LinearEquiv.coe_coe,map_sum,map_smul,Finset.sum_apply,
      Pi.smul_apply,smul_eq_mul,t,LinearMap.comp_apply,mul_comm]
end
end RectangularH3.PaperPencil

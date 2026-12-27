import U2TheFiniteComplexCoefficientsOfOriginalGlobalOwnerAndAdjugateSenderMatricesAreFrozenOnceAndTheirActualMixedColumnDeterminantsTransportAcrossAllLocalSpecializationsWithoutAnyRationalCoefficientHypothesisDec27OriginalSmallTopologyCacheR3
import U2AllTrueRegularMarksAndOriginalFullRankAtOneChart1225
namespace RectangularH3.Gale
open MvPolynomial Matrix IntermediateField LinearMap
open scoped Classical BigOperators
noncomputable section
/-- Simultaneously impose a real additional principal open on the
same parameters as the genuine projective minor test. Its defining
polynomial lives in an actual fixed diagonal minor; it is neither
presumed to be nonzero at any of the original local points nor moved
through a new uncontrolled complex embedding. -/
theorem u2_the_original_complex_hybrid_sender_minor_system_is_jointly_compatible_with_every_other_real_principal_open_on_the_same_coordinates_dec27
 {J G:Type}[Fintype J][Fintype G][Nonempty G]{n k N:ℕ}(nk:0<k)(nN:0<N)
 (tag:J→G→Fin N→Bool)(C:J→G→Fin N→Fin N→MvPolynomial (Fin n) ℂ)
 (A:J→G→Fin N→Fin N→Fin k→MvPolynomial (Fin n) ℂ)(reg:(Fin n→ℂ)→Prop)
 (orig:Contact.Generic reg)
 (localWitness:∀j,∃p:Fin n→ℂ,∀v:Fin k→ℂ,(∃l,v l≠0)→∃g,
   (u2_actual_polynomial_receiver_and_sender_minor_table_dec27 (tag j g) (C j g) (A j g) p v).det≠0):
 ∃p:Fin n→ℂ,reg p ∧ ∀j (v:Fin k→ℂ),(∃l,v l≠0)→∃g,
  (u2_actual_polynomial_receiver_and_sender_minor_table_dec27 (tag j g) (C j g) (A j g) p v).det≠0:=by
 classical
 obtain ⟨f,nz,forces⟩:=orig
 let left:Fin N:=⟨0,nN⟩
 let mat:Matrix (Fin N) (Fin N) (MvPolynomial (Fin n) ℂ):=diagonal (fun i=>if i=left then f else 1)
 let tg:Option J→G→Fin N→Bool:=Option.elim' (fun _ _=>false) tag
 let cc:Option J→G→Fin N→Fin N→MvPolynomial (Fin n) ℂ:=Option.elim' (fun _=>mat) C
 let aa:Option J→G→Fin N→Fin N→Fin k→MvPolynomial (Fin n) ℂ:=Option.elim' (fun _ _ _ _=>0) A
 have pay(g:G)(p:Fin n→ℂ)(v:Fin k→ℂ):
  (u2_actual_polynomial_receiver_and_sender_minor_table_dec27 (tg none g) (cc none g) (aa none g) p v).det=eval p f:=by
  have eq:u2_actual_polynomial_receiver_and_sender_minor_table_dec27 (tg none g) (cc none g) (aa none g) p v=mat.map (eval p):=by ext i j;rfl
  rw [eq,←RingHom.map_det,show mat.det=f by simp [mat,Matrix.det_diagonal]]
 have test(j:Option J):∃p:Fin n→ℂ,∀v:Fin k→ℂ,(∃l,v l≠0)→∃g,
  (u2_actual_polynomial_receiver_and_sender_minor_table_dec27 (tg j g) (cc j g) (aa j g) p v).det≠0:=by
  cases j with
  | some j=>exact localWitness j
  | none=>
    obtain ⟨p,hit⟩:∃p:Fin n→ℂ,eval p f≠0:=(show Contact.Generic (fun p:Fin n→ℂ=>eval p f≠0) from ⟨f,nz,fun _ h=>h⟩).nonempty
    refine ⟨p,fun v _=>⟨Classical.choice (inferInstance:Nonempty G),?_⟩⟩
    rwa [pay]
 obtain ⟨_,p,_,done⟩:=u2_all_real_complex_polynomial_polar_tables_and_actual_projective_sender_columns_of_the_true_unrounded_fourteen_survive_on_one_table_of_original_pairs_without_any_coefficient_restriction_dec27 tg cc aa test
 have someG:=done none (fun _:Fin k=>(1:ℂ)) ⟨⟨0,nk⟩,one_ne_zero⟩
 obtain ⟨g,gp⟩:=someG
 refine ⟨p,forces p (by rwa[pay] at gp),fun j=>done (some j)⟩

/-- Apply it on the ORIGINAL raw L entries, before the spectral
specialization. The eleven lists each provide their actual eigenbasis
in ker β and normalized physical anchor. Input only the actual local
minor successes; no spectral/anchor supplier or common-good-point
assumption. -/
theorem u2_the_actual_local_hybrid_polynomial_fourteens_and_every_real_physical_eigenbasis_and_anchor_are_recoverable_on_the_same_true_raw_L_table_after_a_single_shared_spectral_specialization_dec27
 {J G:Type}[Fintype J][Fintype G][Nonempty G]{B u f k N:ℕ}(nk:0<k)(nN:0<N)(g0:Fin (B+1))
 (ord:U2CutRaw1314 B u f≃Fin (Fintype.card (U2CutRaw1314 B u f)))
 (tag:J→G→Fin N→Bool)(C:J→G→Fin N→Fin N→MvPolynomial (Fin (Fintype.card (U2CutRaw1314 B u f))) ℂ)
 (A:J→G→Fin N→Fin N→Fin k→MvPolynomial (Fin (Fintype.card (U2CutRaw1314 B u f))) ℂ)
 (localWitness:∀j,∃p,∀v:Fin k→ℂ,(∃l,v l≠0)→∃g,
   (u2_actual_polynomial_receiver_and_sender_minor_table_dec27 (tag j g) (C j g) (A j g) p v).det≠0):
 ∃p,(∀j (v:Fin k→ℂ),(∃l,v l≠0)→∃g,
   (u2_actual_polynomial_receiver_and_sender_minor_table_dec27 (tag j g) (C j g) (A j g) p v).det≠0) ∧
 ∀l:Fin u⊕Fin f,∃(θ:Fin B→ℂ)(basis:Basis (Fin B) ℂ (ker (u2OriginalSumCovector1254 ℂ B)))(Y:Fin (B+1)→ℂ),
   (∀i,u2EntireOriginalL1342 (p∘ord) l (basis i).val=θ i • (basis i).val) ∧
   Y-u2EntireOriginalL1342 (p∘ord) l Y=Pi.single g0 1 ∧ u2OriginalSumCovector1254 ℂ B Y=1:=by
 classical
 let M(l:Fin u⊕Fin f):Matrix (Fin B) (Fin B) (MvPolynomial (Fin (Fintype.card (U2CutRaw1314 B u f))) ℂ):=
  fun i j=>X (ord (l,i,j.succ))-X (ord (l,i,0))
 have reg:Contact.Generic (fun p=>∀l:Fin u⊕Fin f,((M l).map (eval p)).charpoly.Separable ∧
   ((M l).map (eval p)).charpoly.eval 1≠0):=by
  apply Contact.generic_forall;intro l
  apply m2_regular_spectrum_open6592135
  obtain ⟨Q,sep,no1⟩:=m2_explicit_regular_diag6592135 B
  let z:U2CutRaw1314 B u f→ℂ:=fun t=>Fin.cases 0 (fun j=>Q t.2.1 j) t.2.2
  have e:(M l).map (eval (z∘ord.symm))=Q:=by
   ext i j
   change eval (z∘ord.symm) (X (ord (l,i,j.succ))-X (ord (l,i,0)))=Q i j
   simp [z]
  exact ⟨z∘ord.symm,e ▸ And.intro sep no1⟩
 obtain ⟨p,regular,tests⟩:=u2_the_original_complex_hybrid_sender_minor_system_is_jointly_compatible_with_every_other_real_principal_open_on_the_same_coordinates_dec27 nk nN tag C A _ reg localWitness
 refine ⟨p,tests,?_⟩
 intro l
 let L:Matrix (Fin B) (Fin (B+1)) ℂ:=Matrix.of fun i j=>p (ord (l,i,j))
 have iden:(M l).map (eval p)=Matrix.of (fun i j:Fin B=>L i j.succ-L i 0):=by ext i j;simp [M,L]
 have beta:u2OriginalSumCovector1254 ℂ B (Pi.single g0 1)=1:=by change (∑i,(Pi.single g0 1:Fin (B+1)→ℂ) i)=1;simp [Pi.single_apply]
 obtain ⟨θ,bas,Y,_,_,ev,anc,norm,_⟩:=u2_actual_original_all_eigenmarks_and_anchor1254 L _ iden (regular l).1 (regular l).2 (Pi.single g0 1) beta
 exact ⟨θ,bas,Y,ev,anc,norm⟩
end
end RectangularH3.Gale

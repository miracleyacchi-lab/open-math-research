import Max691
import Next693
import Side689
namespace RectangularH3.SharedSpine
end RectangularH3.SharedSpine
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 650000
set_option linter.unusedSimpArgs false
local instance (a b r : ℕ) : Fintype (RectangularH3.SharedSpine.MarkPairArm a b r) := by
  unfold RectangularH3.SharedSpine.MarkPairArm
  infer_instance

-- Paper724SingleOriginalMarksTestGivesOnlyRealOffOwnerPairsInEveryTrueArmQuotient1651.lean
namespace RectangularH3.PaperPencil
open LinearMap Module Submodule MvPolynomial
noncomputable section
/-- At one original marked point, use two true source contractions, the
self-normal identities, and the afterwards-chosen quotient. The returned
label is provably not its owner. No new mark or independent F. -/
theorem paper724_original_common_marks_supply_one_genuine_new_peer_in_every_surviving_quotient1651
    {a b c:ℕ}(ha:7≤a)(hb:a≤b)(hc:a+b-2+5≤c)(br:b≤expected a b c):
    let r:=expected a b c
    Contact.Generic (fun z:PaperPairOnly2135 a b r→ℂ=>
      let x:=fun (k:Fin r)(i:Fin a)=>z (.inl (k,i))
      let y:=fun (k:Fin r)(i:Fin b)=>z (.inr (k,i))
      span ℂ (Set.range x)=⊤ ∧ span ℂ (Set.range y)=⊤ ∧
      ∀(V:Type)[AddCommGroup V][Module ℂ V][Module.Finite ℂ V]
        (A:(Fin a→ℂ)→ₗ[ℂ]V)(C:(Fin b→ℂ)→ₗ[ℂ]V)(o:Fin r),
        A (x o)=0→C (y o)=0→ range A⊔range C=⊤→
        ∀N:Submodule ℂ V,(¬range A≤N)→(¬range C≤N)→1<finrank ℂ (V⧸N)→
        ∃k:{k:Fin r//k≠o},LinearIndependent ℂ
           (N.mkQ ∘ (![A (x k.val),C (y k.val)]:Fin 2→V))):=by
  classical
  let r:=expected a b c
  obtain ⟨q,hq,test⟩:=paper724_one_mark_guard_precedes_every_raw_dependent_ambient_and_prefix1645 ha hb hc
  let px:Fin r×Fin a↪PaperPairOnly2135 a b r:=Function.Embedding.inl
  let py:Fin r×Fin b↪PaperPairOnly2135 a b r:=Function.Embedding.inr
  obtain ⟨qx,hx,tx⟩:=high_original_mark_axis_open2227 px (Fin.castLEEmb (hb.trans br)) ⟨0,by omega⟩
  obtain ⟨qy,hy,ty⟩:=high_original_mark_axis_open2227 py (Fin.castLEEmb br) ⟨0,by omega⟩
  refine ⟨q*(qx*qy),mul_ne_zero hq (mul_ne_zero hx hy),?_⟩
  intro z nz
  rw [map_mul,map_mul,mul_ne_zero_iff,mul_ne_zero_iff] at nz
  let x:=fun (k:Fin r)(i:Fin a)=>z (.inl (k,i))
  let y:=fun (k:Fin r)(i:Fin b)=>z (.inr (k,i))
  have x0:span ℂ (Set.range x)=⊤:=(tx z nz.2.1).1
  have y0:span ℂ (Set.range y)=⊤:=(ty z nz.2.2).1
  refine ⟨x0,y0,?_⟩
  intro V vadd vmod vfin A C o za zc top N na nc room
  let ax:=fun i:Fin a=>A (Pi.single i 1)
  let cy:=fun j:Fin b=>C (Pi.single j 1)
  have ra:span ℂ (Set.range ax)=range A:=(paper724_basis_and_off_owner_marks_span_the_true_unchanged_arm1649 A x o za x0).2
  have rc:span ℂ (Set.range cy)=range C:=(paper724_basis_and_off_owner_marks_span_the_true_unchanged_arm1649 C y o zc y0).2
  obtain ⟨k,ind⟩:=test z nz.1 V ax cy N (by rwa [ra,rc])
    (by rwa [ra]) (by rwa [rc]) room
  have la:(∑i,z (.inl (k,i)) • ax i)=A (x k):=
    paper724_the_original_contraction_is_the_true_mark_combination1649 A (x k)
  have lc:(∑i,z (.inr (k,i)) • cy i)=C (y k):=
    paper724_the_original_contraction_is_the_true_mark_combination1649 C (y k)
  rw [la,lc] at ind
  have other:k≠o:=by
    intro eq;subst k
    apply ind.ne_zero 0
    change N.mkQ (A (x o))=0
    change A (x o)=0 at za
    rw [za,map_zero]
  exact ⟨⟨k,other⟩,ind⟩
end
end RectangularH3.PaperPencil

import Width712
namespace RectangularH3.PaperPencil
open Matrix Module LinearMap Submodule MvPolynomial RectangularH3.SharedSpine
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 28000

theorem basis713 {E : Type} [Fintype E] (V:Submodule ℂ (E→ℂ)) :
    ∃ Z : Matrix E (Fin (finrank ℂ V)) ℂ, range Z.mulVecLin = V ∧ Function.Injective Z.mulVec := by
  classical
  let b:=(Module.finBasis ℂ V).equivFun.symm
  let f:=V.subtype.comp b.toLinearMap
  let Z:=LinearMap.toMatrix' f
  have eq (x) : Z *ᵥ x = f x := LinearMap.toMatrix'_mulVec f x
  refine ⟨Z,?_,?_⟩
  · ext x
    constructor
    · rintro ⟨y,rfl⟩
      change Z *ᵥ y ∈ V
      rw [eq];exact (b y).property
    intro hx
    obtain ⟨y,hy⟩:=b.surjective ⟨x,hx⟩
    exact ⟨y,(eq y).trans (congrArg Subtype.val hy)⟩
  intro x y h
  rw [eq,eq] at h
  exact b.injective (Subtype.ext h)

theorem drop713 {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {k w:ℕ} (C:Fin (k+1)→Submodule ℂ V) (hw:2≤w)
    (dim : ∀i,finrank ℂ (C i)+w=finrank ℂ V)
    (cost : ∀i, i≠0 → finrank ℂ (C 0⊔C i : Submodule ℂ V)+2≤finrank ℂ V)
    (dead : ∀x:V,(∀i,x∈C i)→x=0) :
    finrank ℂ V≤w+k*(w-2) := by
  classical
  let S (s:Finset (Fin (k+1))) : Submodule ℂ V:=C 0⊓⨅i∈s,C i
  have step (s:Finset (Fin (k+1))) (hz:0∉s) :
      finrank ℂ (C 0)≤finrank ℂ (S s)+s.card*(w-2):=by
    induction s using Finset.induction_on with
    | empty =>
      have e:S ∅=C 0:=by ext x;simp [S]
      rw [e];simp
    | @insert i s h ih =>
      have si : i≠0:= by rintro rfl;exact hz (Finset.mem_insert_self _ _)
      have d:=ih (fun t=>hz (Finset.mem_insert_of_mem t))
      have low:=Submodule.finrank_mono
        (sup_le_sup_right (show S s≤C 0 from inf_le_left) (C i))
      have t:=Submodule.finrank_sup_add_finrank_inf_eq (S s) (C i)
      have val:S (insert i s)=S s⊓C i:=by
        ext x
        simp only [S,Submodule.mem_inf,Submodule.mem_iInf,Finset.mem_insert]
        constructor
        · rintro ⟨h0,h1⟩
          exact ⟨⟨h0,fun t ht=>h1 t (.inr ht)⟩,h1 i (.inl rfl)⟩
        rintro ⟨⟨h0,h1⟩,h2⟩
        refine ⟨h0,?_⟩
        rintro t (rfl|ht)
        · exact h2
        exact h1 t ht
      rw [val,Finset.card_insert_of_notMem h,Nat.add_mul,one_mul]
      have :=dim i
      have :=cost i si
      omega
  let s:=Finset.univ.erase (0:Fin (k+1))
  have last:S s=⊥:=by
    apply eq_bot_iff.mpr
    intro x hx
    apply dead
    intro i
    by_cases h:i=0
    · rw [h];exact hx.1
    exact (Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp hx.2 i)
      (Finset.mem_erase.mpr ⟨h,Finset.mem_univ _⟩)
  have tail:=step s (Finset.notMem_erase _ _)
  rw [last,finrank_bot,show s.card=k by simp [s]] at tail
  have :=dim 0
  omega

theorem lower713 {E J R T : Type} [Fintype E] [Fintype J] [Fintype R] [Fintype T]
    (A:Matrix T E ℂ) (M:Matrix E R ℂ) (Z:Matrix E J ℂ) (inc:range M.mulVecLin≤range Z.mulVecLin) :
    (A*M).rank≤(A*Z).rank:=by
  unfold Matrix.rank
  rw [Matrix.mulVecLin_mul,Matrix.mulVecLin_mul,LinearMap.range_comp,LinearMap.range_comp]
  exact Submodule.finrank_mono (Submodule.map_mono inc)
#print axioms drop713
end
end RectangularH3.PaperPencil

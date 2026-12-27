import U2AllActualNativeMixedSendersFitOneFloorSupportedGaleCoefficientBankWheneverEachOriginalFourteenPaysItsPermittedPrefixAndEveryPrefixBudgetHoldsWithoutReassigningEarlierCoefficientsDec27
namespace RectangularH3.Gale
open Module LinearMap Submodule
open scoped BigOperators
noncomputable section
/-- Actual per-edge pencils, one permitted receiver at a time.  A single
native sender direction always sees only the first b(i) receiver quotients.
Do NOT require nonzero evaluation onto the whole collection of receivers.
The shape may be arbitrarily nonuniform; each previous coefficient is kept. -/
theorem u2_every_one_of_the_actual_original_allowed_receiver_rows_supplies_its_own_true_fourteen_then_the_single_combined_triangular_sender_array_has_full_column_rank_without_using_any_forbidden_coefficient_dec27
 {G Z Q:Type*}[AddCommGroup G][Module ℂ G][AddCommGroup Z][Module ℂ Z][FiniteDimensional ℂ Z]
 [AddCommGroup Q][Module ℂ Q][FiniteDimensional ℂ Q]
 (m n:ℕ)(A:Fin n→Fin m→G→ₗ[ℂ](Z→ₗ[ℂ]Q))(b:Fin n→ℕ)
 (limit:∀i,b i≤m)(order:Monotone b)
 (fourteen:∀i (j:Fin m),j.val<b i→∀z:Z,z≠0→Function.Surjective (fun g:G=>A i j g z))
 (budget:∀i:Fin n,(i.val+1)*finrank ℂ Z≤b i*finrank ℂ Q):
 ∃g:Fin n→Fin m→G,(∀i (j:Fin m),b i≤j.val→g i j=0) ∧
 Function.Injective (fun z:Fin n→Z=>fun j:Fin m=>∑i:Fin n,(A i j (g i j)) (z i)):=by
 classical
 let V(i:Fin n):Submodule ℂ (Fin m→Q):=Submodule.pi Set.univ (fun j=>if j.val<b i then ⊤ else ⊥)
 have mem(i:Fin n)(q:Fin m→Q):q∈V i ↔ ∀j:Fin m,b i≤j.val→q j=0:=by
  constructor
  · intro h j no
    have atJ: q j∈(if j.val<b i then (⊤:Submodule ℂ Q) else ⊥):=h j (Set.mem_univ _)
    simpa only [if_neg (not_lt.mpr no),Submodule.mem_bot] using atJ
  · intro h j _
    by_cases yes:j.val<b i
    · simp [yes]
    · simpa [yes] using h j (Nat.le_of_not_gt yes)
 have nested:∀i j,i≤j→V i≤V j:=by
  intro i j ij q inV
  exact (mem j q).mpr (fun k h=>(mem i q).mp inV k ((order ij).trans h))
 let maps(i:Fin n)(g:Fin m→G):Z→ₗ[ℂ](Fin m→Q):=LinearMap.pi (fun j=>if j.val<b i then A i j (g j) else 0)
 let B(i:Fin n):(Fin m→G)→ₗ[ℂ](Z→ₗ[ℂ](Fin m→Q)):= {
   toFun:=maps i
   map_add':=by intro g h;ext z j;by_cases yes:j.val<b i <;>simp [maps,yes]
   map_smul':=by intro c g;ext z j;by_cases yes:j.val<b i <;>simp [maps,yes] }
 have allowed:∀i g z,B i g z∈V i:=by
  intro i g z
  apply (mem _ _).mpr
  intro j h
  simp [B,maps,not_lt.mpr h]
 have whole(i:Fin n)(z:Z)(nz:z≠0)(q:Fin m→Q)(hq:q∈V i):∃g:Fin m→G,B i g z=q:=by
  have choices(j:Fin m):∃c:G,(if j.val<b i then A i j c z else 0)=q j:=by
    by_cases yes:j.val<b i
    · obtain ⟨c,ce⟩:=fourteen i j yes z nz (q j);exact ⟨c,by simpa [yes] using ce⟩
    · exact ⟨0,by simp [yes,(mem i q).mp hq j (Nat.le_of_not_gt yes)]⟩
  choose gg hgg using choices
  refine ⟨gg,?_⟩
  funext j
  by_cases yes:j.val<b i <;> simpa [B,maps,yes] using hgg j
 have dimension(i:Fin n):b i*finrank ℂ Q≤finrank ℂ (V i):=by
  let lift:(Fin (b i)→Q)→ₗ[ℂ](Fin m→Q):=LinearMap.pi (fun j=>if yes:j.val<b i then LinearMap.proj (⟨j.val,yes⟩:Fin (b i)) else 0)
  let inside:=lift.codRestrict (V i) (fun z=>(mem i _).mpr (fun j no=>by simp [lift,not_lt.mpr no]))
  have inj:Function.Injective inside:=by
    intro x y eq;funext j
    let k:Fin m:=⟨j.val,lt_of_lt_of_le j.isLt (limit i)⟩
    have same:=congrFun (congrArg Subtype.val eq) k
    simpa [inside,lift,k,j.isLt] using same
  have lower:=LinearMap.finrank_le_finrank_of_injective inj
  simpa [Module.finrank_pi_fintype] using lower
 obtain ⟨g,inj⟩:=u2_the_actual_triangular_supported_native_gale_bank_has_one_injective_joint_coefficient_choice_on_all_original_senders_from_exactly_their_prefix_budgets_and_local_shared_fourteens_dec27 n B V nested allowed whole (fun i=>(budget i).trans (dimension i))
 let h(i:Fin n)(j:Fin m):G:=if j.val<b i then g i j else 0
 refine ⟨h,fun i j no=>if_neg (not_lt.mpr no),?_⟩
 intro x y eq
 apply inj
 funext j
 have apply(z:Fin n→Z):(∑i:Fin n,B i (g i) (z i)) j=∑i:Fin n,A i j (h i j) (z i):=by
  rw [Finset.sum_apply]
  apply Finset.sum_congr rfl;intro i _
  by_cases yes:j.val<b i <;> simp [B,maps,h,yes]
 rw [apply,apply]
 exact congrFun eq j
end
end RectangularH3.Gale

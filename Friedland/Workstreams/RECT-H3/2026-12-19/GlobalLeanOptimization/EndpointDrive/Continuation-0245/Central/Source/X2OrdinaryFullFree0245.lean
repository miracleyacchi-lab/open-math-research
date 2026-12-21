import X2NativeRadoConsume0245

namespace RectangularH3.X2
open RectangularH3.X1 Module

/-- A genuinely spanning selection of projected second vectors supplies
all matrices in the free-third geometry on exactly the same labels. -/
theorem ordinary_full_free_top0245 {K I J L : Type*} [Field K] [DecidableEq L]
    (y : L→I→K) (s : Finset L)
    (h : Function.Surjective (Fintype.linearCombination K (fun l : s => y l))) :
    s.sup (fun l => (freeThirdColumn0134 (J:=J) (y l)).range)=⊤ := by
  classical
  apply top_unique
  intro w _
  choose c hc using fun j : J => h (fun i : I => w (i,j))
  have hl (l : s) : freeThirdColumn0134 (y l) (fun j => c j l) ∈
      s.sup (fun l => (freeThirdColumn0134 (J:=J) (y l)).range) :=
    Finset.le_sup (f := fun l => (freeThirdColumn0134 (J:=J) (y l)).range) l.property
      (LinearMap.mem_range_self _ _)
  have hs : (∑ l : s, freeThirdColumn0134 (y l) (fun j => c j l)) ∈
      s.sup (fun l => (freeThirdColumn0134 (J:=J) (y l)).range) :=
    Submodule.sum_mem _ fun l _ => hl l
  have he : (∑ l : s, freeThirdColumn0134 (y l) (fun j => c j l))=w := by
    funext r
    simpa [Fintype.linearCombination_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm]
      using congrFun (hc r.2) r.1
  rwa [he] at hs

variable {K G I J : Type*} [Field K]
variable {B Q T W WP WC : G→Type*}
variable [∀u,Fintype (B u)] [∀u,Fintype (Q u)] [∀u,Fintype (T u)]
variable [∀u,Fintype (W u)] [∀u,Fintype (WP u)] [∀u,Fintype (WC u)]
variable [Fintype I] [Fintype J] [DecidableEq (rawBasic0134 (B:=B))]

theorem literal_ordinary_profile_saturates0245
    (A : X2RawReceiver0134 K G I J B Q T W WP WC) (i j : G)
    (s t : Finset (rawBasic0134 (B:=B))) (hst : s⊆t)
    (h : Function.Surjective (Fintype.linearCombination K (fun l : s => A.freeBasicY l))) :
    literalAugProfile0245 A i j t =
      finrank K ((I×J→K) ⧸ Submodule.span K (Set.range (A.core i j))) := by
  let H := Submodule.span K (Set.range (A.core i j))
  have ht : t.sup (fun l => (freeThirdColumn0134 (J:=J) (A.freeBasicY l)).range)=⊤ :=
    top_unique ((ordinary_full_free_top0245 A.freeBasicY s h).ge.trans (Finset.sup_mono hst))
  rw [literal_profile_quotient_read0245,finite_sup_map_mkQ0113,ht,Submodule.map_top]
  change finrank K ↑(LinearMap.range H.mkQ)=_
  rw [LinearMap.range_eq_top.mpr H.mkQ_surjective]
  exact finrank_top K _

#print axioms ordinary_full_free_top0245
#print axioms literal_ordinary_profile_saturates0245
end RectangularH3.X2

import AxisSplitStack
import AxisPivotPrep

/-! Actual private groups and shared pivot labels, with scalar
weights fixed across all changes of the underlying radial labels. -/
namespace RectangularH3.AxisGraph.Split
open Nodal Gale
noncomputable section

abbrev Pos (H S P : Type) := (H × S) ⊕ P
variable {A B R H S P : Type} [Fintype A] [Fintype B] [Fintype H] [Fintype S] [Fintype P]
variable [DecidableEq A] [DecidableEq B] [DecidableEq H]

def tag (g : H → S → R) (p : P → R) : Pos H S P → R
  | .inl (i,t) => g i t
  | .inr j => p j

def wt (M : H → P → ℂ) (i : H) : Pos H S P → ℂ
  | .inl (j,_) => if j=i then 1 else 0
  | .inr t => M i t

theorem wt_sum (M : H → P → ℂ) (i : H) (F : Pos H S P → ℂ) :
    ∑ t, wt M i t * F t = (∑ t, F (.inl (i,t))) + ∑ j, M i j * F (.inr j) := by
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  congr 1
  rw [Finset.sum_eq_single i]
  · simp [wt]
  · intro j _ hj; simp [wt,hj]
  · simp

def mix (z : Vars A B R → ℂ) (p : P → R) (c : P → ℂ) :
    NormalList z p →ₗ[ℂ] Forms A B where
  toFun u := ∑ j, c j • (u j).val
  map_add' u v := by
    change (∑ j, c j • ((u j).val+(v j).val)) = _
    simp only [smul_add,Finset.sum_add_distrib]
  map_smul' t u := by
    change (∑ j, c j • (t • (u j).val)) = t • ∑ j, c j • (u j).val
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl (fun j _ => smul_comm _ _ _)

def rowK (z : Vars A B R → ℂ) (p : P → R) (c : P → ℂ) (g : S → R) :
    Submodule ℂ (NormalList z p) := (normalSum z g).comap (mix z p c)

variable {z : Vars A B R → ℂ} {M : H → P → ℂ} {p : P → R} {g : H → S → R}

theorem private_direct (h : GaleDirect (tag g p) (wt M) (Xat z) (Yat z))
    (i : H) : Direct (g i) (Xat z) (Yat z) := by
  intro F hF hs t
  let G : Pos H S P → B → A → ℂ
    | .inl (j,k) => if j=i then F k else 0
    | .inr _ => 0
  have hn (r : R) : Ann (Xat z) (Yat z) r 0 :=
    (normal_iff z r 0).mp (Submodule.zero_mem _)
  have hG (q : Pos H S P) : Ann (Xat z) (Yat z) (tag g p q) (G q) := by
    rcases q with ⟨j,k⟩|j
    · by_cases he : j=i
      · subst j
        simpa only [tag,G,if_true] using hF k
      · simpa only [tag,G,if_neg he] using hn (g j k)
    · exact hn _
  have hsum (j : H) (b : B) (a : A) : ∑ q, wt M j q * G q b a=0 := by
    rw [wt_sum]
    by_cases he : j=i
    · simpa [G,he] using hs b a
    · simp [G,he]
  simpa [G] using h G hG hsum (.inl (i,t))

theorem stack_zero (h : GaleDirect (tag g p) (wt M) (Xat z) (Yat z))
    (x : NormalList z p) (hx : ∀ i, x ∈ rowK z p (M i) (g i)) : x=0 := by
  have hex (i : H) : ∃ u : NormalList z (g i), sumNormals z (g i) u = mix z p (M i) x := hx i
  choose u hu using hex
  let G : Pos H S P → B → A → ℂ
    | .inl (i,t) => fun b a => -((u i t).val (b,a))
    | .inr j => fun b a => (x j).val (b,a)
  have hG (q : Pos H S P) : Ann (Xat z) (Yat z) (tag g p q) (G q) := by
    rcases q with ⟨i,t⟩|j
    · exact (normal_iff z _ (-(u i t).val)).mp ((normal z _).neg_mem (u i t).property)
    · exact (normal_iff z _ _).mp (x j).property
  have hsum (i : H) (b : B) (a : A) : ∑ q, wt M i q * G q b a=0 := by
    rw [wt_sum]
    have he : (∑ t, (u i t).val (b,a)) = ∑ j, M i j * (x j).val (b,a) := by
      simpa only [sumNormals,mix,LinearMap.coe_mk,AddHom.coe_mk,Finset.sum_apply,
        Pi.smul_apply,smul_eq_mul] using congrFun (hu i) (b,a)
    change (∑ t, -((u i t).val (b,a))) + (∑ j, M i j * (x j).val (b,a))=0
    rw [Finset.sum_neg_distrib,he,neg_add_cancel]
  funext j
  apply Subtype.ext
  funext ⟨b,a⟩
  exact congrFun (congrFun (h G hG hsum (.inr j)) b) a

#print axioms private_direct
#print axioms stack_zero
end
end RectangularH3.AxisGraph.Split

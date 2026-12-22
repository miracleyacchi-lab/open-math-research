import X2ShortFullMenu0711
import X2CotypeMixedNativeOrigin2253
import X2NativeParameterAction0203
namespace RectangularH3.X2
open Matrix LinearMap Submodule RectangularH3.X1
variable {K G I J : Type*} [Field K]
variable {B Q T W WP WC : G→Type*}
variable [∀u,Fintype (B u)] [∀u,Fintype (Q u)] [∀u,Fintype (T u)]
 [∀u,Fintype (W u)]
local notation "F" => Site0203 B Q T
local notation "Marks[" i "," j "]" => coreMark0134 (B:=B) (Q:=Q) (T:=T) (W:=W) (WP:=WP) (WC:=WC) i j

/-- Read the actual mixed raw marked/complement waves as vectors of the
same W bank. No change of original labels or pivot. -/
theorem x2_mixed_native_coeff_mem0711
    {Ω : Type*} {OC EC V₁ V₂ V₃ : G→Type*}
    [∀g,DecidableEq (B g)] [∀g,DecidableEq (Q g)] [∀g,DecidableEq (T g)]
    [∀g,Fintype (V₁ g)] [∀g,Fintype (V₂ g)] [∀g,Fintype (V₃ g)]
    (star : ∀g,Option (Q g⊕T g))
    (e : ∀g,F g ≃ W g⊕(WP g⊕OC g)⊕EC g)
    (Next : (Ω→K)→∀g, Matrix I (V₁ g) K)
    (Out : (Ω→K)→∀g, Matrix I (V₂ g) K)
    (Own : (Ω→K)→∀g, Matrix I (V₃ g) K)
    (t : Ω⊕(Σu,CotypeOwnerSlot1444 (B u) (Q u⊕T u) J
      (W u) (WP u) (OC u) (EC u) (WC u) (V₁ u) (V₂ u) (V₃ u))→K) :
    let R := decodeNative0203 (x2CotypeMixedNativeChart2253 star e Next Out Own t)
    (∀u l,R.wp u l ∈ span K (Set.range (R.w u))) ∧
    (∀u l,R.wc u l ∈ span K (Set.range (R.w u))) := by
  classical
  intro R
  constructor
  · intro u l
    have hE : R.wp u l = ∑ w : W u, t (.inr ⟨u,.wp w l⟩) • R.w u w := by
      funext b
      change (∑ w : W u,t (.inr ⟨u,.w b w⟩)*t (.inr ⟨u,.wp w l⟩))=_
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
      apply Finset.sum_congr rfl
      intro w _
      change t (.inr ⟨u,.w b w⟩)*t (.inr ⟨u,.wp w l⟩)=t (.inr ⟨u,.wp w l⟩)*t (.inr ⟨u,.w b w⟩)
      ring
    rw [hE]
    exact (span K (Set.range (R.w u))).sum_mem (fun w _=> (span K (Set.range (R.w u))).smul_mem _ (subset_span ⟨w,rfl⟩))
  · intro u l
    have hE : R.wc u l = ∑ w : W u, t (.inr ⟨u,.wc w l⟩) • R.w u w := by
      funext b
      change (∑ w : W u,t (.inr ⟨u,.w b w⟩)*t (.inr ⟨u,.wc w l⟩))=_
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
      apply Finset.sum_congr rfl
      intro w _
      change t (.inr ⟨u,.w b w⟩)*t (.inr ⟨u,.wc w l⟩)=t (.inr ⟨u,.wc w l⟩)*t (.inr ⟨u,.w b w⟩)
      ring
    rw [hE]
    exact (span K (Set.range (R.w u))).sum_mem (fun w _=> (span K (Set.range (R.w u))).smul_mem _ (subset_span ⟨w,rfl⟩))

omit [∀u,Fintype (W u)] in
/-- The actual (54) compensation menu, in the original next owner's
complete site set, for all literal selected primary/secondary/ordinary
columns. Ordinary columns use zero and consume no additional direction. -/
theorem short_full_menu_compensators0711
    (R : X2RawReceiver0134 K G I J B Q T W WP WC)
    (next : G→G) {V : G→Type*}
    (Pnext : ∀u,(I→K)→ₗ[K](V u→K))
    (hNext : ∀u,(Pnext u).ker=(nativeFullY0203 (R.donor (next u))).range)
    (hK : NativeKernelCondition0203 R Pnext)
    (hWP : ∀u l,R.wp u l ∈ span K (Set.range (R.w u)))
    (hWC : ∀u l,R.wc u l ∈ span K (Set.range (R.w u)))
    (i j : G) (s : Finset (rawBasic0134 (B:=B))) (se : Finset (Σu,Q u⊕T u)) :
    let E := ((Marks[i,j]⊕s)⊕se)
    let menu := shortFullMenu0711 R i j s se
    ∃ v : ∀ c : E,F (next (menu c).owner)→K,
      ∀ c : E, ∀ k : I,
        (∑ l,(menu c).coeff l*(R.donor (menu c).owner).y (.inl l) k) +
        (∑ l,v c l*(R.donor (next (menu c).owner)).y l k) = 0 := by
  classical
  intro E menu
  have hMem (c : E) : (menu c).coeff ∈ span K (Set.range (R.w (menu c).owner)) := by
    rcases c with ((c|c)|c)
    · cases c with
      | inl c =>
        cases c with
        | basicOrd _ => exact zero_mem _
        | specialOrd _ => exact zero_mem _
        | basicDiff l w => exact subset_span ⟨w,rfl⟩
        | specialDiff l w => exact hWP i w
      | inr c =>
        cases c with
        | routineOrd _ => exact zero_mem _
        | specialOrd _ => exact zero_mem _
        | routineDiff l w => exact subset_span ⟨w,rfl⟩
        | specialDiff l w => exact hWC j w
    · exact zero_mem _
    · exact zero_mem _
  have hV (c : E) : ∃ v : F (next (menu c).owner)→K,
      ∀ k : I, (∑ l,(menu c).coeff l*(R.donor (menu c).owner).y (.inl l) k) +
        (∑ l,v l*(R.donor (next (menu c).owner)).y l k) = 0 := by
    let u := (menu c).owner
    let w := (menu c).coeff
    let y := nativeFullY0203 (R.donor u)
    have hw : nativeBasicLift0203 (E:=Q u⊕T u) w ∈ (span K (Set.range (R.w u))).map nativeBasicLift0203 :=
      ⟨w,hMem c,rfl⟩
    rw [←hK u] at hw
    have hz : y (nativeBasicLift0203 w) ∈ (Pnext u).ker := hw
    rw [hNext u] at hz
    obtain ⟨v,hv⟩ := hz
    refine ⟨-v,?_⟩
    intro k
    have he := congrFun hv k
    have hY : y (nativeBasicLift0203 w) k = ∑ l : B u,w l*(R.donor u).y (.inl l) k := by
      change (∑ l : F u,(R.donor u).y l k * (nativeBasicLift0203 w) l)=_
      rw [Fintype.sum_sum_type]
      simp [nativeBasicLift0203,mul_comm]
    have hV' : nativeFullY0203 (R.donor (next u)) v k =
        ∑ l : F (next u),v l*(R.donor (next u)).y l k := by
      change (∑ l : F (next u),(R.donor (next u)).y l k*v l)=_
      simp only [mul_comm]
    rw [hV',hY] at he
    change (∑ l : B u,w l*(R.donor u).y (.inl l) k)+(∑ l : F (next u),(-v) l*(R.donor (next u)).y l k)=0
    simp only [Pi.neg_apply,neg_mul,Finset.sum_neg_distrib]
    rw [←he,add_neg_cancel]
  choose v hv using hV
  exact ⟨v,hv⟩
#print axioms x2_mixed_native_coeff_mem0711
#print axioms short_full_menu_compensators0711
end RectangularH3.X2

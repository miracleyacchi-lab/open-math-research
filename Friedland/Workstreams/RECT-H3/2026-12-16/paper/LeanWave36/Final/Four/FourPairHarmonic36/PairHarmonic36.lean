import PairCarry30
import PairTransportCore32
import PairPacking32


/-! Apply coordinate transport to all paired arithmetic endpoints.
No cyclic period, coprimality or distinct-eigenvalue hypotheses. -/
namespace RectangularH3.Four.Bins.PairData
noncomputable section
variable {k l m D δ : ℕ} (H : PairData k l m D δ)
abbrev Tail (s : ℕ) (X : Fin l → ℂ) := PairedTransport.Tail (fun z : ℂ => z=0) s X
abbrev shift (v : ℕ) (i : Fin l) := PairedTransport.shift v i

theorem shift_small {v : ℕ} {i : Fin l} (h : i.val+v<l) :
    (shift v i).val=i.val+v := PairedTransport.shift_small h

theorem shift_big {v : ℕ} {i : Fin l} (hv : v<l) (h : l ≤ i.val+v) :
    (shift v i).val=i.val+v-l := PairedTransport.shift_big hv h

theorem onto {v : ℕ} (hv : v<l) : Function.Surjective (shift (l:=l) v) :=
  PairedTransport.onto hv

abbrev Next (q v w : ℕ) (X Y : Fin l → ℂ) :=
  PairedTransport.Next (fun z : ℂ => z=0) q v w X Y

include H in
theorem endpoints (X : ℕ → Fin l → ℂ)
    (h : ∀ j, j<D+2 → Next (m/l) (m%l) (width k l m j) (X j) (X (j+1)))
    (extra : Tail δ (X (D+2)) → X (D+2)=0) :
    ∀ j, j≤D+2 → X j=0 := by
  have ht (hs : Tail (freeTail m l (D+2)) (X (D+2))) : ∀ i,X (D+2) i=0 := by
    rw [H.final_tail] at hs
    exact congrFun (extra hs)
  exact fun j hj => funext (PairedTransport.endpoints (fun z : ℂ => z=0)
    (Nat.mod_lt m H.pos) (freeTail m l) (width k l m) X initial_tail
    H.tail_step h ht j hj)

#print axioms onto
#print axioms endpoints
end
end RectangularH3.Four.Bins.PairData


/-! A fixed invertible change of test covectors. A single norm
maximum also proves that every principal tail restriction of the
inverse is injective. No genericity or limit of matrices is used. -/
namespace RectangularH3.Four.Bins.PairData
noncomputable section
open scoped BigOperators
variable {l : ℕ} (π : Equiv.Perm (Fin l))

def turn (X : Fin l → ℂ) : Fin l → ℂ := fun i => X (π.symm i)

theorem turn_apply (X : Fin l → ℂ) (i : Fin l) : turn π X (π i)=X i := by
  simp [turn]

def change : (Fin l → ℂ) →ₗ[ℂ] Fin l → ℂ where
  toFun X i := 2 * X i - turn π X i
  map_add' X Y := by funext i;simp only [turn,Pi.add_apply];ring
  map_smul' c X := by
    funext i
    simp only [turn,Pi.smul_apply,RingHom.id_apply,smul_eq_mul]
    ring

theorem change_at (X : Fin l → ℂ) (i : Fin l) :
    change π X i = 2 * X i - X (π.symm i) := rfl

theorem maximum (X : Fin l → ℂ) (h : ∀ i, X i = 0 ∨ change π X i = 0) : X=0 := by
  by_contra hne
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  obtain ⟨r,_,hr⟩ := Finset.exists_max_image Finset.univ (fun j => ‖X j‖) ⟨i,Finset.mem_univ _⟩
  have hrp := (norm_pos_iff.mpr (show X i≠0 from hi)).trans_le (hr i (Finset.mem_univ _))
  have he := (h r).resolve_left (norm_pos_iff.mp hrp)
  rw [change_at,sub_eq_zero] at he
  have hn := congrArg norm he
  rw [norm_mul,Complex.norm_ofNat] at hn
  linarith [hr (π.symm r) (Finset.mem_univ _)]

theorem change_inj : Function.Injective (change π) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro X hX
  exact maximum π X (fun i => Or.inr (congrFun hX i))

def mix : (Fin l → ℂ) ≃ₗ[ℂ] (Fin l → ℂ) := LinearEquiv.ofBijective (change π)
  ⟨change_inj π,LinearMap.injective_iff_surjective.mp (change_inj π)⟩

def testAt (i j : Fin l) := (mix π).symm (Pi.single j 1) i

theorem testAt_eq (X : Fin l → ℂ) (i : Fin l) :
    ∑ j, testAt π i j * X j = (mix π).symm X i := by
  have hx : (mix π).symm X = ∑ j, X j • (mix π).symm (Pi.single j 1) := by
    simp only [←map_smul,←map_sum]
    congr 1
    funext j
    simp [Pi.single_apply]
  rw [hx]
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,testAt]
  exact Finset.sum_congr rfl (fun j _ => mul_comm _ _)

theorem testAt_change (X : Fin l → ℂ) (i : Fin l) :
    ∑ j, testAt π i j * change π X j = X i := by
  rw [testAt_eq]
  exact congrFun ((mix π).symm_apply_apply X) i

theorem tail_kill {s : ℕ} (X : Fin l → ℂ) (hs : Tail s X)
    (h : ∀ i : Fin l, l ≤ i.val + s → ∑ j, testAt π i j * X j = 0) : X=0 := by
  let Y := (mix π).symm X
  have hy : change π Y=X := (mix π).apply_symm_apply X
  have hz : Y=0 := by
    apply maximum π
    intro i
    by_cases hi : l ≤ i.val+s
    · exact Or.inl ((testAt_eq π X i).symm.trans (h i hi))
    · exact Or.inr ((congrFun hy i).trans (hs i (by omega)))
  rw [←hy,hz,map_zero]

#print axioms maximum
#print axioms change_inj
#print axioms testAt_change
#print axioms tail_kill
end
end RectangularH3.Four.Bins.PairData


/-! Fourier diagonalization of the exact cyclic shift, on every weight
including repeated eigenvalues. No coprimality condition on v and l. -/
namespace RectangularH3.Four.Bins.PairData
noncomputable section
open scoped BigOperators
variable {v l : ℕ}

def turnBy (hv : v<l) : Equiv.Perm (Fin l) :=
  Equiv.ofBijective (shift v) ⟨Finite.injective_iff_surjective.mpr (onto hv),onto hv⟩

def harmonic (z : ℂ) (X : Fin l → ℂ) : ℂ := ∑ i, z^i.val * X i

theorem harmonic_add (z : ℂ) (X Y : Fin l → ℂ) :
    harmonic z (X+Y) = harmonic z X + harmonic z Y := by
  simp [harmonic,mul_add,Finset.sum_add_distrib]

theorem harmonic_sub (z : ℂ) (X Y : Fin l → ℂ) :
    harmonic z (X-Y) = harmonic z X - harmonic z Y := by
  simp [harmonic,mul_sub,Finset.sum_sub_distrib]

theorem harmonic_scale (z c : ℂ) (X : Fin l → ℂ) :
    harmonic z (c • X) = c * harmonic z X := by
  simp only [harmonic,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => mul_left_comm _ _ _)

theorem harmonic_inj (u : Fin l → ℂ) (hu : Function.Injective u) (X Y : Fin l → ℂ)
    (h : ∀ j, harmonic (u j) X = harmonic (u j) Y) : X=Y := by
  apply sub_eq_zero.mp
  apply Matrix.eq_zero_of_forall_index_sum_pow_mul_eq_zero hu
  intro j
  exact (harmonic_sub (u j) X Y).trans (sub_eq_zero.mpr (h j))

variable (hv : v<l) (z : ℂ) (hz : z^l=1)
include hz in
theorem harmonic_turn (X : Fin l → ℂ) :
    harmonic z (turn (turnBy hv) X) = z ^ v * harmonic z X := by
  unfold harmonic
  rw [←Equiv.sum_comp (turnBy hv),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [turn_apply]
  change z^((i.val+v)%l) * X i = _
  rw [←pow_eq_pow_mod (i.val+v) hz,pow_add]
  ring

include hz in
theorem harmonic_change (X : Fin l → ℂ) :
    harmonic z (change (turnBy hv) X) = (2-z^v)*harmonic z X := by
  have he : change (turnBy hv) X = (2:ℂ) • X - turn (turnBy hv) X := rfl
  rw [he,harmonic_sub,harmonic_scale,harmonic_turn hv z hz,sub_mul]

include hz in
theorem harmonic_rev (X : Fin l → ℂ) :
    harmonic z (X ∘ turnBy hv) = harmonic z X / z^v := by
  have hn : z≠0 := by
    intro h
    rw [h,zero_pow (by omega : l≠0)] at hz
    exact zero_ne_one hz
  have he := harmonic_turn hv z hz (X ∘ turnBy hv)
  have h : turn (turnBy hv) (X ∘ turnBy hv) = X := by
    funext i
    simp [turn]
  rw [h] at he
  exact (eq_div_iff (pow_ne_zero _ hn)).mpr ((mul_comm _ _).trans he.symm)

#print axioms harmonic_inj
#print axioms harmonic_turn
#print axioms harmonic_change
#print axioms harmonic_rev
end
end RectangularH3.Four.Bins.PairData


/-! From the harmonic identities to the actual endpoint equations.
The same last-v rows force both the annihilation at a short block and
the support equivalence at a long one. -/
namespace RectangularH3.Four.Bins.PairData
noncomputable section
open scoped BigOperators
variable {l v q w : ℕ} (hv : v<l) (u : Fin l → ℂ) (hi : Function.Injective u)
    (hz : ∀ i,(u i)^l=1)
    (X Y T : Fin l → ℂ)

def LastRows : Prop :=
  ∀ i : Fin l, l ≤ i.val+v → ∑ j, testAt (turnBy hv) i j*T j = 0

include hi hz in
theorem small_endpoint (α β : ℂ) (ha : α≠0) (hb : β≠0)
    (h : LastRows hv T)
    (hy : ∀ i,harmonic (u i) Y=α*((u i)^v*harmonic (u i) X))
    (ht : ∀ i,harmonic (u i) T=β*((2-(u i)^v)*harmonic (u i) X)) :
    (∀ i : Fin l, l ≤ i.val+v → X i=0) ∧
      (∀ i,Y (shift v i)=0 ↔ X i=0) := by
  have he : Y= α • turn (turnBy hv) X := by
    apply harmonic_inj u hi
    intro i
    rw [hy,harmonic_scale,harmonic_turn hv _ (hz i)]
  have hf : T=β • change (turnBy hv) X := by
    apply harmonic_inj u hi
    intro i
    rw [ht,harmonic_scale,harmonic_change hv _ (hz i)]
  constructor
  · intro i htail
    have hr := h i htail
    have hh : T=change (turnBy hv) (β • X) := by rw [map_smul,hf]
    rw [hh,testAt_change,Pi.smul_apply,smul_eq_mul] at hr
    exact (mul_eq_zero.mp hr).resolve_left hb
  · intro i
    change Y ((turnBy hv) i)=0 ↔ X i=0
    rw [he,Pi.smul_apply,smul_eq_mul,turn_apply,mul_eq_zero]
    simp only [ha,false_or]

include hi hz in
theorem wide_endpoint (α β : ℂ) (ha : α≠0) (hb : β≠0)
    (h : LastRows hv T)
    (ht : ∀ i,harmonic (u i) T=(2-(u i)^v)*
      (α*harmonic (u i) X + β*(harmonic (u i) Y/(u i)^v))) :
    ∀ i : Fin l, l ≤ i.val+v → (Y (shift v i)=0 ↔ X i=0) := by
  have he : T=change (turnBy hv) (α • X + β • (Y ∘ turnBy hv)) := by
    apply harmonic_inj u hi
    intro i
    rw [ht,harmonic_change hv _ (hz i),harmonic_add,harmonic_scale,harmonic_scale,
      harmonic_rev hv _ (hz i)]
  intro i ht'
  have hr := h i ht'
  rw [he,testAt_change,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,
    Function.comp_apply] at hr
  change Y ((turnBy hv) i)=0 ↔ X i=0
  constructor
  · intro hY
    rw [hY,mul_zero,add_zero] at hr
    exact (mul_eq_zero.mp hr).resolve_left ha
  · intro hX
    rw [hX,mul_zero,zero_add] at hr
    exact (mul_eq_zero.mp hr).resolve_left hb

#print axioms small_endpoint
#print axioms wide_endpoint
end
end RectangularH3.Four.Bins.PairData


/-! Realize the combinatorial sample assignment as the required
regular/twin label list; no arbitrary enumeration compatibility is assumed. -/
namespace RectangularH3.Four.PairedPacking
noncomputable section
open Bins
variable {k l m D δ : ℕ} (H : PairData k l m D δ)

include H in
theorem batch_card : Fintype.card (Batch m l)=m := by
  have hq := H.qpos
  have hr := Nat.mod_add_div m l
  simp only [Batch,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Nat.sub_mul,
    one_mul,mul_comm (m/l) l]
  have hu : l ≤ l*(m/l) := Nat.le_mul_of_pos_right _ hq
  omega

abbrev Labels (m δ : ℕ) := Fin (m-δ) ⊕ Fin δ

theorem reindex {I : Type*} [Fintype I] (hm : Fintype.card I=m)
    (f g : Fin δ → I) (hf : Function.Injective f) (hg : Function.Injective g)
    (hne : ∀ s t, f s≠g t) :
    ∃ (e : Labels m δ ≃ I) (τ : Fin δ → Fin (m-δ)), Function.Injective τ ∧
      (∀ s,e (.inl (τ s))=f s) ∧ (∀ s,e (.inr s)=g s) := by
  classical
  let d : Fin δ ≃ Set.range g := Equiv.ofInjective g hg
  let a : Fin (m-δ) ≃ {i : I // i∉Set.range g} := Fintype.equivOfCardEq (by
    have hc := Fintype.card_subtype_compl (fun i => i∈Set.range g)
    change Fintype.card {i : I // i∉Set.range g}=Fintype.card I-Fintype.card (Set.range g) at hc
    rw [hc,hm,Set.card_range_of_injective hg,Fintype.card_fin,Fintype.card_fin])
  let e : Labels m δ ≃ I := (Equiv.sumComm _ _).trans
    ((Equiv.sumCongr d a).trans (Equiv.sumCompl (fun i => i∈Set.range g)))
  have hs (s) : f s∉Set.range g := by
    rintro ⟨t,he⟩
    exact hne s t he.symm
  let τ (s) := a.symm ⟨f s,hs s⟩
  have he (s) : e (.inl (τ s))=f s := by
    change (a (a.symm ⟨f s,hs s⟩)).val=f s
    rw [Equiv.apply_symm_apply]
  refine ⟨e,τ,?_,he,fun _ => rfl⟩
  intro s t h
  apply hf
  rw [←he,←he,h]

include H in
theorem design :
    ∃ (e : Labels m δ ≃ Batch m l) (τ : Fin δ → Fin (m-δ)),
      Function.Injective τ ∧ (∀ s,sameSlope m l (e (.inl (τ s))) (e (.inr s))) ∧
      ((m/l=1 ∧ ∀ s,∃ i : Fin (m%l), e (.inl (τ s))=.inr (.inr i) ∧ i.val+s.val+1=m%l) ∨
        (2≤m/l ∧ ∀ s,∃ i : Fin (m/l-1),∃ j : Fin l,
          e (.inl (τ s))=.inl (i,j) ∧ j.val+s.val+1=l)) := by
  have hl := H.hl
  have hd := H.hd'
  by_cases h : m/l=1
  · obtain ⟨f,g,⟨hf,hg,hne,hs⟩,ht⟩ := tail_alloc (H.twin_room_one h)
    obtain ⟨e,τ,hi,he,he'⟩ := reindex (batch_card H) f g hf hg hne
    exact ⟨e,τ,hi,fun s => by rw [he,he'];exact hs s,
      Or.inl ⟨h,fun s => by rw [he];exact ht s⟩⟩
  · have hq := H.qpos
    have hh : δ<l := by omega
    have h2 : 2≤m/l := by omega
    obtain ⟨f,g,⟨hf,hg,hne,hs⟩,ht⟩ := row_alloc hh h2 H.twin_room_two
    obtain ⟨e,τ,hi,he,he'⟩ := reindex (batch_card H) f g hf hg hne
    refine ⟨e,τ,hi,fun s => by rw [he,he'];exact hs s,Or.inr ⟨h2,?_⟩⟩
    intro s
    obtain ⟨i,hi'⟩ := ht s
    exact ⟨i,reflected hh s,(he s).trans hi',by simp only [reflected];omega⟩

#print axioms batch_card
#print axioms reindex
#print axioms design
end
end RectangularH3.Four.PairedPacking


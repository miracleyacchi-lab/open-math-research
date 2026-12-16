import SplitReceive42
import OrbitSupply38

/-! Uncharting the provisional H pivots, each of them a literal ordinary
label simultaneously receiving the extra cross probes. -/
namespace RectangularH3.Four.Bins.Shape.Opposite.Asym.Cascade.Split
noncomputable section
open scoped BigOperators
open Flex.Order (Impact mem_less impact make_protected_chart spark_layout)
variable {k K l b D m n J r d : ℕ} {P : Type*} [Fintype P]

variable {s h g N : ℕ}
variable (ρ : Fin d ⊕ Fin s ⊕ Fin n ≃ Fin h)

abbrev Rate (m : ℕ) := Fin m → Fin m → ℂ
def cuts (t : Fin m → ℂ) (u : ℕ) : Rate m := fun i j => diff u (t j) (t i)
def muted (t : Fin m → ℂ) (u : ℕ) (R : Finset (Fin m)) : Rate m :=
  fun i j => if i∈R then 0 else diff u (t j) (t i)

def Body (T : Fin r → ℂ) (V : Rate m) (z : Fin m → Fin l → ℂ)
    (y : Fin m → P → ℂ) (Y : Fin r → P → ℂ) (B : Fin h → P → ℂ) (Z : Fin h → Fin l → ℂ) : Prop :=
  ∀ (f g : Fin l → P → ℂ) (A : Fin m → P → ℂ),
    (∀ r i, read (Y i) (f r)+T i*read (Y i) (g r)=0) →
    (∀ i, sample (z i) (y i) f=0) →
    (∀ i, sample (z i) (y i) g=0) →
    (∀ i j, V i j * sample (z i) (y j) f = read (y j) (A i)) →
    (∀ i, sample (Z i) (B i) f=0 ∧ sample (Z i) (B i) g=0) →
    (∀ i j, sample (Z (ρ (.inr (.inl i)))) (B (ρ (.inl j))) f=0) →
    f=0 ∧ g=0 ∧ A=0

variable (t : Fin m → ℂ) (T : Fin r → ℂ) (u : ℕ) (z : Fin m → Fin l → ℂ)
    (y : Fin m → P → ℂ) (Y : Fin r → P → ℂ) (B : Fin h → P → ℂ) (Z : Fin h → Fin l → ℂ)


def assembly {W : Type*} (p : Fin d → W) (q : Fin s → W) (r : Fin n → W) : Fin h → W :=
  fun i => (ρ.symm i).elim p (Sum.elim q r)

theorem body_direction (R₀ : Finset (Fin m)) (w : Fin J → Fin m → ℂ) (Q : Projection P K)
    (e : Fin s ⊕ Fin g ≃ Fin l) (a : Fin m → Fin g → ℂ)
    (x : Fin d → P → ℂ) (b' : Fin d → Fin l → ℂ) (p : P → ℂ)
    (L : Fin n → P → ℂ) (X : Fin n → Fin l → ℂ)
    (hy : Submodule.span ℂ (Set.range y)=⊤) (hw : ∀ j, ∑ i, w j i • y i = 0)
    (hs : Impact e t a y w u Q R₀ x b' p L X) (hp : Presents T Q Y) :
    Body ρ T (muted t u R₀) (fun i => push e (a i)) y Y
      (assembly ρ x (fun _ => p) L) (assembly ρ b' (fun i => axis (e (.inl i))) X) := by
  intro f g A h hf hg ha hb hc
  choose V h₀ h₁ using fun r => (hp (f r) (g r)).mp (h r)
  have hF := funext h₀
  subst f
  have hG := funext h₁
  subst g
  let v : Cell K l → ℂ := fun x => V x.2 x.1
  have hz : v=0 := by
    apply hs
    · apply (mem_less _ _ _ _ _ _ _ _).mpr
      constructor
      · intro a i
        rw [←sample_combine]
        fin_cases a
        · exact hf i
        · exact hg i
      · intro j i hi
        rw [←sample_merge]
        refine Eq.trans ?_ (relation_sample (w j) y (hw j) (A i))
        exact Finset.sum_congr rfl fun h _ => by rw [mul_assoc,←ha i h,muted,if_neg hi]
    · intro j i
      have h := hb (ρ (.inl i))
      simp only [assembly,Equiv.symm_apply_apply,Sum.elim_inl] at h
      rw [←sample_combine]
      fin_cases j
      · exact h.1
      · exact h.2
    · intro j i
      have h := hb (ρ (.inr (.inl i)))
      simp only [assembly,Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr] at h
      rw [←sample_combine]
      fin_cases j
      · exact h.1
      · exact h.2
    · intro i j
      rw [←sample_combine]
      simpa only [assembly,Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr] using hc i j
    · intro j i
      have h := hb (ρ (.inr (.inr i)))
      simp only [assembly,Equiv.symm_apply_apply,Sum.elim_inr] at h
      rw [←sample_combine]
      fin_cases j
      · exact h.1
      · exact h.2
  have hz' (r : Fin l) (j : Fin K) : V r j=0 := congrFun hz (j,r)
  have hz'' (a : Fin 2) : (fun r => combine (Q a) (V r))=0 := by
    funext r p
    simp [combine,hz']
  refine ⟨hz'' 0,hz'' 1,?_⟩
  funext i
  apply read_span y hy
  intro j
  rw [←ha,hz'']
  simp [sample,read]

theorem move_body (V : Rate m) {R : Type*} [Fintype R] (d : P ≃ R) (h : Body ρ T V z y Y B Z) :
    Body ρ T V z (fun i => y i ∘ d.symm) (fun i => Y i ∘ d.symm)
      (fun i => B i ∘ d.symm) Z := by
  intro f g A hr hf hg ha he hc
  obtain ⟨h₀,h₁,h₂⟩ := h (fun r => f r ∘ d) (fun r => g r ∘ d) (fun i => A i ∘ d)
    (fun r i => by rw [read_move,read_move];exact hr r i)
    (fun i => by rw [sample_move];exact hf i)
    (fun i => by rw [sample_move];exact hg i)
    (fun i j => by rw [sample_move,read_move];exact ha i j)
    (fun i => by rw [sample_move,sample_move];exact he i)
    (fun i j => by rw [sample_move];exact hc i j)
  exact ⟨clear d f h₀,clear d g h₁,clear d A h₂⟩



theorem prepare {δ : ℕ} (R₀ : Finset (Fin m)) (e : Fin s ⊕ Fin g ≃ Fin l)
    (hg : 0<g) (hm : g≤m) (hd : 0<δ) (hb : b=K+δ)
    (hr : r=b+δ) (hM : m=b+D) (hδ : D≤δ+1) (hdg : δ+1≤g)
    (lo : (D+2)*m<K*g) (hk : d+2≤K) (hN : g≤N)
    (h₀ : K*g-(D+2)*m+D*R₀.card≤N+2*d)
    (hn : l≤n+(δ+1)) (h₁ : N+s*(K-d-2)≤2*n)
    (T' : Vec r) (hT : Function.Injective T')
    (P' : Vec m → Prop) (hP : Regular P') (hP' : ∃ v,P' v) :
    ∃ (t : Vec m) (u : ℕ) (z : Fin m → Vec l)
      (y : Fin m → Vec b) (Y : Fin r → Vec b)
      (B : Fin h → Vec b) (Z : Fin h → Vec l),
      Function.Injective t ∧ P' t ∧ Body ρ T' (muted t u R₀) z y Y B Z := by
  obtain ⟨k,H,hk',hs⟩ := Prefix.partial_parameters hg hm (le_refl D) (by omega) hM lo
  obtain ⟨S⟩ := Flex.arrange H
  let _ : NeZero m := ⟨H.positive.ne'⟩
  obtain ⟨z,t₀,ht₀⟩ := Prefix.build H.positive H.hm K (D+2)
  have h := Contact.generic_injective (Prefix.augmented K (D+2) z)
    ⟨t₀,(Prefix.check_iff _ _ _ _).mp ht₀⟩
  obtain ⟨t,hPt,⟨ht,ht'⟩,h₂⟩ := hP.also hP' ((nodes_open m).and h)
  have hh := (Prefix.check_iff K (D+2) t z).mpr h₂
  obtain ⟨Q,hQ⟩ := S.prefix_coded H t z ht hk' hs ht' hh
  have hy := S.spans H t ht
  obtain ⟨Q',Y,hq,hp,hD,hY⟩ := make_protected_chart t z _ _ (S.size+1) (δ-1) hy
    (by rw [S.seat_card H];omega) (by omega) T' hT Q hQ
  rw [Nat.sub_add_cancel (show 1≤δ by omega)] at hD
  obtain ⟨z',hq',hMds⟩ := spark_layout t _ _ (S.size+1) Q' e hdg hq
  obtain ⟨x,a,p,B,Z,hz⟩ :=
    impact e t z' _ _ _ Q' R₀ (by omega) T' Y hY hq' hk hg hN h₀ hD hMds hn h₁
  exact ⟨t,S.size+1,_,_,_,_,_,ht,hPt,move_body ρ _ _ _ _ _ _ _
    (Fintype.equivFinOfCardEq (S.seat_card H))
    (body_direction ρ t T' (S.size+1) _ Y R₀ _ Q' e z' x a p B Z hy (S.zero_rows H t ht) hz hp)⟩

theorem body_available (e : Fin s ⊕ Fin g ≃ Fin l) (hg : 0<g) (hm : g≤m)
    (hd : 0<D) (hb : b=K+D) (hM : m=b+D) (lo : (D+2)*m<K*g)
    (hk : d+2≤K) (hN : g≤N) (h₀ : K*g-(D+2)*m≤N+2*d)
    (hn : l≤n+(D+1)) (h₁ : N+s*(K-d-2)≤2*n)
    (T' : Fin m → ℂ) (hT : Function.Injective T') :
    ∃ (t : Fin m → ℂ) (u : ℕ) (z : Fin m → Fin l → ℂ)
      (y Y : Fin m → Fin b → ℂ)
      (B : Fin h → Fin b → ℂ) (Z : Fin h → Fin l → ℂ),
      Function.Injective t ∧ Body ρ T' (cuts t u) z y Y B Z := by
  have hdg : D+1≤g := by
    by_contra! hf
    have h₀ := Nat.mul_le_mul (show K≤m by omega) (show g≤D+2 by omega)
    rw [Nat.mul_comm m] at h₀
    omega
  have hP : Regular (fun _ : Vec m => True) :=
    fun _ _ _ => ⟨1,one_ne_zero,fun _ _ => trivial⟩
  obtain ⟨t,u,z,y,Y,B,Z,ht,_,h⟩ :=
    prepare ρ ∅ e hg hm hd hb hM hM (by omega) hdg lo hk hN
      (by simpa using h₀) hn h₁ T' hT _ hP ⟨0,trivial⟩
  refine ⟨t,u,z,y,Y,B,Z,ht,?_⟩
  have he : muted t u ∅=cuts t u := by funext i j;simp [muted,cuts]
  rwa [he] at h

#print axioms body_direction
#print axioms prepare
#print axioms body_available
end
end RectangularH3.Four.Bins.Shape.Opposite.Asym.Cascade.Split

namespace RectangularH3.Four.Bins.Shape.Opposite.Asym.Cascade.Split
noncomputable section
variable {m r b l : ℕ}
section
variable (T : Vec r) (D : Rate m) (y : Fin m → Vec b) (Y : Fin r → Vec b) (z : Fin m → Vec l)
def primary : Input l m (Fin b) →ₗ[ℂ] (Rows l m r → ℂ) :=
  LinearMap.pi fun a => a.elim
    (fun r => coord (Y r.2) (.inl r.1) + T r.2 • coord (Y r.2) (.inr (.inl r.1)))
    (fun b => b.elim (fun i => row0 (z i) (y i)) (fun c =>
      c.elim (fun i => row1 (z i) (y i))
        (fun e => D e.1 e.2 • row0 (z e.1) (y e.2) - coord (y e.2) (.inr (.inr e.1)))))

theorem primary_eq (v : Input l m (Fin b)) :
    primary T D y Y z v=0 ↔
    (∀ r i, read (Y i) (part0 v r)+T i*read (Y i) (part1 v r)=0) ∧
    (∀ i, sample (z i) (y i) (part0 v)=0) ∧
    (∀ i, sample (z i) (y i) (part1 v)=0) ∧
    (∀ i j, D i j * sample (z i) (y j) (part0 v) = read (y j) (part2 v i)) := by
  constructor
  · intro h
    refine ⟨fun r i => ?_,fun i => ?_,fun i => ?_,fun i j => ?_⟩
    · simpa [primary,coord_eval] using congrFun h (.inl (r,i))
    · simpa [primary,row0_eval] using congrFun h (.inr (.inl i))
    · simpa [primary,row1_eval] using congrFun h (.inr (.inr (.inl i)))
    · simpa [primary,coord_eval,row0_eval,sub_eq_zero] using congrFun h (.inr (.inr (.inr (i,j))))
  · rintro ⟨hr,hf,hg,ha⟩
    funext a
    rcases a with ⟨r,i⟩|i|i|⟨i,j⟩
    · simpa [primary,coord_eval] using hr r i
    · simpa [primary,row0_eval] using hf i
    · simpa [primary,row1_eval] using hg i
    · simpa [primary,coord_eval,row0_eval,sub_eq_zero] using ha i j


#print axioms primary_eq
end
end
end RectangularH3.Four.Bins.Shape.Opposite.Asym.Cascade.Split

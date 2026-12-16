import PairHarmonic36
import PairScalar36

/-! From vanishing samples to the paired endpoint transport. -/
namespace RectangularH3.Four.Bins.PairData
noncomputable section
open Polynomial
open Shape (test)
open Shape.Opposite (axis eval_axis)
open scoped BigOperators
variable {k l m D δ r v : ℕ}

structure Nodes (r l v : ℕ) where
  a : Fin r → ℂ
  u : Fin l → ℂ
  hi : Function.Injective u
  hz : ∀ i,(u i)^l=1
  ha : Function.Injective a
  hn : ∀ j,a j≠0
  ht : ∀ j,a j≠1/2
  hw : ∀ i,(u i)^v≠0
  hd : ∀ i j,a j≠((u i)^v)⁻¹

theorem nodes (r l v : ℕ) (hl : 0<l) : Nonempty (Nodes r l v) := by
  obtain ⟨u,hi,hz⟩ := RectangularH3.Four.Bins.roots l hl
  let a : Fin r → ℂ := fun j => (j.val+2 : ℕ)
  have h (i) : ‖(u i)^v‖=1 := by
    rw [norm_pow,Complex.norm_eq_one_of_pow_eq_one (hz i) hl.ne',one_pow]
  have h' (j) : 1<‖a j‖ := by
    simp only [a,Complex.norm_natCast]
    exact_mod_cast (show 1<j.val+2 by omega)
  refine ⟨a,u,hi,hz,?_,?_,?_,?_,?_⟩
  · intro i j h
    exact Fin.ext (Nat.add_right_cancel (Nat.cast_injective h))
  · intro j
    exact norm_pos_iff.mp ((by norm_num : (0:ℝ)<1).trans (h' j))
  · intro j he
    have hh := h' j
    rw [he,norm_div,norm_one,Complex.norm_ofNat] at hh
    norm_num at hh
  · intro i
    exact norm_pos_iff.mp (by rw [h]; norm_num)
  · intro i j he
    have hh := h' j
    rw [he,norm_inv,h,inv_one] at hh
    exact lt_irrefl _ hh

variable (N : Nodes r l v)
theorem nonzeroA : (base N.a).eval 0≠0 := base_nonzero _ (fun i => (N.hn i).symm)
theorem nonzeroB : (base N.a).eval (1/2)≠0 := base_nonzero _ (fun i => (N.ht i).symm)

variable (hv : v<l) (X Y T : Fin l → ℂ) (f : Fin l → Polynomial ℂ)
    (hX : ∀ i,(f i).eval 0=harmonic (N.u i) X)
    (hT : ∀ i,(f i).eval (1/2)=harmonic (N.u i) T)
    (hc : ∀ i j,(f i).eval (N.a j)=0)
    (hf : ∀ i,(f i).eval ((N.u i)^v)⁻¹=0)
    (ht : LastRows hv T)

include hX hT hc hf ht in
theorem small_case (hp : ∀ i,(f i).natDegree≤r+1)
    (hY : ∀ i,(f i).coeff (r+1)=harmonic (N.u i) Y) :
    ((∀ i : Fin l, l ≤ i.val+v → X i=0) ∧ (∀ i,Y (shift v i)=0 ↔ X i=0)) ∧
    (X=0 → ∀ i,f i=0) := by
  let A := (base N.a).eval 0
  let B := (base N.a).eval (1/2)
  have h (i) : f i=piece N.a ((N.u i)^v)*C (harmonic (N.u i) X/A) := by
    rw [←hX]
    exact affine _ N.ha N.hn _ (N.hw i) (N.hd i) (f i) (hp i) (hc i) (hf i)
  constructor
  · apply small_endpoint hv N.u N.hi N.hz X Y T (-1/A) (B/(2*A))
      (div_ne_zero (neg_ne_zero.mpr one_ne_zero) (nonzeroA N))
      (div_ne_zero (nonzeroB N) (mul_ne_zero (by norm_num) (nonzeroA N))) ht
    · intro i
      rw [←hY,h,coeff_mul_C,piece_top]
      ring
    · intro i
      rw [←hT,h,piece,eval_mul,eval_mul,one_eval,eval_C]
      unfold B
      ring
  · intro h₀ i
    rw [h,h₀]
    simp [harmonic]

include hX hT hc hf ht in
theorem large_case (hp : ∀ i,(f i).natDegree≤r+2)
    (hY : ∀ i,(f i).coeff (r+2)=harmonic (N.u i) Y) :
    (∀ i : Fin l, l ≤ i.val+v → (Y (shift v i)=0 ↔ X i=0)) ∧
    (X=0 → Y=0 → ∀ i,f i=0) := by
  let A := (base N.a).eval 0
  let B := (base N.a).eval (1/2)
  have h (i) : f i=piece N.a ((N.u i)^v)*
      line (harmonic (N.u i) X/A) (-harmonic (N.u i) Y/(N.u i)^v) := by
    rw [←hX,←hY]
    exact quadratic _ N.ha N.hn _ (N.hw i) (N.hd i) (f i) (hp i) (hc i) (hf i)
  constructor
  · apply wide_endpoint hv N.u N.hi N.hz X Y T (B/(2*A)) (-B/4)
      (div_ne_zero (nonzeroB N) (mul_ne_zero (by norm_num) (nonzeroA N)))
      (div_ne_zero (neg_ne_zero.mpr (nonzeroB N)) (by norm_num)) ht
    intro i
    rw [←hT,h,piece,eval_mul,eval_mul,one_eval,line,eval_add,eval_mul,eval_C,eval_C,eval_X]
    unfold B
    ring
  · intro h₀ h₁ i
    rw [h,h₀,h₁]
    simp [harmonic,line]

#print axioms nodes
#print axioms small_case
#print axioms large_case
end
end RectangularH3.Four.Bins.PairData

/-! Every adjacent pair of endpoints of a scalar test has the exact
transport relation. If all endpoints vanish then the entire ambient
array vanishes, not merely the Fourier projections. -/
namespace RectangularH3.Four.Bins.PairData
noncomputable section
open Polynomial
open Shape (test)
open Shape.Opposite (axis eval_axis)
open scoped BigOperators
variable {k l m D δ : ℕ}

def wave (u : ℂ) : Fin l → ℂ := fun i => u^i.val

theorem wave_value (x : Cell k l → ℂ) (m j : ℕ) (u t : ℂ) :
    (band x m j (wave u)).eval t=harmonic u (values x m j t) := by
  rw [eval_band,test_band]
  rfl

theorem wave_at (x : Cell k l → ℂ) (m j : ℕ) (u : ℂ) (s : ℕ)
    (h : start m l j+s<k) (h' : start m l j+s≤start m l (j+1)) :
    (band x m j (wave u)).coeff s=harmonic u (atRow x (start m l j+s)) :=
  coeff_band x m j (wave u) s h h'

variable (H : PairData k l m D δ)
    (N : Nodes (m/l-1) l (m%l)) (x : Cell k l → ℂ)

def rowsAt (j : ℕ) (hv : m%l<l) : Prop :=
  (∀ i r, test (axis r) (value m l j (N.a i)) x=0) ∧
  (∀ i, test (wave (N.u i)) (value m l j ((N.u i)^(m%l))⁻¹) x=0) ∧
  LastRows hv (values x m j (1/2))

include H in
theorem window (j : ℕ) (hj : j<D+2) (hr : rowsAt N x j (Nat.mod_lt m H.pos)) :
    Next (m/l) (m%l) (width k l m j)
      (atRow x (start m l j)) (atRow x (start m l (j+1))) ∧
    (atRow x (start m l j)=0 → atRow x (start m l (j+1))=0 →
      ∀ i,band x m j (wave (N.u i))=0) := by
  let a := start m l j
  let b := start m l (j+1)
  have hab : a≤b := start_mono m l (by omega : j≤j+1)
  have hb : b<k := by
    have h := H.endpoint
    have h' : b≤start m l (D+2) := start_mono m l hj
    omega
  have e : width k l m j+a=b+1 := H.width_eq j hj
  have hq := H.qpos
  let f := fun i => band x m j (wave (N.u i))
  let X := atRow x a
  let Y := atRow x b
  let T := values x m j (1/2)
  have hX (i) : (f i).eval 0=harmonic (N.u i) X := by
    rw [←coeff_zero_eq_eval_zero]
    exact wave_at _ _ _ _ 0 (by change a+0<k;omega) (by change a+0≤b;omega)
  have hY (i) : (f i).coeff (b-a)=harmonic (N.u i) Y := by
    have h := wave_at x m j (N.u i) (b-a) (by change a+(b-a)<k;omega)
      (by change a+(b-a)≤b;omega)
    rw [show start m l j+(b-a)=b from Nat.add_sub_of_le hab] at h
    exact h
  have hT (i) : (f i).eval (1/2)=harmonic (N.u i) T := wave_value x m j _ _
  have hc (i j') : (f i).eval (N.a j')=0 := by
    have he : values x m j (N.a j')=0 := by
      funext r
      have hw := hr.1 j' r
      rw [test_band] at hw
      exact (eval_axis r _).symm.trans hw
    unfold f
    rw [wave_value,he]
    simp [harmonic]
  have hf (i) : (f i).eval ((N.u i)^(m%l))⁻¹=0 := (eval_band _ _ _ _ _).trans (hr.2.1 i)
  have hp (i) : (f i).natDegree≤b-a := degree_band x m j _
  have hh := H.sizes j hj
  by_cases h : width k l m j=m/l+1
  · have hn : b-a=m/l-1+1 := by omega
    rw [hn] at hp hY
    obtain ⟨h₀,h₁⟩ := small_case N (Nat.mod_lt m H.pos) X Y T f hX hT hc hf hr.2.2 hp hY
    exact ⟨⟨fun _ => h₀,fun he => by omega⟩,fun h _ => h₁ h⟩
  · have hn : b-a=m/l-1+2 := by omega
    rw [hn] at hp hY
    obtain ⟨h₀,h₁⟩ := large_case N (Nat.mod_lt m H.pos) X Y T f hX hT hc hf hr.2.2 hp hY
    exact ⟨⟨fun he => (h he).elim,fun _ => h₀⟩,h₁⟩

include H in
theorem covered (p : Fin k) :
    ∃ j<D+2,start m l j≤p.val ∧ p.val≤start m l (j+1) := by
  have hu := H.endpoint
  have h (s : ℕ) (hs : p.val≤start m l (s+1)) :
      ∃ j<s+1,start m l j≤p.val ∧ p.val≤start m l (j+1) := by
    induction s with
    | zero => exact ⟨0,by decide,by simp [start],hs⟩
    | succ s ih =>
      by_cases hp : p.val≤start m l (s+1)
      · obtain ⟨j,hj,hw⟩ := ih hp
        exact ⟨j,by omega,hw⟩
      · exact ⟨s+1,by omega,by omega,hs⟩
  exact h (D+1) (by change p.val≤start m l (D+2);omega)

include H in
theorem clear_windows (hr : ∀ j,j<D+2 → rowsAt N x j (Nat.mod_lt m H.pos))
    (ht : Tail δ (atRow x (start m l (D+2))) → atRow x (start m l (D+2))=0) : x=0 := by
  have hx := H.endpoints (fun j => atRow x (start m l j))
    (fun j hj => (H.window N x j hj (hr j hj)).1) ht
  funext ⟨p,i⟩
  obtain ⟨j,hj,h₀,h₁⟩ := H.covered p
  have hz := (H.window N x j hj (hr j hj)).2 (hx j (by omega)) (hx (j+1) hj)
  have he : atRow x p.val=0 := by
    apply harmonic_inj N.u N.hi
    intro t
    have hc := wave_at x m j (N.u t) (p.val-start m l j) (by omega) (by omega)
    rw [Nat.add_sub_of_le h₀,hz] at hc
    rw [←hc]
    simp [harmonic]
  simpa [atRow,p.isLt] using congrFun he i

#print axioms wave_at
#print axioms window
#print axioms covered
#print axioms clear_windows
end
end RectangularH3.Four.Bins.PairData

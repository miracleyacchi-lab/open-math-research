import KitAssign57

/-! The auxiliary columns certify separation by the donor labels.
No independent genericity of the middle coordinate lists is needed. -/
namespace RectangularH3.Four.Bins.Shape.Opposite.Asym.Cascade.Split.Double.Kit57
noncomputable section
open OneSided
variable {a b c m r h : ℕ}

def Sees (y : Team m b) := ∀ v : Vec b,(∀ i,read (y i) v=0) → v=0

theorem sees {T : Vec r} {D : Rate m} {S : Finset (Fin h)} {E : Rate h}
    {y : Team m b} {Y : Team r b} {B : Team h b}
    {z : Team m c} {W : Team r c} {Z : Team h c}
    (H : Law T D S E y Y B z W Z) (hm : 0<m) : Sees y := by
  intro v hv
  have hz := (H 0 0 (fun _ => v) 0 (by simp [read]) (by simp [sample,read])
    (by simp [sample,read]) (by intro i j; rw [hv]; simp [sample,read])
    (by simp [sample,read]) (by simp [sample,read]) (by simp [sample,read])).2.2.1
  exact congrFun hz ⟨0,hm⟩

variable {t : Vec m} {y : Team m b} {Z : Team m c}
    {A B : Vec a} {F : Cube a b c}
    (H : Annihilates F (fun i => A+t i • B) y Z)
include H

theorem own_rows (ht : Function.Injective t) (hp : Sees y) (i : Fin m) (v : Vec b) :
    F A v (Z i)=0 ∧ F B v (Z i)=0 := by
  have h := plane_pivot F ht H i
  have hk (x : Vec a) (hx : ∀ s,F x (y s) (Z i)=0) : F x v (Z i)=0 := by
    have hz := hp (fun p => F x (pAxis p) (Z i))
      (fun s => (swap_apply F x _ _).symm.trans (hx s))
    rw [swap_apply,hz]
    simp [sharedDot]
  exact ⟨hk _ (fun s => (h s).2),hk _ (fun s => (h s).1)⟩

theorem radial_rows (r : Fin c) (i : Fin m) :
    read (y i) (form F A pAxis r)+t i*read (y i) (form F B pAxis r)=0 := by
  rw [radial_form,radial_form]
  simpa only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
    using H.armC i (pAxis r)

omit H in
theorem read_off (h : form F A pAxis=0) (v : Vec b) (w : Vec c) : F A v w=0 := by
  rw [←Asym.Many.concrete,h]
  simp [sample,read]

#print axioms sees
#print axioms own_rows
#print axioms radial_rows
#print axioms read_off
end
end RectangularH3.Four.Bins.Shape.Opposite.Asym.Cascade.Split.Double.Kit57

/-! Recovery at nonzero amplitudes. The B shift in the second mixed
jet uses the physical H list. Its marked coefficients never touch a
moving H position, so this is exactly the affine circuit above. -/
namespace RectangularH3.Four.Bins.Shape.Opposite.Asym.Cascade.Split.Double.Kit57
noncomputable section
open OneSided
open RectangularH3.Four.Bins.Shape.Opposite.Asym.Many (concrete)
variable {a b c m n h l : ℕ}
variable (q : Scheme m n h) (ρ : Sender q.S q.T l) (p : Coeff q l)
    (y : Trip m n h b) (Z : Trip m n h c) (e δ f γ : ℂ)
    (A₀ A₁ B₀ B₁ H₀ H₁ : Vec a) (F : Cube a b c)

def Level : Prop :=
  Annihilates F (fun i => A₀+q.tA i • A₁) y.1 Z.1 ∧
  Annihilates F (fun i => B₀+q.tB i • B₁) y.2.1 (sendB q ρ p Z (f*γ)) ∧
  Annihilates F (fun i => H₀+q.tH i • H₁) y.2.2 (sendH q p Z (e*δ)) ∧
  Extra F B₀ q.tA q.a y.1 Z.1 ∧
  Mixed A₀ H₀ q.tB q.b y.2.1 (sendB q ρ p Z (f*γ)) f⁻¹ F ∧
  Mixed B₀ A₀ q.tH q.k y.2.2 (sendH q p Z (e*δ)) e⁻¹ F

theorem recovered (hm : 0<m) (hn : 0<n) (hh : 0<h)
    (he : e≠0) (hδ : δ≠0) (hf : f≠0) (hγ : γ≠0)
    (hA : LowA q ρ p y Z 0) (hB : LowB q ρ p y Z 0 0) (hH : High q p y Z 1)
    (hC : Ready q ρ p y Z e δ f γ) (hS : Level q ρ p y Z e δ f γ A₀ A₁ B₀ B₁ H₀ H₁ F)
    (v : Vec b) (w : Vec c) :
    (F A₀ v w=0 ∧ F A₁ v w=0) ∧ (F B₀ v w=0 ∧ F B₁ v w=0) ∧
    (F H₀ v w=0 ∧ F H₁ v w=0) := by
  obtain ⟨ha,hb,hh',⟨D,hD⟩,hBmix,hHmix⟩ := hS
  have hp := own_rows ha q.iA (sees hB hm)
  have hr := own_rows hb q.iB (sees hH hn)
  have ht := own_rows hh' q.iH (sees hA hh)
  have hp₀ := fun i x => (hp i x).1
  have hp₁ := fun i x => (hp i x).2
  have ht₀ := fun i x => (ht i x).1
  have ht₁ := fun i x => (ht i x).2
  let α := bridge q.S q.T ρ p.2
  have hshift : shifted q.T α (sendH q p Z (e*δ)) Z.2.1 (f*γ)=sendB q ρ p Z (f*γ) :=
    unchanged q.S q.T ρ p.2 p.1 Z.1 Z.2.2 Z.2.1 (e*δ) (f*γ)
  have hM₀ := handoff q.tH q.k y.2.2 A₀ B₀ q.S p.1 Z.1 Z.2.2 e δ F hp₀ he hHmix
  have hN₀ := handoff q.tB q.b y.2.1 H₀ A₀ q.T α (sendH q p Z (e*δ)) Z.2.1 f γ F ht₀ hf
    (by rw [hshift];exact hBmix)
  obtain ⟨M,hM⟩ := Classical.axiomOfChoice hM₀
  obtain ⟨N,hN⟩ := Classical.axiomOfChoice hN₀
  have hL := pay_A q ρ p y Z e f γ (form F A₀ pAxis) (form F A₁ pAxis)
    (form F B₀ pAxis) (form F B₁ pAxis) (form F H₀ pAxis) (form F H₁ pAxis) M N D
    (radial_rows ha)
    (fun i => by
      rw [concrete,concrete]
      exact ⟨ordinary y.2.2 A₀ q.S p.1 Z.1 Z.2.2 (e*δ) F hp₀ (mul_ne_zero he hδ) i (hh'.armA i _),
        ordinary y.2.2 A₁ q.S p.1 Z.1 Z.2.2 (e*δ) F hp₁ (mul_ne_zero he hδ) i (hh'.armA i _)⟩)
    (fun i => by rw [concrete,concrete];exact ⟨hb.armA i _,hb.armA i _⟩)
    (fun i x => by rw [concrete,concrete];exact hp i x)
    (fun i hi j => by rw [concrete,concrete];simpa only [if_neg hi] using hM i j)
    (fun i hi j => by rw [concrete,concrete];simpa only [if_pos hi,hshift] using hN i j)
  have hR := pay_B q ρ p y Z e δ f γ (form F A₀ pAxis) (form F A₁ pAxis)
    (form F B₀ pAxis) (form F B₁ pAxis) M N D (radial_rows hb)
    (fun i => by rw [concrete,concrete];exact ⟨ha.armA i _,ha.armA i _⟩)
    (fun i => by rw [concrete,concrete];exact ⟨hh'.armA i _,hh'.armA i _⟩)
    (fun i x => by rw [concrete,concrete];exact hr i x)
    (fun i j => by rw [concrete];exact hD i j)
    (fun i hi j => by rw [concrete,concrete];simpa only [if_pos hi,sendH] using hM i j)
  have hT := pay_H q p y Z e δ f (form F A₀ pAxis) (form F A₁ pAxis)
    (form F H₀ pAxis) (form F H₁ pAxis) M N (radial_rows hh')
    (fun i => by
      rw [concrete,concrete]
      exact ⟨ordinary y.2.1 H₀ q.T α (sendH q p Z (e*δ)) Z.2.1 (f*γ) F ht₀ (mul_ne_zero hf hγ) i
          (by rw [hshift];exact hb.armA i _),
        ordinary y.2.1 H₁ q.T α (sendH q p Z (e*δ)) Z.2.1 (f*γ) F ht₁ (mul_ne_zero hf hγ) i
          (by rw [hshift];exact hb.armA i _)⟩)
    (fun i => by rw [concrete,concrete];exact ⟨ha.armA i _,ha.armA i _⟩)
    (fun i x => by rw [concrete,concrete];exact ht i x)
    (fun i hi j => by rw [concrete,concrete];simpa only [if_neg hi] using hN i j)
  let X := Acolumn q (form F A₀ pAxis) (form F A₁ pAxis) M N
  let Y := Bcolumn q (form F B₀ pAxis) (form F B₁ pAxis) M D
  let V := Hcolumn q (form F H₀ pAxis) (form F H₁ pAxis) N
  have hzero := hC ((X,Y),V) (by
    apply Prod.ext
    · apply Prod.ext
      · exact hL
      change bBill q ρ p y Z (e*δ) (f*γ) Y + δ • xBA q y Z X + γ • (0 : PayB q b c)=0
      rw [smul_zero,add_zero]
      exact hR
    exact hT)
  have ha₀ : form F A₀ pAxis=0 := congrArg (fun x => part0 x.1.1.1) hzero
  have ha₁ : form F A₁ pAxis=0 := congrArg (fun x => part1 x.1.1.1) hzero
  have hb₀ : form F B₀ pAxis=0 := congrArg (fun x => part0 x.1.2.1) hzero
  have hb₁ : form F B₁ pAxis=0 := congrArg (fun x => part1 x.1.2.1) hzero
  have hh₀ : form F H₀ pAxis=0 := congrArg (fun x => part0 x.2.1) hzero
  have hh₁ : form F H₁ pAxis=0 := congrArg (fun x => part1 x.2.1) hzero
  exact ⟨⟨read_off ha₀ v w,read_off ha₁ v w⟩,⟨read_off hb₀ v w,read_off hb₁ v w⟩,
    read_off hh₀ v w,read_off hh₁ v w⟩

#print axioms recovered
end
end RectangularH3.Four.Bins.Shape.Opposite.Asym.Cascade.Split.Double.Kit57

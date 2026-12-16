import KitConcord57

/-! The single affine chart on *all* coefficients retains the fixed
private entries required to reconstruct the B donor. -/
namespace RectangularH3.Four.Bins.Shape.Opposite.Asym.Cascade.Split.Double.Kit57
noncomputable section
variable {b c m n h l s t K D w r : ℕ}
variable (q : Scheme m n h) (ρ : Sender q.S q.T l)
variable (Z : Trip m n h c) (p p' : Coeff q l) (v e : ℂ)

theorem sendB_line :
    sendB q ρ (line e p p') Z v=line e (sendB q ρ p Z v) (sendB q ρ p' Z v) := by
  have he (i : ↥q.T) : ((line e p p').2 i).1=line e (p.2 i).1 (p'.2 i).1 := rfl
  have he' (i : ↥q.T) : ((line e p p').2 i).2=line e (p.2 i).2 (p'.2 i).2 := rfl
  funext i
  by_cases hi : i∈q.T
  · simp only [line_app,sendB,shifted,if_pos hi,expansion _ _ _ _ _ _ hi,he,he']
    simp only [line,map_add,map_smul,map_sub,smul_add,smul_sub]
    abel
  simp [sendB,shifted,hi,line]

theorem sendH_line :
    sendH q (line e p p') Z v=line e (sendH q p Z v) (sendH q p' Z v) := by
  funext i
  by_cases hi : i∈q.S
  · simp only [line_app,sendH,shifted,if_pos hi]
    change synth Z.1 (line e (p.1 i) (p'.1 i)) + v • Z.2.2 i=
      line e (synth Z.1 (p.1 i) + v • Z.2.2 i) (synth Z.1 (p'.1 i) + v • Z.2.2 i)
    simp only [line,map_add,map_smul,map_sub,add_sub_add_right_eq_sub]
    abel
  simp [sendH,shifted,hi,line]

theorem b_linear (x y : Trip m n h c) (e : ℂ) :
    sendB q ρ p (line e x y) v=line e (sendB q ρ p x v) (sendB q ρ p y v) :=
  shifted_line q.T (bridge q.S q.T ρ p.2) v e x.2.2 y.2.2 x.2.1 y.2.1

theorem h_linear (x y : Trip m n h c) (e : ℂ) :
    sendH q p (line e x y) v=line e (sendH q p x v) (sendH q p y v) :=
  shifted_line q.S p.1 v e x.1 y.1 x.2.2 y.2.2

theorem front_A (hA : ∃ (p : Coeff q l) (y : Trip m n h b) (z : Trip m n h c),
    LowA q ρ p y z 0) :
    Concord (fun (p : Coeff q l) (y : Trip m n h b) (z : Trip m n h c) => LowA q ρ p y z 0) := by
  refine stable q.tA (muted q.tH q.k q.S) q.T (pulses q.tB)
    (fun y : Trip m n h b => (y.2.2,y.1,y.2.1))
    (fun p (z : Trip m n h c) => (z.2.2,z.1,sendB q ρ p z 0)) (by intros;rfl) ?_ ?_ hA
  · intro z p p' e
    exact Prod.ext (by simp [line]) (Prod.ext (by simp [line]) (sendB_line q ρ z p p' 0 e))
  intro p x y e
  exact Prod.ext rfl (Prod.ext rfl (b_linear q ρ p 0 x y e))

theorem front_B (hB : ∃ (p : Coeff q l) (y : Trip m n h b) (z : Trip m n h c),
    LowB q ρ p y z 0 0) :
    Concord (fun (p : Coeff q l) (y : Trip m n h b) (z : Trip m n h c) => LowB q ρ p y z 0 0) := by
  refine stable q.tB (cuts q.tA q.a) q.S (pulses q.tH)
    (fun y : Trip m n h b => (y.1,y.2.1,y.2.2))
    (fun p (z : Trip m n h c) => (z.1,sendB q ρ p z 0,sendH q p z 0)) (by intros;rfl) ?_ ?_ hB
  · intro z p p' e
    exact Prod.ext (by simp [line]) (Prod.ext (sendB_line q ρ z p p' 0 e) (sendH_line q z p p' 0 e))
  intro p x y e
  exact Prod.ext rfl (Prod.ext (b_linear q ρ p 0 x y e) (h_linear q p 0 x y e))

theorem front_H (hH : ∃ (p : Coeff q l) (y : Trip m n h b) (z : Trip m n h c),
    High q p y z 1) :
    Concord (fun (p : Coeff q l) (y : Trip m n h b) (z : Trip m n h c) => High q p y z 1) := by
  refine stable q.tH (muted q.tB q.b q.T) ∅ (0 : Rate m)
    (fun y : Trip m n h b => (y.2.1,y.2.2,y.1))
    (fun (p : Coeff q l) (z : Trip m n h c) => (z.2.1,sendH q p z 1,z.1)) (by intros;rfl) ?_ ?_ hH
  · intro z p p' e
    exact Prod.ext (by simp [line]) (Prod.ext (sendH_line q z p p' 1 e) (by simp [line]))
  intro p x y e
  exact Prod.ext rfl (Prod.ext (h_linear q p 1 x y e) rfl)

#print axioms b_linear
#print axioms h_linear
#print axioms sendB_line
#print axioms sendH_line
#print axioms front_A
#print axioms front_B
#print axioms front_H
end
end RectangularH3.Four.Bins.Shape.Opposite.Asym.Cascade.Split.Double.Kit57


/-! The two real mixed donors give four off-diagonal corrections:
rows at unmarked labels go in the primary account; complementary
marked labels go in the secondary account. -/
namespace RectangularH3.Four.Bins.Shape.Opposite.Asym.Cascade.Split.Double.Kit57
noncomputable section
open scoped BigOperators
variable {m n h c b r l : ℕ}

theorem lamp (T : Vec r) (D : Rate m) (S : Finset (Fin h)) (E : Rate h)
    (y : Team m b) (Y : Team r b) (B : Team h b)
    (z : Team m c) (W W' : Team r c) (Z Z' : Team h c)
    (e : ℂ) (v : Frame m c b S) :
    lawMap T D S E y Y B z (line e W W') (line e Z Z') v=
      lawMap T D S E y Y B z W Z v+
        e • ((lawMap T D S E y Y B z W' Z'-lawMap T D S E y Y B z W Z) v) := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · simp [lawMap]
  · funext i
    simp [lawMap,row0_eval,row1_eval,line_app,third_line]
  · funext a
    simp [lawMap,row0_eval,line_app,third_line]
    ring
  funext a
  simp [lawMap,row0_eval,row1_eval,line_app,third_line]

theorem wave (S : Finset (Fin h)) (α : Team h m) (Z : Team m c) (W : Team h c)
    (e δ : ℂ) :
    shifted S α Z W (e*δ)=line e (shifted S α Z W 0) (shifted S α Z W δ) := by
  funext i
  by_cases hi : i∈S <;> simp [shifted,hi,line,mul_smul]

abbrev DataA (q : Scheme m n h) (b c : ℕ) := Frame h c b q.T
abbrev DataB (q : Scheme m n h) (b c : ℕ) := Frame m c b q.S
abbrev DataH (m n b c : ℕ) := Frame n c b (∅ : Finset (Fin m))
abbrev PayA (q : Scheme m n h) (b c : ℕ) := View h m c b q.T
abbrev PayB (q : Scheme m n h) (b c : ℕ) := View m n c b q.S
abbrev PayH (m n h b c : ℕ) := View n h c b (∅ : Finset (Fin m))

variable (q : Scheme m n h) (ρ : Sender q.S q.T l) (p : Coeff q l)
    (y : Trip m n h b) (Z : Trip m n h c)

def takingH : DataB q b c →ₗ[ℂ] (Rows c h m → ℂ) :=
  LinearMap.pi fun r => r.elim (fun _ => 0) fun r' => r'.elim (fun _ => 0) fun s =>
    s.elim (fun _ => 0) fun a =>
      if a.1∈q.S then 0 else (q.tH a.2+q.tH a.1) •
        ((row0 (Z.2.2 a.1) (y.2.2 a.2)).comp (LinearMap.fst ℂ _ _))

def givingH : DataA q b c →ₗ[ℂ] (↥q.S × Fin h → ℂ) :=
  LinearMap.pi fun a => diff q.k (q.tH a.2) (q.tH a.1.val) •
    ((row0 (Z.2.2 a.1.val) (y.2.2 a.2)).comp (LinearMap.fst ℂ _ _))

def takingB : DataA q b c →ₗ[ℂ] (Rows c n h → ℂ) :=
  LinearMap.pi fun r => r.elim (fun _ => 0) fun r' => r'.elim (fun _ => 0) fun s =>
    s.elim (fun _ => 0) fun a =>
      if a.1∈q.T then 0 else (q.tB a.2+q.tB a.1) •
        ((row0 (Z.2.1 a.1) (y.2.1 a.2)).comp (LinearMap.fst ℂ _ _))

def givingB : DataH m n b c →ₗ[ℂ] (↥q.T × Fin n → ℂ) :=
  LinearMap.pi fun a => diff q.b (q.tB a.2) (q.tB a.1.val) •
    ((row0 (Z.2.1 a.1.val) (y.2.1 a.2)).comp (LinearMap.fst ℂ _ _))

def xAB : DataB q b c →ₗ[ℂ] PayA q b c :=
  (takingH q y Z).prod 0
def xAH : DataH m n b c →ₗ[ℂ] PayA q b c :=
  LinearMap.prod 0 (LinearMap.prod 0 ((givingB q y Z).prod 0))
def xBA : DataA q b c →ₗ[ℂ] PayB q b c :=
  LinearMap.prod 0 (LinearMap.prod 0 ((givingH q y Z).prod 0))
def xHA : DataA q b c →ₗ[ℂ] PayH m n h b c :=
  (takingB q y Z).prod 0

def aBill (v : ℂ) := lawMap q.tA (muted q.tH q.k q.S) q.T (pulses q.tB)
  y.2.2 y.1 y.2.1 Z.2.2 Z.1 (sendB q ρ p Z v)
def bBill (u v : ℂ) := lawMap q.tB (cuts q.tA q.a) q.S (pulses q.tH)
  y.1 y.2.1 y.2.2 Z.1 (sendB q ρ p Z v) (sendH q p Z u)
def hBill (u : ℂ) := lawMap q.tH (muted q.tB q.b q.T) ∅ (0 : Rate m)
  y.2.1 y.2.2 y.1 Z.2.1 (sendH q p Z u) Z.1

theorem a_change (f γ : ℂ) (x : DataA q b c) :
    aBill q ρ p y Z (f*γ) x=aBill q ρ p y Z 0 x+
      f • ((aBill q ρ p y Z γ-aBill q ρ p y Z 0) x) := by
  unfold aBill sendB
  rw [wave]
  have h := lamp q.tA (muted q.tH q.k q.S) q.T (pulses q.tB) y.2.2 y.1 y.2.1
    Z.2.2 Z.1 Z.1 (sendB q ρ p Z 0) (sendB q ρ p Z γ) f x
  rw [show line f Z.1 Z.1=Z.1 by simp [line]] at h
  exact h

theorem b_change (e δ v : ℂ) (x : DataB q b c) :
    bBill q ρ p y Z (e*δ) v x=bBill q ρ p y Z 0 v x+
      e • ((bBill q ρ p y Z δ v-bBill q ρ p y Z 0 v) x) := by
  unfold bBill sendH
  rw [wave]
  have h := lamp q.tB (cuts q.tA q.a) q.S (pulses q.tH) y.1 y.2.1 y.2.2 Z.1
    (sendB q ρ p Z v) (sendB q ρ p Z v) (sendH q p Z 0) (sendH q p Z δ) e x
  rw [show line e (sendB q ρ p Z v) (sendB q ρ p Z v)=sendB q ρ p Z v by simp [line]] at h
  exact h

theorem owner_change (u f γ : ℂ) (x : DataB q b c) :
    bBill q ρ p y Z u (f*γ) x=bBill q ρ p y Z u 0 x+
      f • ((bBill q ρ p y Z u γ-bBill q ρ p y Z u 0) x) := by
  unfold bBill sendB
  rw [wave]
  have h := lamp q.tB (cuts q.tA q.a) q.S (pulses q.tH) y.1 y.2.1 y.2.2 Z.1
    (sendB q ρ p Z 0) (sendB q ρ p Z γ) (sendH q p Z u) (sendH q p Z u) f x
  rw [show line f (sendH q p Z u) (sendH q p Z u)=sendH q p Z u by simp [line]] at h
  exact h

theorem h_change (e δ : ℂ) (x : DataH m n b c) :
    hBill q p y Z (e*δ) x=hBill q p y Z 0 x+e • ((hBill q p y Z δ-hBill q p y Z 0) x) := by
  unfold hBill sendH
  rw [wave]
  have h := lamp q.tH (muted q.tB q.b q.T) ∅ (0 : Rate m) y.2.1 y.2.2 y.1 Z.2.1
    (sendH q p Z 0) (sendH q p Z δ) Z.1 Z.1 e x
  rw [show line e Z.1 Z.1=Z.1 by simp [line]] at h
  exact h

#print axioms lamp
#print axioms wave
#print axioms a_change
#print axioms b_change
#print axioms owner_change
#print axioms h_change
end
end RectangularH3.Four.Bins.Shape.Opposite.Asym.Cascade.Split.Double.Kit57

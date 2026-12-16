import SharpResidual34
import FlagCap34

/-! A concrete domain where the full contact flag and a genuinely
    simultaneous p-owner cut force the width of any surviving plane. -/
namespace RectangularH3.FortyEight
noncomputable section
variable {a b c r H M p L₀ E w : ℕ}

theorem strip_charge34 (ht : 0<L₀) (hl : 3*L₀ ≤ c) (h₀ : L₀+c ≤ L₀*L₀)
    (hslack : r*L₀ < E*c+L₀+c) (hp : E+L₀ ≤ p*L₀) :
    r + L₀ ≤ p*(c-L₀)+E := by
  apply Nat.le_of_mul_le_mul_right _ ht
  calc
    (r+L₀)*L₀ = r*L₀ + L₀*L₀ := Nat.add_mul _ _ _
    _ ≤ E*c+L₀*L₀+L₀*L₀ := by omega
    _ ≤ E*c+L₀*(c-L₀) := by
      have h := Nat.mul_le_mul_left L₀ (show L₀+L₀ ≤ c-L₀ by omega)
      rw [Nat.mul_add] at h
      omega
    _ = (E+L₀)*(c-L₀) + E*L₀ := by
      have h := Nat.mul_add E (c-L₀) L₀
      rw [Nat.sub_add_cancel (by omega : L₀ ≤ c)] at h
      rw [Nat.add_mul]
      omega
    _ ≤ (p*L₀)*(c-L₀) + E*L₀ := Nat.add_le_add_right (Nat.mul_le_mul_right _ hp) _
    _ = (p*(c-L₀)+E)*L₀ := by ring

theorem flag_collision34 (hsum : w+M=L₀) (he : H+w ≤ E) (hc : L₀ ≤ c)
    (hflag : c*H + M*(E-H-w) < r*M+H*w) (hlo : p*M ≤ H)
    (hgate : r+L₀ ≤ p*(c-L₀)+E) : False := by
  have h₁ : M*(E-H-w)+M*H+M*w=M*E := by
    rw [← Nat.mul_add,← Nat.mul_add,show E-H-w+H+w=E by omega]
  have h₂ : (c-L₀)*H+H*w+M*H=c*H := by
    rw [Nat.mul_comm H w,← Nat.add_mul,← Nat.add_mul,show c-L₀+w+M=c by omega]
  have h₃ := Nat.mul_le_mul_right M hgate
  rw [Nat.add_mul,Nat.add_mul,show p*(c-L₀)*M=(c-L₀)*(p*M) by ring] at h₃
  have h₄ := Nat.mul_le_mul_left (c-L₀) hlo
  have h₅ := Nat.mul_le_mul_right M (show w ≤ L₀ by omega)
  rw [Nat.mul_comm w M] at h₅
  rw [Nat.mul_comm E M] at h₃
  omega

def ownerGate34 (a b c : ℕ) := deficit a b c / L a b + 2
def widthGate34 (a : ℕ) := a/4+2

def deep34 (a b c : ℕ) : Prop :=
  let q := deficit a b c / L a b
  5*L a b ≤ (q+1)*(q+1)

theorem depth_first34 (hs : Strict a b c) (hl : 3*L a b ≤ c)
    (hd : deep34 a b c) : 16 ≤ a := by
  let t := L a b
  let E := deficit a b c
  let q := E/t
  have hf := hs.first
  have hb := hs.ordered₁
  have ht : 6 ≤ t ∧ b ≤ t := by unfold t L;omega
  have h₀ : q*t ≤ E := Nat.div_mul_le_self _ _
  have h₂ : 4*E ≤ a*b := deficit_scale32 (q:=4) hs (by omega)
  have h₃ : 4*q ≤ a := by
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < t)
    rw [Nat.mul_assoc]
    exact ((Nat.mul_le_mul_left 4 h₀).trans h₂).trans (Nat.mul_le_mul_left a ht.2)
  have h₄ : 5*t ≤ (q+1)*(q+1) := hd
  by_contra! hn
  have h := Nat.mul_le_mul (by omega : q+1≤4) (by omega : q+1≤4)
  omega

theorem strip_cuts34 (hs : Strict a b c)
    (hl : 3*L a b ≤ c) (hd : deep34 a b c) :
    let p := ownerGate34 a b c
    let K := widthGate34 a
    let E := deficit a b c
    let t := L a b
    p ≤ K ∧ K ≤ a ∧ p*(t+1-p) ≤ E ∧ E ≤ K*(t+1-K) ∧
      expected a b c + t ≤ p*(c-t)+E := by
  let t := L a b
  let E := deficit a b c
  let q := E/t
  let p := q+2
  let K := widthGate34 a
  have hb := hs.ordered₁
  have hf := depth_first34 hs hl hd
  have ht : 16 ≤ t ∧ b ≤ t ∧ t ≤ 2*b := by unfold t L;omega
  have ht₀ : 0 < t := by omega
  have h₀ : q*t ≤ E := Nat.div_mul_le_self _ _
  have h₁ : E < (q+1)*t := (Nat.div_lt_iff_lt_mul ht₀).mp (by unfold q;omega)
  rw [Nat.add_mul,Nat.one_mul] at h₁
  have h₂ : 4*E ≤ a*b := deficit_scale32 (q:=4) hs (by omega)
  have h₃ : 4*q ≤ a := by
    apply Nat.le_of_mul_le_mul_right _ ht₀
    rw [Nat.mul_assoc]
    exact ((Nat.mul_le_mul_left 4 h₀).trans h₂).trans (Nat.mul_le_mul_left a ht.2.1)
  have h₄ : 5*t ≤ (q+1)*(q+1) := hd
  have h₅ : 5 ≤ q := by
    by_contra! hh
    have h := Nat.mul_le_mul (by omega : q+1 ≤ 5) (by omega : q+1 ≤ 5)
    omega
  have hmax : t+c ≤ t*t := by
    have h := residual_box34 hs ht.1
    have h' := (strict_labels28 hs).trans (expected_pos_lt_product hs).2
    change 3*(a*b) ≤ t*t at h
    omega
  have hp : p ≤ K ∧ K ≤ a ∧ K+1 ≤ a ∧ 4*K ≥ a := by
    unfold p K widthGate34
    omega
  have h₆ : 2*t ≤ p*(p-1) := by
    have h := Nat.mul_le_mul (by unfold p;omega : q+1 ≤ p)
      (by unfold p;omega : q+1 ≤ p-1)
    omega
  have h₇ : E+t ≤ p*t ∧ p*t ≤ E+2*t := by unfold p;rw [Nat.add_mul];omega
  change p ≤ K ∧ K ≤ a ∧ p*(t+1-p) ≤ E ∧ E ≤ K*(t+1-K) ∧ expected a b c+t ≤ p*(c-t)+E
  refine ⟨hp.1,hp.2.1,?_,?_,strip_charge34 ht₀ hl hmax (slack34 hs) h₇.1⟩
  · have h : p*(t+1-p)+p*(p-1)=p*t := by
      rw [← Nat.mul_add,show t+1-p+(p-1)=t by have := hp.1; have := hp.2.1;unfold p at *;omega]
    omega
  · have h := Nat.mul_le_mul_right b hp.2.2.2
    rw [Nat.mul_assoc 4 K b] at h
    have hs' : b ≤ t+1-K := by unfold t L;omega
    exact (show E ≤ K*b by omega).trans (Nat.mul_le_mul_left K hs')

theorem gate_minima34 (hs : Strict a b c) (hl : 3*L a b ≤ c)
    (hd : deep34 a b c) :
    ∃ K : ℕ, deficit a b c / L a b+1 ≤ K ∧ 5 ≤ K ∧ K ≤ widthGate34 a ∧ 4*K ≤ L a b ∧ 5*L a b ≤ K*K ∧
      K*L a b ≤ deficit a b c+K*K+L a b ∧ deficit a b c ≤ K*(L a b+1-K) := by
  let t := L a b
  let E := deficit a b c
  let q := E/t
  have ha := depth_first34 hs hl hd
  have hb := hs.ordered₁
  have ht : 16 ≤ t ∧ 4*widthGate34 a ≤ t := by unfold t L widthGate34;omega
  have h₀ : q*t ≤ E := Nat.div_mul_le_self _ _
  have h₁ : 5*t ≤ (q+1)*(q+1) := hd
  have hq : 5 ≤ q := by
    by_contra! hn
    have h := Nat.mul_le_mul (by omega : q+1 ≤ 5) (by omega : q+1 ≤ 5)
    omega
  let P := fun k => E ≤ k*(t+1-k)
  have hx : ∃ k : ℕ, P k := ⟨widthGate34 a,(strip_cuts34 hs hl hd).2.2.2.1⟩
  let K := Nat.find hx
  have hK : K ≤ widthGate34 a := Nat.find_min' hx (strip_cuts34 hs hl hd).2.2.2.1
  have he : E ≤ K*(t+1-K) := Nat.find_spec hx
  have hq' : q+1 ≤ K := by
    have h : 5*t ≤ E := (Nat.mul_le_mul_right t hq).trans h₀
    have h' : 2 ≤ K := by
      by_contra! hn
      have h'' := Nat.mul_le_mul (by omega : K ≤ 1) (by omega : t+1-K ≤ t+1)
      omega
    by_contra! hn
    have h'' := Nat.mul_lt_mul_of_pos_left (by omega : t+1-K<t) (by omega : 0<K)
    exact (Nat.not_lt_of_le he)
      (h''.trans_le ((Nat.mul_le_mul_right _ (by omega : K≤q)).trans h₀))
  refine ⟨K,hq',by omega,hK,by omega,h₁.trans (Nat.mul_le_mul hq' hq'),?_,he⟩
  have hmin : (K-1)*(t+1-(K-1)) < E :=
    Nat.lt_of_not_ge (Nat.find_min hx (show K-1<K by omega))
  have hlower : K*t ≤ (K-1)*(t+1-(K-1))+K*K+t := by
    have h := Nat.mul_le_mul (show K-1 ≤ K by omega) (show K-1 ≤ K by omega)
    have h' : (K-1)*(t+1-(K-1))+(K-1)*(K-1)=(K-1)*(t+1) := by
      rw [← Nat.mul_add,Nat.sub_add_cancel (show K-1 ≤ t+1 by omega)]
    have h'' : (K-1)*t+t=K*t := by
      rw [← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel (show 1 ≤ K by omega)]
    rw [Nat.mul_add,Nat.mul_one] at h'
    omega
  exact hlower.trans (Nat.add_le_add_right (Nat.add_le_add_right hmin.le _) _)

theorem critical34 (hs : Strict a b c) :
    deficit a b c*c ≤ expected a b c * L a b := by
  let r := expected a b c
  let E := deficit a b c
  have ha := hs.first
  have h₀ : a*b*c ≤ (L a b+c)*r := by
    rw [show L a b+c = a+b+c-2 by unfold L;omega]
    exact (ceilDiv_le_iff_le_mul (by omega : 0 < a+b+c-2)).mp le_rfl
  have he : a*b=E+r := (Nat.sub_add_cancel (expected_pos_lt_product hs).2.le).symm
  rw [he,Nat.add_mul E r c,Nat.mul_comm (L a b+c) r,Nat.mul_add] at h₀
  exact Nat.le_of_add_le_add_right h₀

theorem deep_band34 (hs : Strict a b c) (ha : 1000 ≤ a)
    (hwide : 2000*L a b ≤ a*a) (hl : 3*L a b ≤ c) (hu : c ≤ 8*L a b) :
    deep34 a b c := by
  let t := L a b
  let E := deficit a b c
  let q := E/t
  have hb := hs.ordered₁
  have ht : 0 < t ∧ t ≤ 2*b := by unfold t L;omega
  have h₁ : E < (q+1)*t := (Nat.div_lt_iff_lt_mul ht.1).mp (by unfold q;omega)
  have h₄ : a*t ≤ 20*E := by
    have h := (cubic_band33 hs ha hl hu).2.2.2.1
    have h' := (Nat.le_div_iff_mul_le (by omega : 0 < b)).mp h
    calc
      _ ≤ (10*(a/9))*(2*b) := Nat.mul_le_mul (by omega) ht.2
      _ = 20*(a/9*b) := by ring
      _ ≤ 20*E := Nat.mul_le_mul_left _ h'
  have h₅ : a ≤ 20*(q+1) := by
    apply Nat.le_of_mul_le_mul_right _ ht.1
    rw [Nat.mul_assoc 20 (q+1) t]
    exact h₄.trans (Nat.mul_le_mul_left _ h₁.le)
  have h := Nat.mul_le_mul h₅ h₅
  rw [show 20*(q+1)*(20*(q+1))=400*((q+1)*(q+1)) by ring] at h
  change 5*t ≤ (q+1)*(q+1)
  omega

#print axioms depth_first34
#print axioms strip_charge34
#print axioms flag_collision34
#print axioms strip_cuts34
#print axioms gate_minima34
#print axioms critical34
#print axioms deep_band34
end
end RectangularH3.FortyEight

import FortyEightIntegralMeasuredProfile141

/-! An exact selected raw-leaf transfer into the published mixed catalog.
This is leaf #0 of MIXED_RATES.jsonl, not a replacement cover and not
a claim of establishing the geometric profile bounds. -/
namespace RectangularH3.FortyEight
open Mixed Module Set
noncomputable section

set_option maxRecDepth 4096

private theorem mixedLeafZero_index143 : 0<mixedRows00134.length := by
  rw [mixedRows00134_length]
  decide

def mixedLeafZero143 : MixedRow134 :=
  mixedRows00134[0]'mixedLeafZero_index143

theorem mixedLeafZero_mem143 : mixedLeafZero143 ∈ allMixedRows134 := by
  unfold allMixedRows134
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.getElem_mem mixedLeafZero_index143)))

def mixedLeafZero_h143 : ℝ := 49539640632/12009014851

def mixedLeafZero_M143 : ℝ :=
  33759302225888230602025296770005283373056/38628638820760953886716201431646625868991

theorem mixedLeafZero_B143 : (lowChoices132 10 3 49).card=59049 := by
  rw [low_choices_card_uncut141 (by decide : 10*(3-1)<49)]
  decide

theorem mixedLeafZero_C143 : (lowChoices132 9 3 49).card=19683 := by
  rw [low_choices_card_uncut141 (by decide : 9*(3-1)<49)]
  decide

theorem mixedLeafZero_pi143 {b : ℕ} (hb : 858≤b) :
    mixedLeafZero143.pi.num*(2*b)+mixedLeafZero143.pi.den*(10*9)≤
      2*b*mixedLeafZero143.pi.den := by
  change 325*(2*b)+343*(10*9)≤2*b*343
  omega

/-- Verified four measured-profile checks for this row, from integer
corner bounds. In particular the moving-cost comparison still depends
on the measured ratio H/ρ, not on separate maximization of H and
minimization of ρ. -/
theorem mixedLeafZero_measured143 {b H N ρ P : ℕ}
    (hb : 858≤b) (hH : H≤173) (hN₀ : 38340≤N) (hN₁ : N≤59049)
    (hρ : ρ≤1885) (hratio : 4400*H≤413*ρ) (hP : P≤(H+ρ)*(b+47)) :
    MeasuredMixedProfile141 mixedLeafZero143 49 b 10 5 59049 19683 H N ρ P := by
  refine ⟨?_,?_,?_,?_⟩
  · exact (Nat.mul_le_mul_right mixedLeafZero143.rho.den hρ).trans (by decide)
  · rw [min_eq_right hN₁]
    have hbR : (858:ℝ)≤b := by exact_mod_cast hb
    have hHR : (H:ℝ)≤173 := by exact_mod_cast hH
    have hNR : (38340:ℝ)≤N := by exact_mod_cast hN₀
    have hA : 36000*(b:ℝ)≤38340*(3*b-1760) := by linarith
    have hB : 38340*(3*(b:ℝ)-1760)≤N*(3*b-1760) :=
      mul_le_mul_of_nonneg_right hNR (by linarith)
    have hC : (10*(H:ℝ)+30)*(N:ℝ)≤1760*(N:ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg N)
    have hD : 36000*(b:ℝ)+(10*(H:ℝ)+30)*N≤3*b*N := by
      have he := hA.trans hB
      nlinarith only [he,hC]
    have heR : 12000*((b:ℝ)*59049)+10*(H:ℝ)*19683*N+10*(N:ℝ)*59049≤(b:ℝ)*59049*N :=
      by nlinarith only [hD]
    have he : 12000*(b*59049)+10*H*19683*N+10*N*59049≤b*59049*N := by exact_mod_cast heR
    let d := mixedLeafZero143.T.den
    have hnum : mixedLeafZero143.T.num*49^2≤d*12000 := by decide
    calc
      _ ≤ (d*12000)*b*59049 + d*10*H*19683*N + d*10*N*59049 :=
        Nat.add_le_add_right (Nat.add_le_add_right
          (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hnum)) _) _
      _ = d*(12000*(b*59049)+10*H*19683*N+10*N*59049) := by ring
      _ ≤ d*(b*59049*N) := Nat.mul_le_mul_left _ he
      _ = _ := by ring
  · calc
      _ ≤ mixedLeafZero143.cost.den*10*5*173 := Nat.mul_le_mul_left _ hH
      _ ≤ mixedLeafZero143.cost.num*49^2*858 := by decide
      _ ≤ _ := Nat.mul_le_mul_left _ hb
  · have hW : 858*(b+47)≤905*b := by omega
    have hS : 4400*(H+ρ)≤4813*ρ := by omega
    have hMul : (858*4400)*P≤(905*4813)*b*ρ := calc
      _ ≤ (858*4400)*((H+ρ)*(b+47)) := Nat.mul_le_mul_left _ hP
      _ = (858*(b+47))*(4400*(H+ρ)) := by ring
      _ ≤ (905*b)*(4813*ρ) := Nat.mul_le_mul hW hS
      _ = _ := by ring
    let d := mixedLeafZero143.right.den
    let p := mixedLeafZero143.right.num
    have hRate : (905*4813)*d≤(858*4400)*p := by decide
    have he : (858*4400)*(P*d)≤(858*4400)*(p*b*ρ) := calc
      _ = ((858*4400)*P)*d := by ring
      _ ≤ ((905*4813)*b*ρ)*d := Nat.mul_le_mul_right _ hMul
      _ = ((905*4813)*d)*b*ρ := by ring
      _ ≤ ((858*4400)*p)*b*ρ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hRate)
      _ = _ := by ring
    exact Nat.le_of_mul_le_mul_left he (by decide)

/-- Archive's h and M imply the simpler integer upper and ratio gates.
Here m is the dimension of the true genuine contact space. -/
theorem mixedLeafZero_profile_corners143 {m H ρ : ℕ}
    (hm : (m:ℝ)≤49*mixedLeafZero_M143) (hH : (H:ℝ)≤mixedLeafZero_h143*m)
    (hρ : ρ=⌈(49-mixedLeafZero_h143)*(m:ℝ)⌉₊) :
    H≤173 ∧ ρ≤1885 ∧ 4400*H≤413*ρ := by
  have hm43 : (49:ℝ)*mixedLeafZero_M143<43 := by norm_num [mixedLeafZero_M143]
  have hm43N : m<43 := by exact_mod_cast hm.trans_lt hm43
  have hmR : (m:ℝ)≤42 := by exact_mod_cast (show m≤42 by omega)
  have hh : 0≤mixedLeafZero_h143 := by norm_num [mixedLeafZero_h143]
  have hh5 : mixedLeafZero_h143≤5 := by norm_num [mixedLeafZero_h143]
  have hh413 : 100*mixedLeafZero_h143≤413 := by norm_num [mixedLeafZero_h143]
  have hHu : mixedLeafZero_h143*42<174 := by norm_num [mixedLeafZero_h143]
  have hHr : (H:ℝ)<174 := hH.trans_lt ((mul_le_mul_of_nonneg_left hmR hh).trans_lt hHu)
  have hHn : H<174 := by exact_mod_cast hHr
  have hpc : 0≤49-mixedLeafZero_h143 := by linarith
  have hru : (49-mixedLeafZero_h143)*42≤1885 := by norm_num [mixedLeafZero_h143]
  have hρn : ρ≤1885 := by
    rw [hρ,Nat.ceil_le]
    exact (mul_le_mul_of_nonneg_left hmR hpc).trans hru
  have hρlo : (49-mixedLeafZero_h143)*(m:ℝ)≤ρ := by rw [hρ]; exact Nat.le_ceil _
  have hr44 : (44:ℝ)*(m:ℝ)≤ρ :=
    (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg m)).trans hρlo
  have hH413 : (100:ℝ)*(H:ℝ)≤413*(m:ℝ) := calc
    _ ≤ 100*(mixedLeafZero_h143*(m:ℝ)) := mul_le_mul_of_nonneg_left hH (by norm_num)
    _ = (100*mixedLeafZero_h143)*(m:ℝ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hh413 (Nat.cast_nonneg m)
  have hx : (4400:ℝ)*(H:ℝ)≤413*(ρ:ℝ) := by linarith
  exact ⟨by omega,hρn,by exact_mod_cast hx⟩

/-- This numerical packet-room statement does not manufacture the
genuine 49-plane packet. It establishes exactly the size requirements
for the pure full-plane branch if that packet comes from the Hessian. -/
theorem mixedLeafZero_packet_room143 {b m H ρ N : ℕ}
    (hb : 858≤b) (hm0 : 0<m) (hm : (m:ℝ)≤49*mixedLeafZero_M143)
    (hH : (H:ℝ)≤mixedLeafZero_h143*m)
    (hρ : ρ=⌈(49-mixedLeafZero_h143)*(m:ℝ)⌉₊) (hN : 38340≤N) :
    m≤b-49 ∧ 0<ρ ∧ ρ≤N ∧ H+ρ≤49*m := by
  have hm43 : (49:ℝ)*mixedLeafZero_M143<43 := by norm_num [mixedLeafZero_M143]
  have hm43N : m<43 := by exact_mod_cast hm.trans_lt hm43
  have hh : mixedLeafZero_h143<49 := by norm_num [mixedLeafZero_h143]
  have hmP : 0<(m:ℝ) := Nat.cast_pos.mpr hm0
  have hρpos : 0<ρ := by
    rw [hρ]
    exact Nat.ceil_pos.mpr (mul_pos (sub_pos.mpr hh) hmP)
  have hHR : (H:ℝ)≤49*m :=
    hH.trans (mul_le_mul_of_nonneg_right hh.le hmP.le)
  have hHN : H≤49*m := by exact_mod_cast hHR
  have hSum : ρ≤49*m-H := by
    rw [hρ,Nat.ceil_le,Nat.cast_sub hHN]
    push_cast
    nlinarith only [hH]
  obtain ⟨_,hρhi,_⟩ := mixedLeafZero_profile_corners143 hm hH hρ
  exact ⟨by omega,hρpos,by omega,by omega⟩

#print axioms mixedLeafZero_packet_room143

/-- Physical integer deficits in the chosen raw leaf, before geometric
analysis.  E<4L follows from floor(E/L)=3 and gives room for the same
balanced owner budget and actual outside sample count. -/
theorem mixedLeafZero_raw_dimensions143 {b c N : ℕ}
    (h : Strict 49 b c)
    (hblo : (35/2:ℝ)*49≤b) (hbhi : (b:ℝ)≤18*49)
    (hs : deficit 49 b c/L 49 b=3)
    (hE3 : 3*b≤deficit 49 b c)
    (hN : N+49=expected 49 b c) :
    858≤b ∧ 882≥b ∧ deficit 49 b c≤b*5 ∧ 38340≤N ∧ N≤59049 := by
  have hbR : (857:ℝ)<b := by linarith
  have hbn : 857<b := by exact_mod_cast hbR
  have hbhi' : (b:ℝ)≤882 := by linarith
  have hbh : b≤882 := by exact_mod_cast hbhi'
  let E := deficit 49 b c
  let ℓ := L 49 b
  let r := expected 49 b c
  have he : r+E=49*b := by
    have hr := strict_radial_room132 h
    change expected 49 b c + (49*b-expected 49 b c)=49*b
    omega
  have hℓ : ℓ=b+47 := by unfold ℓ L; omega
  have hℓ' : 0<ℓ := by omega
  have hs' : E/ℓ=3 := hs
  have hmod := Nat.mod_lt E hℓ'
  have hdiv := Nat.mod_add_div E ℓ
  rw [hs',hℓ] at hdiv
  rw [hℓ] at hmod
  have hEcap : 4*E≤17*b := by omega
  change N+49=r at hN
  change 3*b≤E at hE3
  change 858≤b ∧ 882≥b ∧ E≤b*5 ∧ 38340≤N ∧ N≤59049
  exact ⟨by omega,hbh,by omega,by omega,by omega⟩

/-- Exact chosen raw-leaf transfer: the full actual generic incidence
cannot occur once the archived h and M geometry is verified. No
analytically normalized contact profile inequalities remain as inputs. -/
theorem no_actual_selected_raw_leaf143
    {I : Type*} [Finite I] {b c : ℕ}
    (h : Strict 49 b c)
    (hblo : (35/2:ℝ)*49≤b) (hbhi : (b:ℝ)≤18*49)
    (_hLong : L 49 b<c)
    (hs : deficit 49 b c/L 49 b=3)
    (hE3 : 3*b≤deficit 49 b c)
    (m H N ρ P : I → ℕ) (outside : ∀ i, Fin (N i) ↪ Fin (expected 49 b c))
    (hGeometry : ∀ i, 0<ρ i → ρ i≤N i →
      (m i:ℝ)≤49*mixedLeafZero_M143 ∧ (H i:ℝ)≤mixedLeafZero_h143*m i ∧
      ρ i=⌈(49-mixedLeafZero_h143)*(m i:ℝ)⌉₊ ∧
      N i+49=expected 49 b c ∧ P i≤(H i+ρ i)*(b+47)) :
    ¬ Contact.Generic (fun z : Fin (expected 49 b c) × (Fin 49 ⊕ Fin b) → ℂ =>
      ∃ i, FullIncidence (expected 49 b c+H i) (ρ i) (P i:ℝ)
        (fun t j l => z (t,Sum.inr j)*z (t,Sum.inl l))
        (fun j l => z (outside i j,Sum.inl l))) := by
  have hbR : (857:ℝ)<b := by linarith
  have hb' : 858≤b := by exact_mod_cast hbR
  have hE : deficit 49 b c≤b*5 := by
    have hL : L 49 b=b+47 := by unfold L; omega
    have hmod := Nat.mod_lt (deficit 49 b c) (show 0<L 49 b by omega)
    have hsum := Nat.mod_add_div (deficit 49 b c) (L 49 b)
    rw [hs,hL] at hsum
    rw [hL] at hmod
    omega
  have hr : expected 49 b c+deficit 49 b c=49*b := by
    unfold deficit
    have hRoom := strict_radial_room132 h
    omega
  apply no_owner_measured_mixed_catalog141 (n:=9) (q₀:=3) (Q:=5)
    (a₀:=49) (by decide) (by decide) (by omega) (by omega) (by decide)
    hr hE3 hE mixedLeafZero_mem143 (by rfl) (mixedLeafZero_pi143 hb')
    H N ρ P outside
  intro i hi hin
  obtain ⟨hm,hH,hρ,hN,hP⟩ := hGeometry i hi hin
  obtain ⟨_,_,_,hN₀,hN₁⟩ := mixedLeafZero_raw_dimensions143 h hblo hbhi hs hE3 hN
  obtain ⟨hH',hρ',hRatio⟩ := mixedLeafZero_profile_corners143 hm hH hρ
  rw [mixedLeafZero_B143,mixedLeafZero_C143]
  exact mixedLeafZero_measured143 hb' hH' hN₀ hN₁ hρ' hRatio hP

#print axioms mixedLeafZero_measured143
#print axioms mixedLeafZero_profile_corners143
#print axioms mixedLeafZero_raw_dimensions143
#print axioms no_actual_selected_raw_leaf143
end
end RectangularH3.FortyEight


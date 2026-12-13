import ResearchVerification.Friedland.SquareWidthAnchors

/-! Replace enumeration of every width by a certificate of constant-rank-increment
intervals on each parity. Uses the existing exact expected_step_le theorem.
This candidate is not yet Lean-checked; no new axiom or tensor witness. -/

namespace ResearchVerification.Friedland.SquareH2.AnchorGapCertificate
open SquareWidthAnchors
open scoped Nat

theorem expected_le_after (a m n : ℕ) (ha : 2 ≤ a) (hm : 0 < m) :
    expected a (m+2*n) ≤ expected a m+a*n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := expected_step_le a (m+2*n) ha (by omega)
    rw [show m+2*(n+1)=m+2*n+2 by omega, Nat.mul_succ]
    omega

def Flat (a l u : ℕ) : Prop :=
  l ≤ u ∧ l % 2 = u % 2 ∧
    expected a u = expected a l + a*((u-l)/2)

instance (a l u : ℕ) : Decidable (Flat a l u) := by
  unfold Flat
  infer_instance

theorem no_anchor_in_flat (a l u m : ℕ) (ha : 3 ≤ a)
    (hl : a ≤ l) (hml : l < m) (hmu : m ≤ u) (hp : m%2=l%2)
    (hf : Flat a l u) : ¬ Anchor a m := by
  obtain ⟨_, hpar, he⟩ := hf
  have hp' : m%2=u%2 := hp.trans hpar
  let j := (m-l-2)/2
  let k := (u-m)/2
  have hj : l+2*j=m-2 := by dsimp [j]; omega
  have hk : m+2*k=u := by dsimp [k]; omega
  have hlen : (u-l)/2=j+1+k := by dsimp [j,k]; omega
  have hpre := expected_le_after a l j (by omega) (by omega)
  rw [hj] at hpre
  have hpost := expected_le_after a m k (by omega) (by omega)
  rw [hk, he] at hpost
  have hmul : a*((u-l)/2)=a*j+a+a*k := by
    rw [hlen]
    ring
  rw [hmul] at hpost
  intro H
  rcases H.2 with H | H <;> omega

def Chain (a hi : ℕ) (lo : ℕ) : List ℕ → Prop
  | [] => Flat a lo hi
  | n :: ns => lo+2 ≤ n ∧ lo%2=n%2 ∧
      Flat a lo (n-2) ∧ Chain a hi n ns

instance (a hi lo : ℕ) (xs : List ℕ) : Decidable (Chain a hi lo xs) := by
  induction xs generalizing lo with
  | nil =>
    change Decidable (Flat a lo hi)
    infer_instance
  | cons n ns ih =>
    change Decidable (lo+2 ≤ n ∧ lo%2=n%2 ∧
      Flat a lo (n-2) ∧ Chain a hi n ns)
    letI := ih n
    infer_instance

theorem chain_member (a hi lo : ℕ) (xs : List ℕ) (hc : Chain a hi lo xs)
    (ha : 3 ≤ a) (hl : a ≤ lo) (m : ℕ) (hlo : lo ≤ m)
    (hhi : m ≤ hi) (hp : m%2=lo%2) (hm : Anchor a m) :
    m ∈ lo :: xs := by
  induction xs generalizing lo with
  | nil =>
    by_cases h : m=lo
    · simp [h]
    · exact (no_anchor_in_flat a lo hi m ha hl (by omega)
        hhi hp hc hm).elim
  | cons n ns ih =>
    obtain ⟨hn,hpar,hf,hr⟩ := hc
    by_cases hmn : m < n
    · by_cases hml : m=lo
      · simp [hml]
      · exact (no_anchor_in_flat a lo (n-2) m ha hl (by omega)
          (by omega) hp hf hm).elim
    · apply List.mem_cons_of_mem
      apply ih (lo := n) <;> first | assumption | omega

/-- Original exhaustive anchor list, with only parity gap endpoint checks. -/
theorem anchor_list_15 : ∀ w : Fin 2552,
    15 ≤ w.val → (w.val < 17 ∨ expected 15 w.val < expected 15 (w.val-2)+15) →
    w.val ∈ [15,16,17,18,19,20,21,22,23,24,25,26,29,30,33,36,39,42,45,50,55,62,69,78,91,110,135,176,247,416,1261] := by
  intro w hw h
  have hm : Anchor 15 w.val := ⟨hw,h⟩
  have hb := w.isLt
  by_cases hp : w.val%2=0
  · have hc : Chain 15 2550 16 [18,20,22,24,26,30,36,42,50,62,78,110,176,416] := by decide
    have hh := chain_member 15 2550 16 [18,20,22,24,26,30,36,42,50,62,78,110,176,416] hc
      (by decide) (by decide) w.val (by omega) (by omega) (by omega) hm
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hh ⊢
    tauto
  · have hc : Chain 15 2551 15 [17,19,21,23,25,29,33,39,45,55,69,91,135,247,1261] := by decide
    have hh := chain_member 15 2551 15 [17,19,21,23,25,29,33,39,45,55,69,91,135,247,1261] hc
      (by decide) (by decide) w.val (by omega) (by omega) (by omega) hm
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hh ⊢
    tauto
/-- Original exhaustive anchor list, with only parity gap endpoint checks. -/
theorem anchor_list_17 : ∀ w : Fin 3844,
    17 ≤ w.val → (w.val < 19 ∨ expected 17 w.val < expected 17 (w.val-2)+17) →
    w.val ∈ [17,18,19,20,21,22,23,24,25,26,27,28,29,30,33,34,35,38,41,42,45,48,51,56,59,64,69,76,85,94,105,120,141,168,205,266,375,630,1905] := by
  intro w hw h
  have hm : Anchor 17 w.val := ⟨hw,h⟩
  have hb := w.isLt
  by_cases hp : w.val%2=0
  · have hc : Chain 17 3842 18 [20,22,24,26,28,30,34,38,42,48,56,64,76,94,120,168,266,630] := by decide
    have hh := chain_member 17 3842 18 [20,22,24,26,28,30,34,38,42,48,56,64,76,94,120,168,266,630] hc
      (by decide) (by decide) w.val (by omega) (by omega) (by omega) hm
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hh ⊢
    tauto
  · have hc : Chain 17 3843 17 [19,21,23,25,27,29,33,35,41,45,51,59,69,85,105,141,205,375,1905] := by decide
    have hh := chain_member 17 3843 17 [19,21,23,25,27,29,33,35,41,45,51,59,69,85,105,141,205,375,1905] hc
      (by decide) (by decide) w.val (by omega) (by omega) (by omega) hm
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hh ⊢
    tauto
/-- Original exhaustive anchor list, with only parity gap endpoint checks. -/
theorem anchor_list_19 : ∀ w : Fin 5512,
    19 ≤ w.val → (w.val < 21 ∨ expected 19 w.val < expected 19 (w.val-2)+19) →
    w.val ∈ [19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,40,41,42,45,46,49,50,53,56,59,62,67,70,75,82,87,94,103,112,123,136,153,176,203,242,297,384,541,908,2737] := by
  intro w hw h
  have hm : Anchor 19 w.val := ⟨hw,h⟩
  have hb := w.isLt
  by_cases hp : w.val%2=0
  · have hc : Chain 19 5510 20 [22,24,26,28,30,32,34,36,40,42,46,50,56,62,70,82,94,112,136,176,242,384,908] := by decide
    have hh := chain_member 19 5510 20 [22,24,26,28,30,32,34,36,40,42,46,50,56,62,70,82,94,112,136,176,242,384,908] hc
      (by decide) (by decide) w.val (by omega) (by omega) (by omega) hm
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hh ⊢
    tauto
  · have hc : Chain 19 5511 19 [21,23,25,27,29,31,33,35,37,41,45,49,53,59,67,75,87,103,123,153,203,297,541,2737] := by decide
    have hh := chain_member 19 5511 19 [21,23,25,27,29,31,33,35,37,41,45,49,53,59,67,75,87,103,123,153,203,297,541,2737] hc
      (by decide) (by decide) w.val (by omega) (by omega) (by omega) hm
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hh ⊢
    tauto
/-- Original exhaustive anchor list, with only parity gap endpoint checks. -/
theorem anchor_list_21 : ∀ w : Fin 7604,
    21 ≤ w.val → (w.val < 23 ∨ expected 21 w.val < expected 21 (w.val-2)+21) →
    w.val ∈ [21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,47,48,49,52,53,56,57,60,63,66,69,72,75,80,83,88,93,100,107,114,123,132,143,156,171,190,215,244,283,336,413,532,749,1254,3781] := by
  intro w hw h
  have hm : Anchor 21 w.val := ⟨hw,h⟩
  have hb := w.isLt
  by_cases hp : w.val%2=0
  · have hc : Chain 21 7602 22 [24,26,28,30,32,34,36,38,40,42,44,48,52,56,60,66,72,80,88,100,114,132,156,190,244,336,532,1254] := by decide
    have hh := chain_member 21 7602 22 [24,26,28,30,32,34,36,38,40,42,44,48,52,56,60,66,72,80,88,100,114,132,156,190,244,336,532,1254] hc
      (by decide) (by decide) w.val (by omega) (by omega) (by omega) hm
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hh ⊢
    tauto
  · have hc : Chain 21 7603 21 [23,25,27,29,31,33,35,37,39,41,43,47,49,53,57,63,69,75,83,93,107,123,143,171,215,283,413,749,3781] := by decide
    have hh := chain_member 21 7603 21 [23,25,27,29,31,33,35,37,39,41,43,47,49,53,57,63,69,75,83,93,107,123,143,171,215,283,413,749,3781] hc
      (by decide) (by decide) w.val (by omega) (by omega) (by omega) hm
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hh ⊢
    tauto
/-- Original exhaustive anchor list, with only parity gap endpoint checks. -/
theorem anchor_list_23 : ∀ w : Fin 10168,
    23 ≤ w.val → (w.val < 25 ∨ expected 23 w.val < expected 23 (w.val-2)+23) →
    w.val ∈ [23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,51,52,53,54,57,58,59,62,63,66,69,70,73,76,79,82,87,90,93,98,103,108,115,120,127,136,145,154,165,178,193,210,231,258,289,328,381,452,553,714,1005,1680,5061] := by
  intro w hw h
  have hm : Anchor 23 w.val := ⟨hw,h⟩
  have hb := w.isLt
  by_cases hp : w.val%2=0
  · have hc : Chain 23 10166 24 [26,28,30,32,34,36,38,40,42,44,46,48,52,54,58,62,66,70,76,82,90,98,108,120,136,154,178,210,258,328,452,714,1680] := by decide
    have hh := chain_member 23 10166 24 [26,28,30,32,34,36,38,40,42,44,46,48,52,54,58,62,66,70,76,82,90,98,108,120,136,154,178,210,258,328,452,714,1680] hc
      (by decide) (by decide) w.val (by omega) (by omega) (by omega) hm
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hh ⊢
    tauto
  · have hc : Chain 23 10167 23 [25,27,29,31,33,35,37,39,41,43,45,47,51,53,57,59,63,69,73,79,87,93,103,115,127,145,165,193,231,289,381,553,1005,5061] := by decide
    have hh := chain_member 23 10167 23 [25,27,29,31,33,35,37,39,41,43,45,47,51,53,57,59,63,69,73,79,87,93,103,115,127,145,165,193,231,289,381,553,1005,5061] hc
      (by decide) (by decide) w.val (by omega) (by omega) (by omega) hm
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hh ⊢
    tauto
/-- Original exhaustive anchor list, with only parity gap endpoint checks. -/
theorem anchor_list_25 : ∀ w : Fin 13252,
    25 ≤ w.val → (w.val < 27 ∨ expected 25 w.val < expected 25 (w.val-2)+25) →
    w.val ∈ [25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,49,50,51,52,53,54,55,56,57,60,61,62,63,66,67,70,71,74,75,78,81,82,85,88,91,94,97,102,105,110,115,120,125,130,137,144,151,160,169,178,189,202,217,234,253,276,305,338,379,430,499,590,725,934,1311,2194,6601] := by
  intro w hw h
  have hm : Anchor 25 w.val := ⟨hw,h⟩
  have hb := w.isLt
  by_cases hp : w.val%2=0
  · have hc : Chain 25 13250 26 [28,30,32,34,36,38,40,42,44,46,50,52,54,56,60,62,66,70,74,78,82,88,94,102,110,120,130,144,160,178,202,234,276,338,430,590,934,2194] := by decide
    have hh := chain_member 25 13250 26 [28,30,32,34,36,38,40,42,44,46,50,52,54,56,60,62,66,70,74,78,82,88,94,102,110,120,130,144,160,178,202,234,276,338,430,590,934,2194] hc
      (by decide) (by decide) w.val (by omega) (by omega) (by omega) hm
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hh ⊢
    tauto
  · have hc : Chain 25 13251 25 [27,29,31,33,35,37,39,41,43,45,47,49,51,53,55,57,61,63,67,71,75,81,85,91,97,105,115,125,137,151,169,189,217,253,305,379,499,725,1311,6601] := by decide
    have hh := chain_member 25 13251 25 [27,29,31,33,35,37,39,41,43,45,47,49,51,53,55,57,61,63,67,71,75,81,85,91,97,105,115,125,137,151,169,189,217,253,305,379,499,725,1311,6601] hc
      (by decide) (by decide) w.val (by omega) (by omega) (by omega) hm
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hh ⊢
    tauto
/-- Original exhaustive anchor list, with only parity gap endpoint checks. -/
theorem anchor_list_8 : ∀ w : Fin 166,
    8 ≤ w.val → (w.val < 10 ∨ expected 8 w.val < expected 8 (w.val-2)+8) →
    w.val ∈ [8,9,10,15,16,33,34] := by
  intro w hw h
  have hm : Anchor 8 w.val := ⟨hw,h⟩
  have hb := w.isLt
  by_cases hp : w.val%2=0
  · have hc : Chain 8 164 8 [10,16,34] := by decide
    have hh := chain_member 8 164 8 [10,16,34] hc
      (by decide) (by decide) w.val (by omega) (by omega) (by omega) hm
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hh ⊢
    tauto
  · have hc : Chain 8 165 9 [15,33] := by decide
    have hh := chain_member 8 165 9 [15,33] hc
      (by decide) (by decide) w.val (by omega) (by omega) (by omega) hm
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hh ⊢
    tauto
/-- Original exhaustive anchor list, with only parity gap endpoint checks. -/
theorem anchor_list_10 : ∀ w : Fin 346,
    10 ≤ w.val → (w.val < 12 ∨ expected 10 w.val < expected 10 (w.val-2)+10) →
    w.val ∈ [10,11,12,13,16,17,23,24,36,37,76,77] := by
  intro w hw h
  have hm : Anchor 10 w.val := ⟨hw,h⟩
  have hb := w.isLt
  by_cases hp : w.val%2=0
  · have hc : Chain 10 344 10 [12,16,24,36,76] := by decide
    have hh := chain_member 10 344 10 [12,16,24,36,76] hc
      (by decide) (by decide) w.val (by omega) (by omega) (by omega) hm
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hh ⊢
    tauto
  · have hc : Chain 10 345 11 [13,17,23,37,77] := by decide
    have hh := chain_member 10 345 11 [13,17,23,37,77] hc
      (by decide) (by decide) w.val (by omega) (by omega) (by omega) hm
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hh ⊢
    tauto
/-- Original exhaustive anchor list, with only parity gap endpoint checks. -/
theorem anchor_list_12 : ∀ w : Fin 630,
    12 ≤ w.val → (w.val < 14 ∨ expected 12 w.val < expected 12 (w.val-2)+12) →
    w.val ∈ [12,13,14,15,17,18,20,21,25,26,33,34,45,46,70,71,145,146] := by
  intro w hw h
  have hm : Anchor 12 w.val := ⟨hw,h⟩
  have hb := w.isLt
  by_cases hp : w.val%2=0
  · have hc : Chain 12 628 12 [14,18,20,26,34,46,70,146] := by decide
    have hh := chain_member 12 628 12 [14,18,20,26,34,46,70,146] hc
      (by decide) (by decide) w.val (by omega) (by omega) (by omega) hm
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hh ⊢
    tauto
  · have hc : Chain 12 629 13 [15,17,21,25,33,45,71,145] := by decide
    have hh := chain_member 12 629 13 [15,17,21,25,33,45,71,145] hc
      (by decide) (by decide) w.val (by omega) (by omega) (by omega) hm
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hh ⊢
    tauto
/-- Original exhaustive anchor list, with only parity gap endpoint checks. -/
theorem anchor_list_14 : ∀ w : Fin 1042,
    14 ≤ w.val → (w.val < 16 ∨ expected 14 w.val < expected 14 (w.val-2)+14) →
    w.val ∈ [14,15,16,17,18,20,21,22,23,26,27,30,31,36,37,45,46,57,58,78,79,120,121,246,247] := by
  intro w hw h
  have hm : Anchor 14 w.val := ⟨hw,h⟩
  have hb := w.isLt
  by_cases hp : w.val%2=0
  · have hc : Chain 14 1040 14 [16,18,20,22,26,30,36,46,58,78,120,246] := by decide
    have hh := chain_member 14 1040 14 [16,18,20,22,26,30,36,46,58,78,120,246] hc
      (by decide) (by decide) w.val (by omega) (by omega) (by omega) hm
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hh ⊢
    tauto
  · have hc : Chain 14 1041 15 [17,21,23,27,31,37,45,57,79,121,247] := by decide
    have hh := chain_member 14 1041 15 [17,21,23,27,31,37,45,57,79,121,247] hc
      (by decide) (by decide) w.val (by omega) (by omega) (by omega) hm
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hh ⊢
    tauto
/-- Original exhaustive anchor list, with only parity gap endpoint checks. -/
theorem anchor_list_16 : ∀ w : Fin 1606,
    16 ≤ w.val → (w.val < 18 ∨ expected 16 w.val < expected 16 (w.val-2)+16) →
    w.val ∈ [16,17,18,19,20,21,22,24,25,26,27,29,30,33,34,37,38,42,43,49,50,59,60,72,73,91,92,124,125,189,190,385,386] := by
  intro w hw h
  have hm : Anchor 16 w.val := ⟨hw,h⟩
  have hb := w.isLt
  by_cases hp : w.val%2=0
  · have hc : Chain 16 1604 16 [18,20,22,24,26,30,34,38,42,50,60,72,92,124,190,386] := by decide
    have hh := chain_member 16 1604 16 [18,20,22,24,26,30,34,38,42,50,60,72,92,124,190,386] hc
      (by decide) (by decide) w.val (by omega) (by omega) (by omega) hm
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hh ⊢
    tauto
  · have hc : Chain 16 1605 17 [19,21,25,27,29,33,37,43,49,59,73,91,125,189,385] := by decide
    have hh := chain_member 16 1605 17 [19,21,25,27,29,33,37,43,49,59,73,91,125,189,385] hc
      (by decide) (by decide) w.val (by omega) (by omega) (by omega) hm
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hh ⊢
    tauto
/-- Original exhaustive anchor list, with only parity gap endpoint checks. -/
theorem anchor_list_18 : ∀ w : Fin 2346,
    18 ≤ w.val → (w.val < 20 ∨ expected 18 w.val < expected 18 (w.val-2)+18) →
    w.val ∈ [18,19,20,21,22,23,24,25,26,27,28,29,31,32,34,35,37,38,40,41,45,46,50,51,56,57,64,65,75,76,88,89,108,109,136,137,184,185,280,281,568,569] := by
  intro w hw h
  have hm : Anchor 18 w.val := ⟨hw,h⟩
  have hb := w.isLt
  by_cases hp : w.val%2=0
  · have hc : Chain 18 2344 18 [20,22,24,26,28,32,34,38,40,46,50,56,64,76,88,108,136,184,280,568] := by decide
    have hh := chain_member 18 2344 18 [20,22,24,26,28,32,34,38,40,46,50,56,64,76,88,108,136,184,280,568] hc
      (by decide) (by decide) w.val (by omega) (by omega) (by omega) hm
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hh ⊢
    tauto
  · have hc : Chain 18 2345 19 [21,23,25,27,29,31,35,37,41,45,51,57,65,75,89,109,137,185,281,569] := by decide
    have hh := chain_member 18 2345 19 [21,23,25,27,29,31,35,37,41,45,51,57,65,75,89,109,137,185,281,569] hc
      (by decide) (by decide) w.val (by omega) (by omega) (by omega) hm
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hh ⊢
    tauto
/-- Original exhaustive anchor list, with only parity gap endpoint checks. -/
theorem anchor_list_20 : ∀ w : Fin 3286,
    20 ≤ w.val → (w.val < 22 ∨ expected 20 w.val < expected 20 (w.val-2)+20) →
    w.val ∈ [20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,39,40,42,43,45,46,49,50,54,55,59,60,65,66,72,73,81,82,93,94,107,108,126,127,153,154,194,195,261,262,396,397,801,802] := by
  intro w hw h
  have hm : Anchor 20 w.val := ⟨hw,h⟩
  have hb := w.isLt
  by_cases hp : w.val%2=0
  · have hc : Chain 20 3284 20 [22,24,26,28,30,32,34,36,40,42,46,50,54,60,66,72,82,94,108,126,154,194,262,396,802] := by decide
    have hh := chain_member 20 3284 20 [22,24,26,28,30,32,34,36,40,42,46,50,54,60,66,72,82,94,108,126,154,194,262,396,802] hc
      (by decide) (by decide) w.val (by omega) (by omega) (by omega) hm
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hh ⊢
    tauto
  · have hc : Chain 20 3285 21 [23,25,27,29,31,33,35,37,39,43,45,49,55,59,65,73,81,93,107,127,153,195,261,397,801] := by decide
    have hh := chain_member 20 3285 21 [23,25,27,29,31,33,35,37,39,43,45,49,55,59,65,73,81,93,107,127,153,195,261,397,801] hc
      (by decide) (by decide) w.val (by omega) (by omega) (by omega) hm
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hh ⊢
    tauto
end ResearchVerification.Friedland.SquareH2.AnchorGapCertificate

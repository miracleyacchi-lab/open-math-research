import Mathlib

/-! Uncompiled auxiliary arithmetic for the fixed-cutoff packing certificate.
No official H2 declaration, forest coverage theorem, or density theorem is asserted here. -/
namespace E1052Packing

 theorem sum_nonneg_aux (l : List ℚ) (h : ∀ x ∈ l, 0 ≤ x) : 0 ≤ l.sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hx : 0 ≤ x := h x (by simp)
    have hs : ∀ y ∈ xs, 0 ≤ y := by
      intro y hy
      exact h y (by simp [hy])
    simpa only [List.sum_cons] using add_nonneg hx (ih hs)

 theorem tail_product_lower (l : List ℚ) (h : ∀ x ∈ l, 0 ≤ x ∧ x ≤ 1) :
    1 - l.sum ≤ (l.map (fun x => 1 - x)).prod := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have hxs : ∀ y ∈ xs, 0 ≤ y ∧ y ≤ 1 := by
      intro y hy
      exact h y (by simp [hy])
    have hs : 0 ≤ xs.sum := sum_nonneg_aux xs (fun y hy => (hxs y hy).1)
    have hm := mul_le_mul_of_nonneg_left (ih hxs) (sub_nonneg.mpr hx.2)
    simp only [List.sum_cons, List.map_cons, List.prod_cons]
    nlinarith [mul_nonneg hx.1 hs]

 theorem split_charge_floor (x y u v : ℕ)
    (hx : (2 : ℕ)^u ≤ 5^x) (hy : (2 : ℕ)^v ≤ 5^y)
    (hprod : (5 : ℕ)^x * 5^y < 2 * (2^u * 2^v)) :
    (2 : ℕ)^(u+v) ≤ 5^(x+y) ∧ (5 : ℕ)^(x+y) < 2^(u+v+1) := by
  constructor
  · calc
      (2 : ℕ)^(u+v) = 2^u * 2^v := by rw [pow_add]
      _ ≤ 5^x * 5^y := Nat.mul_le_mul hx hy
      _ = 5^(x+y) := by rw [pow_add]
  · calc
      (5 : ℕ)^(x+y) = 5^x * 5^y := by rw [pow_add]
      _ < 2 * (2^u * 2^v) := hprod
      _ = 2^(u+v+1) := by
        rw [pow_add (2 : ℕ) (u+v) 1, pow_add (2 : ℕ) u v]
        simp [Nat.mul_comm]

 theorem smooth_tail_split (G : ℚ) : 1 - 2*G ≤ (1-G)^2 := by
  nlinarith [sq_nonneg G]

 theorem bounded_source_correction (f lo hi c d eps : ℚ)
    (hf : 0 < f) (hd : 0 < d) (he : 0 ≤ eps)
    (hlo : f * (1+eps) < lo) (hhi : hi < c * (1-eps))
    (hpos : 0 ≤ c) (hdl : 1-eps ≤ d) (hdu : d ≤ 1+eps)
    (r : ℚ) (hr1 : lo ≤ r) (hr2 : r ≤ hi) : f < r/d ∧ r/d < c := by
  constructor
  · apply (lt_div_iff₀ hd).2
    have h := mul_le_mul_of_nonneg_left hdu hf.le
    linarith
  · apply (div_lt_iff₀ hd).2
    have h := mul_le_mul_of_nonneg_left hdl hpos
    linarith


-- Numerical caps only: the DP coverage proof remains external.
theorem missing_103_cap_check : ((9531258486755509107205033882288120907774781449479344687424600124359130859375 : ℚ) / 4792894935623814086742759401950290771769442636713986073091641886142699143168) < ((11641532182693481445312500000000 : ℚ) / 5843503458891063928604125976691) := by norm_num
theorem missing_127_cap_check : ((46533667700502912765556127827599760321126725006612204015254974365234375 : ℚ) / 23371000632009319702364426407533402667659775055622243927421103718268928) < ((11641532182693481445312500000000 : ℚ) / 5843503458891063928604125976691) := by norm_num
theorem missing_13_cap_check : ((9531258486755509107205033882288120907774781449479344687424600124359130859375 : ℚ) / 5111229432611462429406939788170548322728019502971490622766360490540577849344) < ((727595761418342590332031250000 : ℚ) / 386535248253494501113891601571) := by norm_num
theorem missing_157_cap_check : ((9531258486755509107205033882288120907774781449479344687424600124359130859375 : ℚ) / 4785623720219666314760342021061903859216171976490152799047173187395548872704) < ((11641532182693481445312500000000 : ℚ) / 5843503458891063928604125976691) := by norm_num
theorem missing_19_cap_check : ((9306733540100582553111225565519952064225345001322440803050994873046875 : ℚ) / 5084614767257084167333912961563553537183265253573625832169906735415296) < ((727595761418342590332031250000 : ℚ) / 386535248253494501113891601571) := by norm_num
theorem missing_199_cap_check : ((9306733540100582553111225565519952064225345001322440803050994873046875 : ℚ) / 4670336542891888377899086549281551025100711562520433457431982349746176) < ((23283064365386962890625000000000 : ℚ) / 11664269550237804651260375976819) := by norm_num
theorem missing_31_cap_check : ((46533667700502912765556127827599760321126725006612204015254974365234375 : ℚ) / 24366889867278224895554819359492162510259508770385898433004814370603008) < ((1455191522836685180664062500000 : ℚ) / 750333128962665796279907226579) := by norm_num
theorem missing_37_cap_check : ((1906251697351101821441006776457624181554956289895868937484920024871826171875 : ℚ) / 982184865361516434435557298959308509670616982502310154748596544266701897728) < ((582076609134674072265625000000 : ℚ) / 295585778076201677322387695319) := by norm_num
theorem missing_61_cap_check : ((1906251697351101821441006776457624181554956289895868937484920024871826171875 : ℚ) / 964149098268464802667313092416385886205948243026629229197134495016019820544) < ((5820766091346740722656250000000 : ℚ) / 2933120413217693567276000976627) := by norm_num
theorem missing_7_cap_check : ((232668338502514563827780639137998801605633625033061020076274871826171875 : ℚ) / 144173232331362474032690392309899253151529377834014741700506614310633472) < ((363797880709171295166015625000 : ℚ) / 204636307898908853530883789067) := by norm_num
theorem missing_73_cap_check : ((9531258486755509107205033882288120907774781449479344687424600124359130859375 : ℚ) / 4809313385298716602177785578172656494466014539684135435112899305132970213376) < ((5820766091346740722656250000000 : ℚ) / 2933120413217693567276000976627) := by norm_num
theorem missing_79_cap_check : ((46533667700502912765556127827599760321126725006612204015254974365234375 : ℚ) / 23702471076450522598662443641839210016721669587973258573615050654744576) < ((582076609134674072265625000000 : ℚ) / 295585778076201677322387695319) := by norm_num
theorem three_relaxed_window : ((7737125245533626718119526400000000000000000000000 : ℚ) / 3874057446712185329712192929420216579226696353409) < (2 : ℚ) ∧ (2 : ℚ) < ((9306733540100582553111225565519952064225345001322440803050994873046875 : ℚ) / 4647383109042514505451433133944899470300504350250993751508562992955392) := by norm_num
theorem three_graph_exceeds_two : (2 : ℚ) < ((24758800785707605497982484480000000000000000000000000 : ℚ) / 12363802663726306883472690719193729748845014923175739) := by norm_num
theorem three_313_relaxed_window : ((967140655691703339764940800000000000000000000000 : ℚ) / 484450651546509791530130398285468553455036339839) < (2 : ℚ) ∧ (2 : ℚ) < ((1135937207384423599793875938669590145761667887382209300994873046875 : ℚ) / 567534159450185964423277446331883588991670098080959506491499347968) := by norm_num
theorem three_313_graph_exceeds_two : (2 : ℚ) < ((3094850098213450687247810560000000000000000000000000 : ℚ) / 1546092782159941691780644105116914666955049808611269) := by norm_num

end E1052Packing

#print axioms E1052Packing.sum_nonneg_aux
#print axioms E1052Packing.tail_product_lower
#print axioms E1052Packing.split_charge_floor
#print axioms E1052Packing.smooth_tail_split
#print axioms E1052Packing.bounded_source_correction
#print axioms E1052Packing.missing_103_cap_check
#print axioms E1052Packing.missing_127_cap_check
#print axioms E1052Packing.missing_13_cap_check
#print axioms E1052Packing.missing_157_cap_check
#print axioms E1052Packing.missing_19_cap_check
#print axioms E1052Packing.missing_199_cap_check
#print axioms E1052Packing.missing_31_cap_check
#print axioms E1052Packing.missing_37_cap_check
#print axioms E1052Packing.missing_61_cap_check
#print axioms E1052Packing.missing_7_cap_check
#print axioms E1052Packing.missing_73_cap_check
#print axioms E1052Packing.missing_79_cap_check
#print axioms E1052Packing.three_relaxed_window
#print axioms E1052Packing.three_graph_exceeds_two
#print axioms E1052Packing.three_313_relaxed_window
#print axioms E1052Packing.three_313_graph_exceeds_two

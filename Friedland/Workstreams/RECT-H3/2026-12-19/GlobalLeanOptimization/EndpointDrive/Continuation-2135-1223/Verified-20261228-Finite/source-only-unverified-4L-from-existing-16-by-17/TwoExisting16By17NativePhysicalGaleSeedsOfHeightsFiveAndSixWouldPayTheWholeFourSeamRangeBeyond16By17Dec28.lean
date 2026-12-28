import IteratedAxisGrowthOfTheActualOriginalGaleBlocksGivesANativeFullGridForAllGenuineRepeatCountsDec27
import H3Forward16_17_37_148_5_20
import H3Forward16_17_37_148_6_24
namespace FACombo.Genuine16By17TargetsDec28
open RectangularH3
open scoped Nat
theorem all_heights_from_twenty_are_five_and_six_repeat_populations {c : ℕ} (hc : 20 ≤ c) :
    ∃ u v : ℕ, 5*u+6*v=c := by
  have hm := Nat.mod_lt c (by decide : 0<5)
  have hd := Nat.mod_add_div c 5
  have le : 6*(c%5)≤c := by omega
  have sub : c-6*(c%5)+6*(c%5)=c := by omega
  refine ⟨c/5-c%5,c%5,?_⟩
  omega
theorem physical_fourfold_two_seed_mixture_with_true_padding {a b c r : ℕ}
    (ha : 16≤a) (hb : 17≤b) (cc : 20≤c) (enough : 4*c≤r)
    (lowDef : a*b+8≤r+4*(a+b)) :
    GridSpan a b c r := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le ha
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hb
  have h4 : 16+i-4=12+i := by omega
  have grow : 148+i*(17-4)+j*(16+i-4)≤r := by
    rw [h4]
    norm_num
    nlinarith only [lowDef]
  have p := grow_both_axes_preserving_the_original_raw_gale_quotient
    (d:=3) (h:=5) (by decide) (by decide) (by decide)
    (by first | exact _root_.H3Forward16_17_37_148_5_20.physical | exact FACombo.H3Forward16_17_37_148_5_20.physical | exact _root_.H3Forward16_17_37_148_5_20.checked | exact FACombo.H3Forward16_17_37_148_5_20.checked) i j r (by omega) grow
  have q := grow_both_axes_preserving_the_original_raw_gale_quotient
    (d:=3) (h:=6) (by decide) (by decide) (by decide)
    (by first | exact _root_.H3Forward16_17_37_148_6_24.physical | exact FACombo.H3Forward16_17_37_148_6_24.physical | exact _root_.H3Forward16_17_37_148_6_24.checked | exact FACombo.H3Forward16_17_37_148_6_24.checked) i j r (by omega) grow
  obtain ⟨u,v,huv⟩ := all_heights_from_twenty_are_five_and_six_repeat_populations cc
  let s := r-4*c
  have hs : s≤r := by dsimp[s];omega
  have wn : u*20+v*24+s=r := by dsimp[s];omega
  have wk : u*15+v*18+s+c=r := by dsimp[s];omega
  apply mix (T:=(Fin u ⊕ Fin v) ⊕ Unit)
    (Sum.elim (Sum.elim (fun _ => 20) (fun _ => 24)) (fun _ => s))
    (Sum.elim (Sum.elim (fun _ => 15) (fun _ => 18)) (fun _ => s))
  · simpa [Fintype.sum_sum_type,Nat.mul_comm,Nat.add_assoc] using wn
  · simpa [Fintype.sum_sum_type,Nat.mul_comm,Nat.add_assoc] using wk
  · rintro ((x|y)|z)
    · exact p
    · exact q
    · exact pad hs
theorem exact_four_seams_on_every_actual_width_and_height_pays_the_original_expected_rank
    {a b c : ℕ} (ha : 16≤a) (hb : 17≤b) (hc : 20≤c)
    (hE : deficit a b c = 4*L a b) : GridSpan a b c (expected a b c) := by
  let r := expected a b c
  let l := L a b
  have lp : 0<l := by dsimp[l,L];omega
  have la : l+2=a+b := by dsimp[l,L];omega
  have ed : a*b-r=4*l := hE
  have cost : a*b = r+4*l := by omega
  have nd : a+b+c-2=l+c := by omega
  have np : 0<l+c := by omega
  have volume : a*b*c≤(l+c)*r := by
    dsimp only[r]
    unfold expected
    rw[nd]
    exact (ceilDiv_le_iff_le_mul np).mp (le_refl _)
  have cr : 4*c≤r := by
    apply (Nat.mul_le_mul_left lp).mp
    have h := congrArg (fun x : ℕ => x*c) cost
    change a*b*c=(r+4*l)*c at h
    nlinarith only [volume,h]
  apply physical_fourfold_two_seed_mixture_with_true_padding ha hb hc cr
  omega
end FACombo.Genuine16By17TargetsDec28


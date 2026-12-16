import Early39Critical
import Early39Sides

/-!
Full or truncated periods with the exact one-seam exchange toll.
Neither equal group sizes at truncation nor divisibility is required.
The assembly includes the true last partial period at the target rank.
-/
namespace RectangularH3.AxisGraph.Many
open Split
variable {a b c R d s h u q : ℕ}

theorem toll_pos (n : ℕ) : 0<toll n := Nat.choose_pos (by omega : n/2≤n)

theorem toll_mono {i j : ℕ} (h : i≤j) : toll i≤toll j :=
  (Nat.choose_le_choose (i/2) h).trans (Nat.choose_le_middle _ _)

theorem seam_block (ha : 4≤a) (hb : a≤b) (hd : 3≤d)
    (hs : 2≤s) (hsd : s≤d) (hq : 3≤q) (hqs : s≤q+1) (huq : u≤q)
    (hl : L a b=d*q+s) (hR : a*b=R+(L a b+d))
    (hu : 0<u) (hle : u≤s) (hdeal : d*u≤h*s)
    (hsize : h*(q+1)+u+toll (h*s-(u-1)*d) ≤ R+1) :
    Block a b R (h*(q+1)+u) h := by
  obtain ⟨e,x,hx,hpos⟩ := straight (by omega : 0<s) hsd hdeal
  obtain ⟨π,M,hm,g,hg⟩ := overlap_by_incidence ha hb hd hs hq hqs huq hl hR hu hle e x hx
  have hsup := cuttable (by omega : 0<s) (by omega : 0<d) x hpos M hm
  have he : L a b+d=Fintype.card (Fin (q+1))*d+s := by rw [Fintype.card_fin,hl];ring
  simpa only [Fintype.card_fin] using block_side ha hb hR he π.injective hg hsup
    (by simpa only [Fintype.card_fin] using hsize)

/-- Keep the actual full and nonzero tail blocks as inputs; this
    isolates simultaneous critical assembly from the local fee bound. -/
theorem strict_blocks (hs : Strict a b c) (hE : deficit a b c=L a b+d)
    (hd : 3≤d) (hq : 2≤q) (hl : L a b=d*q+s) (hh : 0<h) (heq : h*s/d=u)
    (hnR : h*(q+1)+u≤expected a b c)
    (full : Block a b (expected a b c) (h*(q+1)+u) h)
    (spare : let j := (expected a b c-c)%h
             let v := j*s/d
             0<v → Block a b (expected a b c) (j*(q+1)+v) j)
    (hcap : let D := expected a b c-c
            expected a b c≤D/h*(h*(q+1)+u)+D%h*(q+1)+(D%h*s)/d) :
    GridSpan a b c (expected a b c) := by
  let R := expected a b c
  let D := R-c
  let j := D%h
  let v := j*s/d
  let n := h*(q+1)+u
  change n≤R at hnR
  have ha := hs.first
  have hb := hs.ordered₁
  have hc := (budget hs (by omega : 0<d) hE).1
  have hR : a*b=R+(L a b+d) := by unfold deficit at hE;unfold R;omega
  have hL : L a b+d=(q+1)*d+s := by rw [hl];ring
  change R≤D/h*n+j*(q+1)+v at hcap
  have hje : D/h*h+j = D := by rw [Nat.mul_comm,add_comm]; exact Nat.mod_add_div _ _
  have hjh : j ≤ h := (Nat.mod_lt _ hh).le
  have hv : v ≤ u := by
    calc
      _ ≤ h*s/d := Nat.div_le_div_right (Nat.mul_le_mul_right s hjh)
      _ = _ := heq
  have htail : j*(q+1)+v ≤ n := Nat.add_le_add (Nat.mul_le_mul_right _ hjh) hv
  apply grid_of_complex
  by_cases h0 : v=0
  · let T := Fin (D/h) ⊕ Fin j
    let N : T → ℕ := Sum.elim (fun _ => n) (fun _ => q+1)
    let H : T → ℕ := Sum.elim (fun _ => h) (fun _ => 1)
    have hqL : d*q ≤ L a b := by rw [Nat.add_mul,one_mul,Nat.mul_comm q d] at hL;omega
    have hqb := (widths ha hb hd (by omega : 2≤q) hqL).1
    have hbc := hs.ordered₂
    apply assemble N H
    · rintro (i|i) <;> simp only [N,Sum.elim_inl,Sum.elim_inr] <;> omega
    · simp only [H,T,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Finset.sum_const,
        Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one]
      rw [hje]
      exact (Nat.add_sub_of_le hc).le
    · simp only [N,T,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Finset.sum_const,
        Finset.card_univ,Fintype.card_fin,smul_eq_mul]
      omega
    · rintro (i|i)
      · exact full
      · exact single_block ha hb hd hR (by omega : 2≤q) hqL
  · have tail := spare (Nat.pos_of_ne_zero h0)
    let T := Option (Fin (D/h))
    let N (t : T) := t.elim (j*(q+1)+v) (fun _ => n)
    let H (t : T) := t.elim j (fun _ => h)
    apply assemble N H
    · rintro (_|i) <;> simp only [N,Option.elim] <;> omega
    · simp only [H,T,Fintype.sum_option,Option.elim,Finset.sum_const,
        Finset.card_univ,Fintype.card_fin,smul_eq_mul]
      rw [add_comm j,hje]
      exact (Nat.add_sub_of_le hc).le
    · simp only [N,T,Fintype.sum_option,Option.elim,Finset.sum_const,
        Finset.card_univ,Fintype.card_fin,smul_eq_mul]
      omega
    · rintro (_|i)
      · exact tail
      · exact full


theorem exact_fit (hs : Strict a b c) (hE : deficit a b c=L a b+d)
    (hd' : 0<d) (hl : L a b=d*q+s) (hh : 0<h) (heq : h*s=d*u) :
    let D := expected a b c-c
    expected a b c≤D/h*(h*(q+1)+u)+D%h*(q+1)+(D%h*s)/d := by
    let R := expected a b c
    let D := R-c
    let j := D%h
    have hb' := (budget hs hd' hE).2
    have hfit : R*h ≤ D*((q+1)*h+u) := by
      have h1 : R*d ≤ D*(L a b+d) := by
        unfold D
        rw [Nat.sub_mul,Nat.mul_add R,Nat.mul_comm c]
        change (L a b+d)*c ≤ R*L a b at hb'
        omega
      apply Nat.le_of_mul_le_mul_left _ hd'
      calc
        _ = R*d*h := by ring
        _ ≤ D*(L a b+d)*h := Nat.mul_le_mul_right h h1
        _ = D*((q+1)*d*h+h*s) := by rw [hl];ring
        _ = _ := by rw [heq];ring
    have hc := rational_cost hh hfit
    rw [Nat.mul_comm (q+1) h] at hc
    have jv : j*s/d=j*u/h := by
      calc
        _ = h*(j*s)/(h*d) := (Nat.mul_div_mul_left _ _ hh).symm
        _ = d*(j*u)/(d*h) := by
          rw [show h*(j*s)=j*(h*s) by ring,heq]
          congr 1 <;> ring
        _ = _ := Nat.mul_div_mul_left _ _ hd'
    change R≤D/h*(h*(q+1)+u)+j*(q+1)+j*s/d
    rw [jv]
    exact hc

theorem strict_boundary (hs : Strict a b c) (hE : deficit a b c=L a b+d)
    (hd : 3≤d) (htwo : 2≤s) (hsd : s≤d) (hq : 3≤q) (hqs : s≤q+1)
    (huq : u≤q) (hl : L a b=d*q+s)
    (hh : 0<h) (hu : 0<u) (hle : u≤s) (heq : h*s/d=u)
    (hsize : h*(q+1)+u+toll (h*s-(u-1)*d) ≤ expected a b c+1)
    (htop : let j := (expected a b c-c)%h
            let v := j*s/d
            0<v → j*(q+1)+v+toll (j*s-(v-1)*d) ≤ expected a b c+1)
    (hcap : let D := expected a b c-c
            expected a b c≤D/h*(h*(q+1)+u)+D%h*(q+1)+(D%h*s)/d) :
    GridSpan a b c (expected a b c) := by
  have ha := hs.first
  have hb := hs.ordered₁
  have hR : a*b=expected a b c+(L a b+d) := by unfold deficit at hE;omega
  have hdeal : d*u≤h*s := by rw [← heq];exact Nat.mul_div_le _ _
  have full := seam_block ha hb hd htwo hsd hq hqs huq hl hR hu hle hdeal hsize
  have hhpos := toll_pos (h*s-(u-1)*d)
  refine strict_blocks hs hE hd (by omega : 2≤q) hl hh heq (by omega) full ?_ hcap
  dsimp
  intro hv
  let j := (expected a b c-c)%h
  have hj : j≤h := (Nat.mod_lt _ hh).le
  have hw : j*s/d≤u :=
    (Nat.div_le_div_right (Nat.mul_le_mul_right s hj)).trans heq.le
  exact seam_block ha hb hd htwo hsd hq hqs (hw.trans huq) hl hR hv
    (hw.trans hle) (Nat.mul_div_le _ _) (htop hv)

theorem exact_boundary (hs : Strict a b c) (hE : deficit a b c=L a b+d)
    (hd : 3≤d) (htwo : 2≤s) (hsd : s≤d) (hq : 3≤q) (hqs : s≤q+1)
    (huq : u≤q) (hl : L a b=d*q+s)
    (hh : 0<h) (hu : 0<u) (hle : u≤s) (heq : h*s=d*u)
    (hsize : h*(q+1)+u+toll d ≤ expected a b c+1)
    (htop : let j := (expected a b c-c)%h
            let v := j*s/d
            0<v → j*(q+1)+v+toll (j*s-(v-1)*d) ≤ expected a b c+1) :
    GridSpan a b c (expected a b c) := by
  have hd' : 0<d := by omega
  have hv : h*s/d=u := by rw [heq,Nat.mul_div_cancel_left u hd']
  apply strict_boundary hs hE hd htwo hsd hq hqs huq hl hh hu hle hv _ htop
  · exact exact_fit hs hE hd' hl hh heq
  · have hw : h*s-(u-1)*d=d := by
      rw [heq,Nat.sub_mul,one_mul,Nat.mul_comm d]
      have hge : d≤u*d := by simpa using Nat.mul_le_mul_right d hu
      omega
    rw [hw]
    exact hsize

#print axioms strict_blocks
#print axioms exact_fit
#print axioms seam_block
#print axioms strict_boundary
#print axioms exact_boundary
end RectangularH3.AxisGraph.Many

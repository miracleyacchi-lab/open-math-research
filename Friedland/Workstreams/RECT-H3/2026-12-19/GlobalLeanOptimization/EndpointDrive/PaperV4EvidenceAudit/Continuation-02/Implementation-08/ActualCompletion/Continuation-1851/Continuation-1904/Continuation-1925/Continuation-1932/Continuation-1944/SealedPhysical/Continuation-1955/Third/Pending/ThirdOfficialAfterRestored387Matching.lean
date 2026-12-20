import ThirdOfficialAfterRestored387Ends
import SliceOpen
import PacketTarget
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Tactic.ByContra
import Lean.Elab.Tactic.Omega

namespace RectangularH3.Boundary
open MvPolynomial

abbrev MatchSliceCol104 (a b r t : ℕ) := SliceCol a b r t ⊕ (Fin t × Fin t)

variable {a b r t : ℕ}

noncomputable def matchSliceMatrix104 (own donor : Fin t ↪ Fin r) :
    Matrix (Fin a × Fin b) (MatchSliceCol104 a b r t) (MvPolynomial (PairVar a b r) ℂ) :=
  fun (i,j) k => match k with
    | .inl u => sliceMatrix a b own (i,j) u
    | .inr (p,q) => X (donor p, .inl i) * X (donor q, .inr j)

/-- A receiving slice gets the complete matched donor rectangle and the
original radial columns; a coordinate specialization covers the exact complement. -/
theorem one_matching_slice104 (own donor : Fin t ↪ Fin r)
    (hdisj : ∀ i j, own i ≠ donor j) (ha : 2*t≤a) (hb : 2*t≤b)
    (hN : (a-t)*(b-t)-t*t ≤ r-2*t) :
    ∃ x : PairVar a b r → ℂ,
      Function.Surjective ((matchSliceMatrix104 own donor).map (eval x)).mulVec := by
  classical
  let ia : Fin t ↪ Fin a := Fin.castLEEmb (by omega)
  let ib : Fin t ↪ Fin b := Fin.castLEEmb (by omega)
  let U : Set (Fin a) := (Set.range ia)ᶜ
  let V : Set (Fin b) := (Set.range ib)ᶜ
  let ja : Fin t ↪ U := ⟨fun p => ⟨⟨t+p.val,by omega⟩,by
    rintro ⟨q,hq⟩
    have hp := congrArg Fin.val hq
    change q.val=t+p.val at hp
    omega⟩,fun p q h => Fin.ext (by
      have hh := congrArg (fun v : U => v.val.val) h
      change t+p.val=t+q.val at hh
      omega)⟩
  let jb : Fin t ↪ V := ⟨fun p => ⟨⟨t+p.val,by omega⟩,by
    rintro ⟨q,hq⟩
    have hp := congrArg Fin.val hq
    change q.val=t+p.val at hp
    omega⟩,fun p q h => Fin.ext (by
      have hh := congrArg (fun v : V => v.val.val) h
      change t+p.val=t+q.val at hh
      omega)⟩
  let cross : Fin t × Fin t ↪ U × V := ja.prodMap jb
  let Z : Set (U × V) := (Set.range cross)ᶜ
  let mark : Fin t ⊕ Fin t ↪ Fin r := ⟨Sum.elim own donor,by
    intro x y h
    cases x with
    | inl x =>
      cases y with
      | inl y => exact congrArg Sum.inl (own.injective h)
      | inr y => exact (hdisj x y h).elim
    | inr x =>
      cases y with
      | inl y => exact (hdisj y x h.symm).elim
      | inr y => exact congrArg Sum.inr (donor.injective h)⟩
  let W : Set (Fin r) := (Set.range mark)ᶜ
  have hcard : Fintype.card Z ≤ Fintype.card W := by
    simpa only [Z,W,U,V,Fintype.card_prod,Fintype.card_sum,Fintype.card_compl_set,
      Fintype.card_range,Fintype.card_fin, two_mul] using hN
  obtain ⟨e⟩ : Nonempty (Z ↪ W) := Function.Embedding.nonempty_of_card_le hcard
  let normal : Z ↪ Fin r := e.trans (Function.Embedding.subtype (· ∈ W))
  have hfree (s : Z) : normal s ∉ Set.range mark := (e s).property
  let δ (u : Fin a) (v : Fin b) (p : Fin a ⊕ Fin b) : ℂ :=
    p.elim (fun i => if i=u then 1 else 0) (fun j => if j=v then 1 else 0)
  let base : Fin r → (Fin a ⊕ Fin b) → ℂ := Function.extend normal
    (fun s => δ s.val.1.val s.val.2.val) (fun _ _ => 0)
  let z : Fin r → (Fin a ⊕ Fin b) → ℂ := Function.extend mark
    (Sum.elim (fun d => δ (ia d) (ib d)) (fun d => δ (ja d).val (jb d).val)) base
  have ho (d : Fin t) : z (own d)=δ (ia d) (ib d) := by
    exact mark.injective.extend_apply _ _ (.inl d)
  have hd (d : Fin t) : z (donor d)=δ (ja d).val (jb d).val := by
    exact mark.injective.extend_apply _ _ (.inr d)
  have hn (s : Z) : z (normal s)=δ s.val.1.val s.val.2.val := by
    unfold z
    rw [Function.extend_apply' _ _ _ (hfree s)]
    exact normal.injective.extend_apply _ _ _
  let vals : PairVar a b r → ℂ := fun (q,s) => z q s
  refine ⟨vals, surjective_of_coordinate_columns _ ?_⟩
  rintro ⟨u,v⟩
  by_cases hu : u ∈ Set.range ia
  · obtain ⟨d,rfl⟩ := hu
    refine ⟨.inl (.inl (d,.inr v)), ?_⟩
    rintro ⟨i,j⟩
    simp only [Matrix.map_apply,matchSliceMatrix104,sliceMatrix,apply_ite,eval_X,map_zero,vals,ho,δ,
      Sum.elim_inl]
    by_cases hi : i=ia d <;> by_cases hj : j=v <;> simp [hi,hj]
  by_cases hv : v ∈ Set.range ib
  · obtain ⟨d,rfl⟩ := hv
    refine ⟨.inl (.inl (d,.inl u)), ?_⟩
    rintro ⟨i,j⟩
    simp only [Matrix.map_apply,matchSliceMatrix104,sliceMatrix,apply_ite,eval_X,map_zero,vals,ho,δ,
      Sum.elim_inr]
    by_cases hi : i=u <;> by_cases hj : j=ib d <;> simp [hi,hj]
  let p : U × V := (⟨u,hu⟩,⟨v,hv⟩)
  by_cases hp : p ∈ Set.range cross
  · obtain ⟨⟨p₀,p₁⟩,h⟩ := hp
    have h₀ : (ja p₀).val=u := congrArg (fun s : U × V => s.1.val) h
    have h₁ : (jb p₁).val=v := congrArg (fun s : U × V => s.2.val) h
    refine ⟨.inr (p₀,p₁), ?_⟩
    rintro ⟨i,j⟩
    simp only [Matrix.map_apply,matchSliceMatrix104,map_mul,eval_X,vals,hd,δ,
      Sum.elim_inl,Sum.elim_inr,h₀,h₁]
    by_cases hi : i=u <;> by_cases hj : j=v <;> simp [hi,hj]
  let s : Z := ⟨p,hp⟩
  refine ⟨.inl (.inr (normal s)), ?_⟩
  rintro ⟨i,j⟩
  simp only [Matrix.map_apply,matchSliceMatrix104,sliceMatrix,map_mul,eval_X,vals,hn,δ,
    Sum.elim_inl,Sum.elim_inr]
  change (if i=u then (1:ℂ) else 0)*(if j=v then 1 else 0)=_
  by_cases hi : i=u <;> by_cases hj : j=v <;> simp [hi,hj]

theorem shared_matching_slices104 {c : ℕ}
    (own donor : Fin c → (Fin t ↪ Fin r)) (hdisj : ∀ k i j, own k i≠donor k j)
    (ha : 2*t≤a) (hb : 2*t≤b) (hN : (a-t)*(b-t)-t*t≤r-2*t) :
    ∃ x : PairVar a b r → ℂ, ∀ k : Fin c,
      Function.Surjective ((matchSliceMatrix104 (own k) (donor k)).map (eval x)).mulVec := by
  apply Contact.simultaneous_surjective (I := fun _ : Fin c => Fin a × Fin b)
    (J := fun _ : Fin c => MatchSliceCol104 a b r t) (fun k => matchSliceMatrix104 (own k) (donor k))
  exact fun k => one_matching_slice104 (own k) (donor k) (hdisj k) ha hb hN

#print axioms one_matching_slice104
#print axioms shared_matching_slices104
end RectangularH3.Boundary

namespace RectangularH3.Boundary
open scoped BigOperators
open Packet Matrix MvPolynomial

noncomputable section

private def axis104 {c : ℕ} (k : Fin c) : Coords c :=
  fun j => if j=k then 1 else 0

private def liftMatchSlice104 {a b c : ℕ} (k : Fin c) (v : Fin a × Fin b → ℂ) :
    Ambient c a b :=
  fun p => axis104 k p.1 * v (p.2.1,p.2.2)

private theorem liftMatch_box104 {a b c : ℕ} (k : Fin c) (y : Coords a) (z : Coords b) :
    liftMatchSlice104 k (fun p => y p.1*z p.2)=box (axis104 k) y z := rfl

/-- Cyclic matching along the first factor, exact case 2 of the paper's
matching degeneration. The surviving crossed rows are literal divided
differences of two genuine tangent arms in a single common family. -/
theorem rectangular_matching_slices104 {a b c r t : ℕ}
    (hc : 2≤c) (ha : 2*t≤a) (hb : 2*t≤b) (hslots : c*t≤r)
    (hN : (a-t)*(b-t)-t*t≤r-2*t) :
    GridSpan c a b r := by
  classical
  let _ : NeZero c := ⟨by omega⟩
  let π := finRotate c
  have hnf (k : Fin c) : π.symm k ≠ k := by
    intro h
    have hh := congrArg π h
    rw [π.apply_symm_apply] at hh
    have hh' : π k=k+1 := finRotate_apply k
    rw [hh'] at hh
    have hi := congrArg Fin.val hh
    rw [Fin.add_def] at hi
    change k.val=(k.val+1%c)%c at hi
    rw [Nat.mod_eq_of_lt (by omega : 1<c)] at hi
    have hm : k.val+0 ≡ k.val+1 [MOD c] := by
      change (k.val+0)%c=(k.val+1)%c
      simpa only [Nat.add_zero,Nat.mod_eq_of_lt k.isLt] using hi
    have hz := Nat.ModEq.add_left_cancel' k.val hm
    change (0:Nat)%c=1%c at hz
    rw [Nat.zero_mod,Nat.mod_eq_of_lt (by omega : 1<c)] at hz
    exact (by decide : (0:Nat)≠1) hz
  obtain ⟨slot⟩ : Nonempty ((Fin c × Fin t) ↪ Fin r) :=
    Function.Embedding.nonempty_of_card_le (by simpa only [Fintype.card_prod,Fintype.card_fin] using hslots)
  let own (k : Fin c) : Fin t ↪ Fin r :=
    ⟨fun p => slot (k,p),fun _ _ h => congrArg Prod.snd (slot.injective h)⟩
  let donor (k : Fin c) := own (π.symm k)
  have hdisj (k : Fin c) (p q : Fin t) : own k p ≠ donor k q := by
    intro h
    exact hnf k (congrArg Prod.fst (slot.injective h)).symm
  obtain ⟨data,hdata⟩ := shared_matching_slices104 own donor hdisj ha hb hN
  let x : ListOf r c := Function.extend slot (fun u => axis104 u.1) 0
  let V : ListOf r c :=
    Function.extend slot (fun u => (u.2.val : ℂ) • axis104 (π u.1)) 0
  let y : ListOf r a := fun p i => data (p,.inl i)
  let z : ListOf r b := fun p j => data (p,.inr j)
  let S := radial x y z V
  have hx (k : Fin c) (p : Fin t) : x (own k p)=axis104 k :=
    slot.injective.extend_apply _ _ (k,p)
  have hv (k : Fin c) (p : Fin t) :
      V (own k p)=(p.val : ℂ) • axis104 (π k) :=
    slot.injective.extend_apply _ _ (k,p)
  have hcross (k : Fin c) (p q : Fin t) :
      box (axis104 k) (y (donor k p)) (z (donor k q)) ∈ S := by
    by_cases h : p=q
    · subst q
      exact base_le_radial x y z V (first_mem x y z (donor k p) (axis104 k))
    · have hdiff : (p.val : ℂ)-(q.val : ℂ) ≠ 0 :=
        sub_ne_zero.mpr (fun hh => h (Fin.ext (Nat.cast_injective hh)))
      have hrow := crossed_in_radial x y z V (donor k q) (donor k p)
        ((hx (π.symm k) p).trans (hx (π.symm k) q).symm)
      change box (V (own (π.symm k) p)-V (own (π.symm k) q))
        (y (donor k p)) (z (donor k q)) ∈ S at hrow
      rw [hv,hv,π.apply_symm_apply,←sub_smul,box_smul] at hrow
      simpa only [inv_smul_smul₀ hdiff] using S.smul_mem ((p.val:ℂ)-(q.val:ℂ))⁻¹ hrow
  let A (k : Fin c) := (matchSliceMatrix104 (own k) (donor k)).map (eval data)
  have hcol (k : Fin c) (u : MatchSliceCol104 a b r t) :
      liftMatchSlice104 k (fun p => A k p u) ∈ S := by
    rcases u with (⟨d,u|u⟩|p) | ⟨p,q⟩
    · have hm := base_le_radial x y z V (middle_mem x y z (own k d) (axis104 u))
      rw [hx] at hm
      convert hm using 1
      funext p
      simp only [A,matchSliceMatrix104,sliceMatrix,Matrix.map_apply,liftMatchSlice104,
        apply_ite,eval_X,map_zero,box,axis104,z]
      split <;> simp [*]
    · have hm := base_le_radial x y z V (last_mem x y z (own k d) (axis104 u))
      rw [hx] at hm
      convert hm using 1
      funext p
      simp only [A,matchSliceMatrix104,sliceMatrix,Matrix.map_apply,liftMatchSlice104,
        apply_ite,eval_X,map_zero,box,axis104,y]
      split <;> simp [*]
    · simpa only [A,matchSliceMatrix104,sliceMatrix,Matrix.map_apply,map_mul,eval_X,
        ←liftMatch_box104,y,z] using
        base_le_radial x y z V (first_mem x y z p (axis104 k))
    · simpa only [A,matchSliceMatrix104,Matrix.map_apply,map_mul,eval_X,
        ←liftMatch_box104,y,z] using hcross k p q
  have hs (k : Fin c) (v : Fin a × Fin b → ℂ) : liftMatchSlice104 k v ∈ S := by
    obtain ⟨w,rfl⟩ := hdata k v
    have he : liftMatchSlice104 k ((A k).mulVec w) =
        ∑ j, w j • liftMatchSlice104 k (fun p => A k p j) := by
      funext p
      simp only [liftMatchSlice104,Matrix.mulVec_apply_eq_sum,Finset.mul_sum,
        Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [he]
    exact S.sum_mem fun j _ => S.smul_mem _ (hcol _ _)
  have hS : S=⊤ := by
    apply top_unique
    intro T _
    have he : T=∑ k : Fin c, liftMatchSlice104 k (fun p => T (k,p.1,p.2)) := by
      funext p
      simp [liftMatchSlice104,axis104,Finset.sum_apply,ite_mul]
    rw [he]
    exact S.sum_mem fun k _ => hs k _
  obtain ⟨δ,_,hδ⟩ := exists_top hS
  exact grid_of_complex (complex_of_top _ y z hδ)

end

#print axioms rectangular_matching_slices104
end RectangularH3.Boundary

namespace RectangularH3.EarlyTransport46
open scoped BigOperators Nat

/-- Reorder the three axes without changing the official coordinate grid or
the order in which its witness is chosen. -/
theorem grid_rotate_matching104 {a b c r : Nat} (h : GridSpan c a b r) :
    GridSpan a b c r := by
  have hp : c*a*b=a*b*c := by ac_rfl
  dsimp only [GridSpan] at h ⊢
  rw [hp] at h
  obtain ⟨z,x,y,hG⟩ := h
  refine ⟨x,y,z,?_⟩
  intro T
  obtain ⟨w,u,v,hw⟩ := hG fun k i j => T i j k
  refine ⟨u,v,w,?_⟩
  intro i j k
  rw [hw k i j]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- The original linear positive budget buys exactly the meaningful
outside rectangle complement in the coupled matching method. -/
theorem matching_slice_budget104 {a b c r t : Nat} (hc : 2≤c)
    (ha : 2*t≤a) (hb : 2*t≤b) (hslots : c*t≤r) (hlab : 2≤a+b)
    (hr : r≤a*b) (hE : a*b-r≤t*(a+b-2)) :
    (a-t)*(b-t)-t*t≤r-2*t := by
  let A := a-t
  let B := b-t
  let L := a+b-2
  have hA : A+t=a := Nat.sub_add_cancel (by omega)
  have hB : B+t=b := Nat.sub_add_cancel (by omega)
  have hr' : 2*t≤r := (Nat.mul_le_mul_right t hc).trans hslots
  have ht : t*t≤A*B := Nat.mul_le_mul (by omega) (by omega)
  have hsum : A*B+t*L+2*t=a*b+t*t := calc
    _ = A*B+t*(L+2) := by rw [Nat.mul_add t L 2]; ac_rfl
    _ = A*B+t*(a+b) := by rw [show L+2=a+b by dsimp [L]; omega]
    _ = (A+t)*(B+t)+t*t := by rw [←hA,←hB]; ring
    _ = _ := by rw [hA,hB]
  change a*b-r≤t*L at hE
  change A*B-t*t≤r-2*t
  omega

/-- Actual GridSpan on the nonnegative canonical branch in which t owners per
slice fit, with the paper's linear rather than quadratic deficit budget. -/
theorem third_gap_canonical_matching_grid104 {a b t : Nat}
    (ha : 4≤a) (hab : a≤b) (hat : 2*t≤a)
    (hslots : (a+b+1)*t≤expected a b (a+b+1))
    (hE : a*b-expected a b (a+b+1)≤t*(a+b-2)) :
    GridSpan a b (a+b+1) (expected a b (a+b+1)) := by
  let c := a+b+1
  let r := expected a b c
  have hd : 0<a+b+c-2 := by dsimp [c]; omega
  have hr : r≤a*b := by
    dsimp only [r]
    rw [expected,ceilDiv_le_iff_le_mul hd,mul_comm (a+b+c-2)]
    exact Nat.mul_le_mul_left _ (by omega)
  apply grid_rotate_matching104
  have hc : 2≤c := by dsimp [c]; omega
  exact Boundary.rectangular_matching_slices104 hc hat (hat.trans hab) hslots
    (matching_slice_budget104 hc hat (hat.trans hab) hslots (by omega) hr hE)

/-- For the actual third critical rank, the canonical band always has
two disjoint t-wide marks in each of the first two axes. -/
end RectangularH3.EarlyTransport46

namespace RectangularH3.EarlyTransport46
open scoped Nat

theorem matching_residue_generic_next (N L : ℕ) (hL : 6 ≤ L) :
    let c := L+3
    let D := L+c
    let R := (N*c) ⌈/⌉ D
    N-R ≤ (R/c)*L ↔ N%D ≤ 2 ∨ N%D+1 = D := by
  let c := L+3
  let D := L+c
  let q := N/D
  let r := N%D
  let k := (r*c) ⌈/⌉ D
  have hc : 0<c := by dsimp [c]; omega
  have hD : 0<D := by dsimp [D,c]; omega
  have hr : r<D := Nat.mod_lt _ hD
  have hN : N=D*q+r := by rw [Nat.add_comm]; exact (Nat.mod_add_div N D).symm
  have bound (j : ℕ) : k≤j ↔ r*c≤D*j := ceilDiv_le_iff_le_mul hD
  have shift : (N*c) ⌈/⌉ D = c*q+k := by
    apply Nat.le_antisymm
    · apply (ceilDiv_le_iff_le_mul hD).mpr
      have hx := (bound k).mp le_rfl
      calc
        N*c = D*(c*q) + r*c := by rw [hN]; ring
        _ ≤ D*(c*q) + D*k := Nat.add_le_add_left hx _
        _ = D*(c*q+k) := by ring
    · by_contra! h
      let j := (N*c) ⌈/⌉ D
      have hj : N*c≤D*j := (ceilDiv_le_iff_le_mul hD).mp (show (N*c) ⌈/⌉ D ≤ j from le_rfl)
      rw [hN, Nat.add_mul, show (D*q)*c = D*(c*q) by ring] at hj
      have hq : c*q≤j := by
        apply Nat.le_of_mul_le_mul_left _ hD
        omega
      have hk : k ≤ j-c*q := (bound _).mpr (by
        rw [Nat.mul_sub_left_distrib]
        omega)
      change j < c*q+k at h
      omega
  have hcD : c<D := by dsimp [D,c]; omega
  have htwo : D < 2*c := by dsimp [D,c]; omega
  have quot (j : ℕ) (hj : j<c) : (c*q+j)/c=q := by
    apply Nat.le_antisymm
    · apply Nat.le_of_lt_succ
      apply (Nat.div_lt_iff_lt_mul hc).mpr
      have he : q.succ*c=c*q+c := by rw [Nat.succ_eq_add_one]; ring
      omega
    · apply (Nat.le_div_iff_mul_le hc).mpr
      rw [Nat.mul_comm q]
      omega
  have hdecomp : D*q = L*q+c*q := by rw [show D=L+c from rfl, Nat.add_mul]
  change N-((N*c) ⌈/⌉ D) ≤ (((N*c) ⌈/⌉ D)/c)*L ↔ r≤2 ∨ r+1=D
  rw [shift]
  by_cases hsmall : r≤2
  · have hkr : k=r := by
      have h₁ : k≤r := (bound r).mpr (by rw [Nat.mul_comm r c]; exact Nat.mul_le_mul_right r hcD.le)
      have h₂ : r≤k := by
        have hh := (bound k).mp (show k≤k from le_rfl)
        have hh' : r=0 ∨ r=1 ∨ r=2 := by omega
        rcases hh' with h | h | h
        · omega
        · rw [h,one_mul] at hh
          by_contra! hlt
          have hk0 : k=0 := by omega
          rw [hk0, mul_zero] at hh
          omega
        · rw [h] at hh
          by_contra! hlt
          have hu := Nat.mul_le_mul_left D (show k≤1 by omega)
          simp only [mul_one] at hu
          omega
      exact Nat.le_antisymm h₁ h₂
    rw [hkr, quot r (by dsimp [c]; omega)]
    constructor
    · exact fun _ => .inl hsmall
    · intro _
      rw [Nat.mul_comm q L]
      omega
  · by_cases hlast : r+1=D
    · have hkc : k=c := by
        have hup : k≤c := (bound c).mpr (Nat.mul_le_mul_right c hr.le)
        have hlow : c≤k := by
          by_contra! hh
          have hu := Nat.mul_le_mul_left D (show k≤c-1 by omega)
          have hv := (bound k).mp le_rfl
          have hshape : D*(c-1)=D*c-D := by rw [Nat.mul_sub_left_distrib,mul_one]
          have hd_le : D≤D*c := by
            simpa only [mul_one] using Nat.mul_le_mul_left D (show 1≤c by omega)
          have hhx : r*c+c=D*c := by
            calc
              _ = (r+1)*c := by ring
              _ = _ := congrArg (·*c) hlast
          omega
        exact Nat.le_antisymm hup hlow
      rw [hkc, show c*q+c=c*(q+1) by ring, Nat.mul_div_cancel_left _ hc]
      constructor
      · exact fun _ => .inr hlast
      · intro _
        have he : (q+1)*L=q*L+L := by ring
        have he' : c*(q+1)=c*q+c := by ring
        have hcq : q*L=L*q := by ring
        omega
    · have hx : D ≤ r*L := by
        have h3 := Nat.mul_le_mul_right L (show 3≤r by omega)
        dsimp [D,c]
        omega
      have hy : D ≤ (D-r)*c := by
        have h2 := Nat.mul_le_mul_right c (show 2≤D-r by omega)
        omega
      have hkr : k<r := by
        have hh : r*c≤D*(r-1) := by
          have hshape : D*(r-1)=D*r-D := by rw [Nat.mul_sub_left_distrib,mul_one]
          have hsplit : D*r=r*L+r*c := by dsimp [D]; ring
          omega
        have ht := (bound _).mpr hh
        omega
      have hkc : k<c := by
        have hh : r*c≤D*(c-1) := by
          have hshape : D*(c-1)=D*c-D := by rw [Nat.mul_sub_left_distrib,mul_one]
          have hsplit : (D-r)*c=D*c-r*c := Nat.sub_mul ..
          omega
        have ht := (bound _).mpr hh
        omega
      rw [quot k hkc,Nat.mul_comm q L]
      omega

#print axioms matching_residue_generic_next
end RectangularH3.EarlyTransport46

namespace RectangularH3.EarlyTransport46
open scoped Nat

theorem matching_residue_actual_next {a b : ℕ} (ha : 4 ≤ a) (hab : a ≤ b) :
    let c := a+b+1
    let L := a+b-2
    let D := L+c
    a*b-expected a b c ≤ (expected a b c / c)*L ↔
      a*b%D ≤ 2 ∨ a*b%D+1 = D := by
  dsimp
  have hl : 6 ≤ a+b-2 := by omega
  have hc : a+b-2+3=a+b+1 := by omega
  have hd : a+b+(a+b+1)-2=(a+b-2)+(a+b+1) := by omega
  simpa only [expected, hc, hd] using matching_residue_generic_next (a*b) (a+b-2) hl

#print axioms matching_residue_actual_next
end RectangularH3.EarlyTransport46
namespace RectangularH3.EarlyTransport46
open scoped Nat

theorem third_actual_matching_owner_width_next {a b : ℕ} (ha : 4≤a) (hab : a≤b) :
    2 * (expected a b (a+b+1)/(a+b+1)) ≤ a := by
  let c := a+b+1
  let D := a+b+c-2
  let U := (a*c+1)/2
  let R := expected a b c
  let t := R/c
  have hc : 2≤c := by dsimp [c]; omega
  have hD : 0<D := by dsimp [D,c]; omega
  have hDb : 2*b≤D := by dsimp [D,c]; omega
  have hU : a*c≤2*U := by dsimp [U]; omega
  have hU' : 2*U≤a*c+1 := by dsimp [U]; omega
  have hRU : R≤U := by
    change (a*b*c) ⌈/⌉ D≤U
    apply (ceilDiv_le_iff_le_mul hD).mpr
    calc
      a*b*c = (a*c)*b := by ac_rfl
      _ ≤ (2*U)*b := Nat.mul_le_mul_right _ hU
      _ = (2*b)*U := by ac_rfl
      _ ≤ D*U := Nat.mul_le_mul_right _ hDb
  have ht : c*t≤R := Nat.mul_div_le _ _
  change 2*t≤a
  by_contra! hu
  have hv : (a+1)*c ≤ (2*t)*c :=
    Nat.mul_le_mul_right _ (by omega)
  rw [Nat.add_mul,Nat.one_mul,show (2*t)*c=2*(c*t) by ac_rfl] at hv
  omega

theorem third_actual_matching_residue_grid_next {a b : ℕ} (ha : 4 ≤ a) (hab : a ≤ b)
    (h : a*b % ((a+b-2)+(a+b+1)) ≤ 2 ∨
      a*b % ((a+b-2)+(a+b+1))+1 = (a+b-2)+(a+b+1)) :
    GridSpan a b (a+b+1) (expected a b (a+b+1)) :=
  third_gap_canonical_matching_grid104 ha hab (third_actual_matching_owner_width_next ha hab)
    (Nat.mul_div_le _ _) ((matching_residue_actual_next ha hab).mpr h)
end RectangularH3.EarlyTransport46

namespace RectangularH3.Backwards107
open EarlyTransport46
def thirdMatchingResidueHitNext : Scope :=
  fun a b c => c = a+b+1 ∧
    (a*b % ((a+b-2)+(a+b+1)) ≤ 2 ∨
      a*b % ((a+b-2)+(a+b+1))+1 = (a+b-2)+(a+b+1))
theorem thirdMatchingResidueValid_next : Valid thirdMatchingResidueHitNext := by
  rintro a b c hs ⟨rfl,hr⟩
  exact third_actual_matching_residue_grid_next hs.first hs.ordered₁ hr
theorem official_after_finite_negative_387_and_matching_ends_next :
    H3Exact ↔ Ends (afterHit (afterHit full finiteNegative387HitNext) thirdMatchingResidueHitNext) :=
  official_after_finite_negative_387_ends_next.trans
    ((all_iff_ends.symm.trans (afterHit_iff thirdMatchingResidueValid_next)).trans all_iff_ends)

theorem remaining_third_matching_residue_next {P : Scope} {a b : ℕ}
    (h : afterHit P thirdMatchingResidueHitNext a b (a+b+1)) :
    3 ≤ a*b % ((a+b-2)+(a+b+1)) ∧
      a*b % ((a+b-2)+(a+b+1))+2 ≤ (a+b-2)+(a+b+1) := by
  let D := (a+b-2)+(a+b+1)
  let r := a*b % D
  have hd : 0 < D := by dsimp [D]; omega
  have hr := Nat.mod_lt (a*b) hd
  have hnot : ¬(r≤2 ∨ r+1=D) := fun hm => h.2.2 ⟨rfl,hm⟩
  change 3 ≤ r ∧ r+2 ≤ D
  omega
end RectangularH3.Backwards107

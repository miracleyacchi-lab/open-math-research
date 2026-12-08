#!/usr/bin/env python3
"""Generate and assemble NEW Friedland H1 official-layout candidates outside Git.
Numerical certificates are checked against the literal derivatives. Generation
and assembly use no Lean or GitHub execution. The optional diagnostic command
uses a pinned local Lean environment; no mode creates an upstream PR.
Generated candidates must not be represented as officially accepted.
"""
import argparse,hashlib,json,re,subprocess,sys,shutil,tempfile,zipfile
from pathlib import Path
import numpy as np

ROOT='Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H1.R1.H2.R1.H1.R1'
OPTS='set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\n'
LEAN_TEMPLATE = r"""import __IMPORT__
import Mathlib

/- New compact boundary certificate. The exact right inverse is generated outside
Lean; the packed row checks below must be accepted by the kernel. The symbolic
reindexing, border formula and determinant lift are adapted from the archived
Friedland seven-slice boundary construction, including the earlier upstream
critical-boundary work. This file is a candidate, not a recorded kernel verdict. -/

namespace __NS__
open Finset Matrix

private abbrev Axis := Fin 2 ⊕ Fin __M__
private abbrev SumRows := Fin 7 × ((Fin 2 × Axis) ⊕ (Fin __M__ × Fin 2))
private abbrev SumCols := (Fin 7 × (Fin 7 ⊕ (Axis ⊕ Axis))) ⊕ (Fin __R__ × (Fin 2 ⊕ Fin 2))
private abbrev RFin := Fin 7 × ((Fin 2 × Fin __D__) ⊕ (Fin __M__ × Fin 2))
private abbrev CFin := (Fin 7 × (Fin 7 ⊕ (Fin __D__ ⊕ Fin __D__))) ⊕ (Fin __R__ × (Fin 2 ⊕ Fin 2))
private abbrev Row := Fin __N__
private abbrev Col := Fin __P__

private def axis : Axis ≃ Fin __D__ := finSumFinEquiv
private def rowAxis : SumRows ≃ RFin :=
  (Equiv.refl (Fin 7)).prodCongr
    (((Equiv.refl (Fin 2)).prodCongr axis).sumCongr (Equiv.refl (Fin __M__ × Fin 2)))
private def colAxis : SumCols ≃ CFin :=
  (((Equiv.refl (Fin 7)).prodCongr
    ((Equiv.refl (Fin 7)).sumCongr (axis.sumCongr axis))).sumCongr
      (Equiv.refl (Fin __R__ × (Fin 2 ⊕ Fin 2))))

private def encodeRow : RFin → Row
  | (i, .inl (j,k)) => ⟨i.val*__ROWSTRIDE__+j.val*__D__+k.val, by omega⟩
  | (i, .inr (j,k)) => ⟨i.val*__ROWSTRIDE__+__LEFT__+j.val*2+k.val, by omega⟩
private def decodeRow (r : Row) : RFin :=
  let i : Fin 7 := ⟨r.val / __ROWSTRIDE__, by omega⟩
  let q : ℕ := r.val % __ROWSTRIDE__
  have hq : q < __ROWSTRIDE__ := by dsimp [q]; omega
  if h : q < __LEFT__ then
    (i, .inl (⟨q / __D__, by omega⟩, ⟨q % __D__, by omega⟩))
  else (i, .inr (⟨(q-__LEFT__)/2, by omega⟩, ⟨(q-__LEFT__)%2, by omega⟩))
private def encodeCol : CFin → Col
  | .inl (t, .inl i) => ⟨t.val*__STRIDE__+i.val, by omega⟩
  | .inl (t, .inr (.inl j)) => ⟨t.val*__STRIDE__+7+j.val, by omega⟩
  | .inl (t, .inr (.inr k)) => ⟨t.val*__STRIDE__+__OFFSET__+k.val, by omega⟩
  | .inr (t, .inl j) => ⟨__NEWCOLS__+t.val*4+j.val, by omega⟩
  | .inr (t, .inr k) => ⟨__NEWCOLS__+t.val*4+2+k.val, by omega⟩
private def decodeCol (c : Col) : CFin :=
  if h : c.val < __NEWCOLS__ then
    let t : Fin 7 := ⟨c.val / __STRIDE__, by omega⟩
    let s : ℕ := c.val % __STRIDE__
    have hs : s < __STRIDE__ := by dsimp [s]; omega
    if h7 : s < 7 then .inl (t, .inl ⟨s,h7⟩)
    else if h18 : s < __OFFSET__ then .inl (t, .inr (.inl ⟨s-7,by omega⟩))
    else .inl (t, .inr (.inr ⟨s-__OFFSET__,by omega⟩))
  else
    let t : Fin __R__ := ⟨(c.val-__NEWCOLS__) / 4, by omega⟩
    let s : ℕ := (c.val-__NEWCOLS__) % 4
    have hs : s < 4 := by dsimp [s]; omega
    if h2 : s < 2 then .inr (t, .inl ⟨s,h2⟩) else .inr (t, .inr ⟨s-2,by omega⟩)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem row_left : ∀ r : RFin, decodeRow (encodeRow r) = r := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem row_right : ∀ r : Row, encodeRow (decodeRow r) = r := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem col_left : ∀ c : CFin, decodeCol (encodeCol c) = c := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem col_right : ∀ c : Col, encodeCol (decodeCol c) = c := by decide +kernel
private def er : SumRows ≃ Row := rowAxis.trans ⟨encodeRow,decodeRow,row_left,row_right⟩
private def ec : SumCols ≃ Col := colAxis.trans ⟨encodeCol,decodeCol,col_left,col_right⟩

-- DATA

private def digit (a : Array ℕ) (i j : ℕ) : ℕ := a[i]! / __BASE__^j % __BASE__
private def newX (t i : Fin 7) : ℕ := digit newXData t.val i.val
private def newY (t : Fin 7) (j : Axis) : ℕ := digit newYData t.val (axis j).val
private def newZ (t : Fin 7) (k : Axis) : ℕ := digit newZData t.val (axis k).val
private def oldX (t : Fin __R__) (i : Fin 7) : ℕ := digit oldXData t.val i.val
private def oldY (t : Fin __R__) (j : Fin __M__) : ℕ := digit oldYData t.val j.val
private def oldZ (t : Fin __R__) (k : Fin __M__) : ℕ := digit oldZData t.val k.val
private def jk (r : SumRows) : Axis × Axis :=
  match r.2 with
  | .inl (j,k) => (.inl j,k)
  | .inr (j,k) => (.inr j,.inl k)

/- The literal boundary Jacobian: one column for each available variation.
No derivatives of the old points other than their two new-coordinate arms. -/
private def entry (row : SumRows) (col : SumCols) : ℕ :=
  let i := row.1
  let j := (jk row).1
  let k := (jk row).2
  match col with
  | .inl (t,.inl ii) => if ii=i then newY t j * newZ t k else 0
  | .inl (t,.inr (.inl jj)) => if jj=j then newX t i * newZ t k else 0
  | .inl (t,.inr (.inr kk)) => if kk=k then newX t i * newY t j else 0
  | .inr (t,.inl jj) =>
    match row.2 with
    | .inl (jnew,.inr kold) => if jj=jnew then oldX t i * oldZ t kold else 0
    | _ => 0
  | .inr (t,.inr kk) =>
    match row.2 with
    | .inr (jold,knew) => if kk=knew then oldX t i * oldY t jold else 0
    | _ => 0
private def A : Matrix Row Col ℤ := fun r c => (entry (er.symm r) (ec.symm c) : ℤ)
private def rawA (r c : ℕ) : ℕ :=
  if hr : r < __N__ then
    if hc : c < __P__ then entry (er.symm ⟨r,hr⟩) (ec.symm ⟨c,hc⟩) % __PRIME__
    else 0
  else 0
private def rawB (c j : ℕ) : ℕ := digit inverseData c j % __PRIME__
private def B : Matrix Col Row ℤ := fun c j => (rawB c.val j.val : ℤ)
private def radix : ℕ := __RADIX__

private def pack (base : ℕ) (digit : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => digit 0 + base * pack base (fun i => digit (i+1)) n
private theorem pack_sum (base : ℕ) (digit : ℕ → ℕ) (n : ℕ) :
    pack base digit n = ∑ i : Fin n, digit i.val * base^i.val := by
  induction n generalizing digit with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack, ih, Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [pow_succ]
    ring
private theorem digit_read {base n i : ℕ} (hb : 0 < base) (digit : ℕ → ℕ)
    (bounded : ∀ j < n, digit j < base) (hi : i < n) :
    pack base digit n / base^i % base = digit i := by
  induction n generalizing digit i with
  | zero => omega
  | succ n ih =>
    have h₀ := bounded 0 (by omega)
    have ht : ∀ j < n, digit (j+1) < base := fun j hj => bounded _ (by omega)
    cases i with
    | zero => simp [pack, Nat.add_mod, Nat.mod_eq_of_lt h₀]
    | succ i =>
      rw [pack, pow_succ', ← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt h₀, zero_add]
      exact ih _ ht (by omega)
private theorem pack_congr (b n : ℕ) (f g : ℕ → ℕ) (h : ∀ i < n, f i = g i) :
    pack b f n = pack b g n := by
  simp only [pack_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [h i.val i.isLt]

/- Repack low-radix data in a carry-free radix, reducing each digit modulo p.
It is a recursive arithmetic computation, not an unchecked evaluator. -/
private def repackMod (b R p w : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => w % b % p + R * repackMod b R p (w/b) n
private theorem repackMod_eq (b R p w n : ℕ) :
    repackMod b R p w n = pack R (fun i => w / b^i % b % p) n := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
    rw [repackMod, pack, ih]
    simp only [pow_zero, Nat.div_one, pow_succ', Nat.div_div_eq_div_mul]
private def wideB (c : ℕ) : ℕ := repackMod __BASE__ radix __PRIME__ inverseData[c]! __N__
private theorem wideB_eq (c : ℕ) : wideB c = pack radix (rawB c) __N__ := by
  simp only [wideB, repackMod_eq, rawB, digit]
private def rowAction (r : ℕ) : ℕ :=
  ((List.range __P__).map (fun c => if rawA r c = 0 then 0 else rawA r c * wideB c)).sum
private def checkRow (r : ℕ) : Prop :=
  repackMod radix radix __PRIME__ (rowAction r) __N__ = radix^r

-- CHECKS

private theorem list_range_sum_fin (n : ℕ) (f : ℕ → ℕ) :
    ((List.range n).map f).sum = ∑ i : Fin n, f i.val := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append]
    simp only [List.map_singleton, List.sum_singleton]
    rw [Fin.sum_univ_castSucc]
    simpa only [Fin.val_castSucc, Fin.val_last, ih]
private theorem action_term (r c : ℕ) :
    (if rawA r c=0 then 0 else rawA r c*wideB c) = rawA r c*wideB c := by
  split <;> simp_all
private def natDot (r : Row) (j : ℕ) : ℕ := ∑ c : Col, rawA r.val c.val * rawB c.val j
private theorem dot_eq (r : Row) : rowAction r.val = pack radix (natDot r) __N__ := by
  rw [rowAction, list_range_sum_fin]
  simp only [action_term, wideB_eq, pack_sum, natDot, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm
private theorem rawA_lt (r c : ℕ) : rawA r c < __PRIME__ := by
  unfold rawA
  split
  · split
    · exact Nat.mod_lt _ (by decide)
    · decide
  · decide
private theorem rawB_lt (c j : ℕ) : rawB c j < __PRIME__ := Nat.mod_lt _ (by decide)
private theorem dot_bound (r : Row) (j : ℕ) : natDot r j < radix := by
  calc
    _ ≤ ∑ _ : Col, (__PRIME__-1)*(__PRIME__-1) := by
      apply Finset.sum_le_sum
      intro c _
      exact Nat.mul_le_mul (Nat.le_of_lt_succ (rawA_lt r.val c.val))
        (Nat.le_of_lt_succ (rawB_lt c.val j))
    _ < radix := by simp [radix]; decide
private theorem correction (r : Row) :
    pack radix (fun j => if j=r.val then 1 else 0) __N__ = radix^r.val := by
  rw [pack_sum]
  simp only [← Fin.ext_iff, ite_mul, zero_mul, one_mul, Finset.sum_ite_eq',Finset.mem_univ,if_true]
private theorem reduce_action (r : Row) :
    repackMod radix radix __PRIME__ (rowAction r.val) __N__ =
      pack radix (fun j => natDot r j % __PRIME__) __N__ := by
  rw [repackMod_eq, dot_eq]
  apply pack_congr
  intro j hj
  rw [digit_read (by decide) _ (fun k _ => dot_bound r k) hj]
private theorem dot_mod (r j : Row) :
    (natDot r j.val : ZMod __PRIME__) = if r=j then 1 else 0 := by
  have h := checks r
  unfold checkRow at h
  rw [reduce_action, ← correction r] at h
  have e := congrArg (fun n : ℕ => n / radix^j.val % radix) h
  have hb : ∀ k < __N__, natDot r k % __PRIME__ < radix :=
    fun k _ => (Nat.mod_lt _ (by decide : 0 < __PRIME__)).trans (by decide)
  have hc : ∀ k < __N__, (if k=r.val then 1 else 0) < radix := by
    intro k _
    split <;> decide
  rw [digit_read (by decide) _ hb j.isLt, digit_read (by decide) _ hc j.isLt] at e
  have hh := congrArg (fun n : ℕ => (n : ZMod __PRIME__)) e
  rw [ZMod.natCast_mod] at hh
  by_cases hr : r=j
  · subst j
    simpa using hh
  · have hj : j.val ≠ r.val := fun hv => hr (Fin.ext hv.symm)
    simpa [hr,hj] using hh
private theorem actual_cast (r : Row) (c : Col) :
    (rawA r.val c.val : ZMod __PRIME__) = (A r c : ZMod __PRIME__) := by
  simp [rawA, A, r.isLt, c.isLt, ZMod.natCast_mod]
private theorem mod_inverse :
    A.map (Int.castRingHom (ZMod __PRIME__)) * B.map (Int.castRingHom (ZMod __PRIME__)) = 1 := by
  ext r j
  have hh := dot_mod r j
  simp only [natDot, Nat.cast_sum, Nat.cast_mul, actual_cast] at hh
  simpa only [Matrix.mul_apply, Matrix.map_apply, Int.castRingHom_apply, B,
    Int.cast_natCast, Matrix.one_apply] using hh

/- Lift the actual integer Jacobian to the complex numbers. The nonzero
integer determinant follows from the checked mod-p right inverse. -/
private theorem complex_surjective_of_mod_prime_right_inverse
    (p : ℕ) [Fact (Nat.Prime p)]
    {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
    (C : Matrix I J ℤ) (D : Matrix J I ℤ)
    (h : C.map (Int.castRingHom (ZMod p)) * D.map (Int.castRingHom (ZMod p)) = 1) :
    Function.Surjective (C.map (Int.castRingHom ℂ)).mulVec := by
  let E := C * D
  have hc : ((E.det : ℤ) : ZMod p) = 1 := by
    change (Int.castRingHom (ZMod p)) E.det = 1
    rw [RingHom.map_det, RingHom.mapMatrix_apply,
      show E = C * D from rfl, Matrix.map_mul, h, Matrix.det_one]
  have hn : E.det ≠ 0 := by
    intro hz
    rw [hz, Int.cast_zero] at hc
    exact zero_ne_one hc
  have hu : IsUnit (E.map (Int.castRingHom ℂ)).det := by
    apply isUnit_iff_ne_zero.mpr
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    change (E.det : ℂ) ≠ 0
    exact_mod_cast hn
  have onto : Function.Surjective (E.map (Int.castRingHom ℂ)).mulVec :=
    Matrix.mulVec_surjective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr hu)
  intro target
  obtain ⟨v,hv⟩ := onto target
  refine ⟨(D.map (Int.castRingHom ℂ)).mulVec v, ?_⟩
  rw [Matrix.mulVec_mulVec, ← Matrix.map_mul]
  exact hv
private theorem packed_surjective : Function.Surjective (A.map (Int.castRingHom ℂ)).mulVec := by
  letI : Fact (Nat.Prime __PRIME__) := ⟨by decide⟩
  exact complex_surjective_of_mod_prime_right_inverse __PRIME__ A B mod_inverse
private def actual : Matrix SumRows SumCols ℂ := fun r c => (entry r c : ℂ)
private theorem actual_eq : actual = fun r c => (A.map (Int.castRingHom ℂ)) (er r) (ec c) := by
  ext r c
  simp [actual, A]
private theorem actual_surjective : Function.Surjective actual.mulVec := by
  rw [actual_eq]
  intro T
  obtain ⟨v,hv⟩ := packed_surjective (fun r => T (er.symm r))
  refine ⟨fun c => v (ec c), ?_⟩
  funext r
  change (∑ c : SumCols, (A.map (Int.castRingHom ℂ)) (er r) (ec c) * v (ec c)) = T r
  calc
    _ = ∑ c : Col, (A.map (Int.castRingHom ℂ)) (er r) c * v c :=
      ec.sum_comp (fun c : Col => (A.map (Int.castRingHom ℂ)) (er r) c * v c)
    _ = T r := by
      have h := congrFun hv (er r)
      change (∑ c : Col, (A.map (Int.castRingHom ℂ)) (er r) c * v c) = T (er.symm (er r)) at h
      simpa only [Equiv.symm_apply_apply] using h

/- The target below is the literal official boundary hypothesis, not a relaxed
rank statement. All six factor families are fixed before T. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem solve : __TARGET__ := by
  classical
  refine ⟨fun t i => (newX t i : ℂ), fun t j => (newY t j : ℂ), fun t k => (newZ t k : ℂ),
    fun t i => (oldX t i : ℂ), fun t j => (oldY t j : ℂ), fun t k => (oldZ t k : ℂ), ?_⟩
  intro T
  let data : SumRows → ℂ
    | (i,.inl (j,k)) => T i (.inl j) k
    | (i,.inr (j,k)) => T i (.inr j) (.inl k)
  obtain ⟨b,hb⟩ := actual_surjective data
  refine ⟨fun t i => b (.inl (t,.inl i)), fun t j => b (.inl (t,.inr (.inl j))),
    fun t k => b (.inl (t,.inr (.inr k))), fun t j => b (.inr (t,.inl j)),
    fun t k => b (.inr (t,.inr k)), ?_⟩
  intro i j k hboundary
  rcases j with j | j
  · have he := congrFun hb (i,.inl (j,k))
    change (∑ c : SumCols, actual (i,.inl (j,k)) c * b c) = T i (.inl j) k at he
    simp only [Fintype.sum_sum_type, Fintype.sum_prod_type] at he
    cases k with
    | inl k => simpa [actual,entry,jk,Nat.cast_ite,Nat.cast_mul,apply_ite,Finset.sum_ite_eq',
        mul_comm,mul_left_comm,mul_assoc,add_assoc] using he.symm
    | inr k => simpa [actual,entry,jk,Nat.cast_ite,Nat.cast_mul,apply_ite,Finset.sum_ite_eq',
        mul_comm,mul_left_comm,mul_assoc,add_assoc] using he.symm
  · rcases k with k | k
    · have he := congrFun hb (i,.inr (j,k))
      change (∑ c : SumCols, actual (i,.inr (j,k)) c * b c) = T i (.inr j) (.inl k) at he
      simp only [Fintype.sum_sum_type, Fintype.sum_prod_type] at he
      simpa [actual,entry,jk,Nat.cast_ite,Nat.cast_mul,apply_ite,Finset.sum_ite_eq',
        mul_comm,mul_left_comm,mul_assoc,add_assoc] using he.symm
    · simp at hboundary

end __NS__

theorem OMA.solution : __TARGET__ := by
  exact __NS__.solve
"""
GF3_FACTORS = """X 7 7 0220021120000120212122000220020000101021011102120
Y 7 30 120022200120000101201002002200211212222121101101111100211212111002111221122111111110000122100120112020201212121112000111200111122110201120000010122020012000210121021022110012021112011220020002100001010111110202
Z 7 30 120120101212122220012000212121112211000101010202220020201102021210212110010000021122100021010100222002101201121201020121111121102021112102011011210121201001102111101111120220000021101220110210122121202011000202
x 90 7 210102110011012121112012102122110202212212111122110122222102100010100110221220100200122202001110201210112001002010111112120222222020221001110220210201100112220201202101101122211110102122111001221202020222122012010112221212200220020122102122212121222001000011102001220202011001000210000022122022002112010010221112111122012221210102120011221222212021201102222122202211110200200221001022022110210211001001202001120122010111210110122110210011211021110200210212110001021102112012221220220210010101010220011211200221202120010211002020212211022121020100200202120201001110112100201112202022120022221000120010212002221100101021202212222210
y 90 28 020111220111200211011012012111200201001202221102222000022200110012001002002002121222101102002011202202110022221011112110011111202212012201112011202021222200211202122201010200122221202220001122222020002022212101011120121012120211122112112102111201002021101110212210110212222020110000122120110122110212022021210120102001220101202002022201200221120000211202112100201020220002120210020222010221010001000220021222111200020111000000122002112012200220120220120120202200000220201220110220212202100001202111000100221221200102110111001010020100211020122110201012020200101102121102121212221220202000221011200122110200111212022012220010121102221120201101122222020010202002122110010101001211111221210221122222220112200000002100000220120212102022202002010122122222220221022022000010200220112012210012112120112211220011200100220111202100202102100002212020200121212020101021112110020010122021210110002221021200101000112100222010102220010110212002021220120212102000211010200100100010021212211122222002112021102020112010202220121000202011100121121202121020100110212210202220120001200102100101010112122220222220000021020202011201012210122102110221220002101110102111110001010022120102222210102101221211211221012202001001002220100212011000121121222001001020101112022121110110212212220010010000210222102101100101200121120100222102012101001221102021022201022011220001110022101000110112200012202111021020012200101202222010211212202001001202101122002111100121011121202221022112210220202012111202200022112211022211212201101002101021212212012200010100002010222022210002120210022101000112122222122012112210222201000100122222001200111001100120000000200120221002210111120112002010200011222110202122010200101222000010020211010221110122102101002112002121021211021110001101210111112001122212110200010020011010200110102110121210120002002201222021202200020121011222001020020202110002012222202012012112002102022001120201212201101021021021121120101100110102000201222200222100102101210001221112121022002002021020121112222122021021101021100222112100111221122012012220212002021221010210212122122001211221200111100221121022111002011110101112021212211200110000200020122201010002120121211202121121022202001200200022010120102112212002120002012212122102202021212001002221200112000101011221202210010212220112201101210100201121221010101100120012201200122220201202122221122210202200211011222122202012010220001112000022122202000102210022100010001212202021222201122200012022122101102200011222101211012202121222020201212211121200001222000211002121021200100202120000000002
z 90 28 211121110120002000010002210201001002211101212110022011200220210220102020010012121220010121102002001200021100220110102210122002122121022222210110010110110022222201121120100112010221110100010010122020022120212221002211100220201102110220110111022222001100121020100211212212011120010102002221212011112021211010212220211221011020021011120012112212012002102220021202212011202122221020010020102010002200002201201222102012210020112000002012101010101211001022110212012020011101021201120100020221020111121210001222120112200102202111222012100102012210202210122111101100120001021000000022021122021200011110100111011021121112211012212102110001222122100120122202210100211002000222210000012121100022200210001000221101022220210000202021211010212121100222001001120221120201122220020001200001020001102220021202001210120212122221022122222210010120012110221001210200011010211122212202222202122001210101021011210101002011011200022100201202221110000121211111021210110011001001221222122100010222222020211212022122122111210010101212122000101222122110112221111121002102120211010000112210201110012102202201100202022221200021010101001222012020212011111010121000221102022122012120011011001100122121000221220101021120011221021010022112001010201022202122010211022021210121101122222221002110212122220022002000012022102222012021101200020221122001222001020010120100020200112102220221012121022120101001022120012220021120102111012010000002002001120220200122200101000222021212212021110200220220000202221012020020210111221020212020221010222100011110021021022000021020222122110020022121000021210210200101210020101121010111110121121101201110102121101002011101100012002222111122012112020121102122100112100111121211201011012012000221101000012210210120222010002112002011110222210222221010220210002000202000211020120001200110100022001202210221012122212221121120200210201021110100201122102220122120010112201222110200202222011211201120002002210212200211000000011022021121101222222121202102110201221121002112011002101101122020102111021111221010110001111101100221100001200210021010122220000200100100202000202002121000122121022221210102002212120000222012002212102111101001112110000122011022101122121210101102020011112200211010012212110010022222012022000021221010111010211202201120001112222211121212120222200222112101111122120101221201011122201101100020012021112222101100100112201201012022120101010112111221110111220122002222002110212001200011001002022210212021202202010022220021001012100100012011010201220021021110101002100220100112122111201020002121001122021100111202
"""

def require(ok,msg):
    if not ok:raise ValueError(msg)
def sha(b):return hashlib.sha256(b).hexdigest()
def blob(b):return hashlib.sha1(f'blob {len(b)}\0'.encode()+b).hexdigest()
def critical(m):return (7*m*m+2*m+4)//(2*m+5)
def ns(id):return 'OMA.R_'+re.sub(r'[^a-zA-Z0-9]','_',id)
def imp(id):return 'OMAReductions.R_'+re.sub(r'[^a-zA-Z0-9]','_',id)

def factors(m,cert):
    if m==10:
        d=json.loads((cert/'b10_factors.json').read_text())
        return tuple(np.asarray(a,dtype=np.int64) for a in (np.eye(7,dtype=np.int64),np.column_stack([np.ones(7,dtype=np.int64),d['sy'],d['ny']]),np.column_stack([np.ones(7,dtype=np.int64),d['sz'],d['nz']]),d['ox'],d['oy'],d['oz']))
    data={}
    for line in GF3_FACTORS.splitlines():
        key,r,c,word=line.split();data[key]=np.asarray([int(v) for v in word],dtype=np.int64).reshape(int(r),int(c))
    return tuple(data[key] for key in ('X','Y','Z','x','y','z'))

def matrix(m,f):
    X,Y,Z,x,y,z=f;r=critical(m);d=m+2;stride=7+2*d
    require([a.shape for a in f]==[(7,7),(7,d),(7,d),(r,7),(r,m),(r,m)],'factor shapes')
    rows=[(i,j,k) for i in range(7) for j in range(d) for k in range(d) if j<2 or k<2]
    A=np.zeros((len(rows),7*stride+4*r),dtype=np.int64)
    for q,(i,j,k) in enumerate(rows):
        for t in range(7):
            s=t*stride;A[q,s+i]=Y[t,j]*Z[t,k];A[q,s+7+j]=X[t,i]*Z[t,k];A[q,s+7+d+k]=X[t,i]*Y[t,j]
        s=7*stride
        if j<2<=k:A[q,s+j::4]=x[:,i]*z[:,k-2]
        if k<2<=j:A[q,s+2+k::4]=x[:,i]*y[:,j-2]
    return A

def inverse(A,p):
    n,c=A.shape;V=np.concatenate([A%p,np.eye(n,dtype=np.int64)],axis=1).astype(np.int16);piv=[];r=0
    for j in range(c):
        nz=np.flatnonzero(V[r:,j])
        if not len(nz):continue
        i=r+int(nz[0]);V[[r,i]]=V[[i,r]];V[r,j:]=V[r,j:]*pow(int(V[r,j]),-1,p)%p
        nz=np.flatnonzero(V[r+1:,j])+r+1
        if len(nz):V[nz,j:]=(V[nz,j:]-V[nz,j,None]*V[r,j:])%p
        piv.append(j);r+=1
        if r==n:break
    require(r==n,f'rank={r}, expected {n}')
    for i in range(n-1,-1,-1):
        j=piv[i];nz=np.flatnonzero(V[:i,j])
        if len(nz):V[nz,j:]=(V[nz,j:]-V[nz,j,None]*V[i,j:])%p
    B=np.zeros((c,n),dtype=np.uint8);B[piv,:]=V[:,c:]
    require(np.array_equal(A@B.astype(np.int64)%p,np.eye(n,dtype=np.int64)),'right inverse mismatch')
    return B

def packed(row,bits):return sum(int(v)<<(bits*i) for i,v in enumerate(row))
def arr(name,a,bits):
    words=[packed(row,bits) for row in a]
    require(all(all((w>>(bits*j))%(1<<bits)==int(v) for j,v in enumerate(row)) for w,row in zip(words,a)),'packed data mismatch')
    return OPTS+f'private def {name} : Array ℕ := #[\n'+',\n'.join('  '+hex(w) for w in words)+'\n]\n\n'

def reduction():
    id=ROOT+'.H2.R1';base=ROOT
    def border(d,r):
        return f'''  ∃ X : Fin 7 → Fin 7 → ℂ, ∃ Y Z : Fin 7 → (Fin 2 ⊕ Fin {d}) → ℂ,
    ∃ x : Fin {r} → Fin 7 → ℂ, ∃ y z : Fin {r} → Fin {d} → ℂ,
      ∀ T : Fin 7 → (Fin 2 ⊕ Fin {d}) → (Fin 2 ⊕ Fin {d}) → ℂ,
      ∃ U : Fin 7 → Fin 7 → ℂ, ∃ V W : Fin 7 → (Fin 2 ⊕ Fin {d}) → ℂ,
      ∃ v w : Fin {r} → Fin 2 → ℂ, ∀ i j k, (j.isLeft=true ∨ k.isLeft=true) →
        T i j k =
          (∑ t, (U t i*(Y t j*Z t k) + X t i*(V t j*Z t k) + X t i*(Y t j*W t k))) +
          ∑ t, (x t i*(j.elim (v t) (fun _ => 0) * k.elim (fun _ => 0) (z t)) +
            x t i*(j.elim (fun _ => 0) (y t) * k.elim (w t) (fun _ => 0)))'''
    return f'''import {imp(base)}

/- Split the two literal even boundary conditions, without changing either. -/
namespace {ns(id)}

def H1 : Prop :=
{border(10,28)}

def H2 : Prop :=
{border(28,90)}

theorem main : H1 → H2 → {ns(base)}.H2 := by
  intro h1 h2 d r hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h1
  · exact h2

end {ns(id)}
'''

def block_checks(n):
    # Closed propositions: the row number is specialized before evaluating the packed check.
    # A balanced branch proof avoids a long linear chain of interval disjunctions.
    starts=list(range(0,n,4));out=[]
    for s in starts:
        k=min(4,n-s)
        out.append(OPTS+f'private theorem check{s} : ∀ i : Fin {k}, checkRow ({s}+i.val) := by\n  unfold checkRow\n  decide +kernel\n\n')
    def tree(lo,hi,ind):
        if hi-lo==1:
            s=starts[lo];k=min(4,n-s)
            return f'''{ind}have h : i.val-{s} < {k} := by omega
{ind}have he : {s}+(i.val-{s})=i.val := by omega
{ind}have hh := check{s} ⟨i.val-{s},h⟩
{ind}change checkRow ({s}+(i.val-{s})) at hh
{ind}rw [he] at hh
{ind}exact hh
'''
        mid=(lo+hi)//2;s=starts[mid]
        return f'{ind}by_cases h{s} : i.val < {s}\n{ind}·\n'+tree(lo,mid,ind+'  ')+f'{ind}·\n'+tree(mid,hi,ind+'  ')
    out.append(OPTS+'private theorem checks (i : Row) : checkRow i.val := by\n'+tree(0,len(starts),'  '))
    return ''.join(out)

def generate(m,cert,template,out):
    prime=11 if m==10 else 3;bits=4 if prime==11 else 2;r=critical(m);d=m+2
    f=factors(m,cert);require(all((a>=0).all() and (a<prime).all() for a in f),'factor range')
    require(sha(b''.join(a.astype(np.uint8).tobytes() for a in f))=={10:'cb5357bf1dad3da4bc870c3555e2c5bb91cb27d1437c8795c8bfa3794f692d16',28:'a0f3634d769f3fd97a28e076a576a36414395cbe872e61168e05db276403611e'}[m],'factor hash');A=matrix(m,f);n,c=A.shape;require((n,c)==(28*(m+1),7*(7+2*d)+4*r),'matrix dimensions')
    if m==10:
        raw=(cert/'b10_inverse_u8.bin').read_bytes();require(sha(raw)=='c75512c7fedf6dbb8090af5b911bb3d9973dfe389e6966b5a698f9b48123dec6','b10 inverse hash');B=np.frombuffer(raw,dtype=np.uint8).reshape(c,n)
    else:B=inverse(A,prime)
    require((B<prime).all() and np.array_equal(A@B.astype(np.int64)%prime,np.eye(n,dtype=np.int64)),'AB mod p')
    # For every row check the exact packed equation the Lean checker will compute.
    # Radix larger than the worst possible coefficient, so no carries occur.
    R=1<<(c*(prime-1)*((1<<bits)-1)).bit_length()
    w=R.bit_length()-1;Bwide=[packed(row,w) for row in B];Ar=A%prime
    for i,row in enumerate(Ar):
        v=sum(int(x)*y for x,y in zip(row,Bwide) if x)
        reduced=0
        for j in range(n):
            q=v%R;v//=R
            require(q<R,'carry');reduced|=(q%prime)<<(w*j)
        require(v==0 and reduced==1<<(w*i),f'packed row {i} failed')
    id=ROOT+'.H2.R1';step=id+('.H1' if m==10 else '.H2');namespace=f'FriedlandBoundary{m}Packed'
    data=''.join(arr(name,a,bits) for name,a in zip(('newXData','newYData','newZData','oldXData','oldYData','oldZData'),f))+arr('inverseData',B,bits)
    txt=template.replace('-- DATA',data).replace('-- CHECKS',block_checks(n))
    for k,v in dict(M=m,D=d,R=r,N=n,P=c,ROWSTRIDE=4*(m+1),LEFT=2*d,STRIDE=7+2*d,OFFSET=7+d,NEWCOLS=7*(7+2*d),PRIME=prime,BASE=1<<bits,RADIX=R,NS=namespace,IMPORT=imp(id),TARGET=ns(id)+('.H1' if m==10 else '.H2')).items():txt=txt.replace('__'+k+'__',str(v))
    require(not re.search(r'__[A-Z]+__',txt),'template placeholders')
    raw=txt.encode();require(len(raw)<512*1024,'file exceeds limit')
    path=out/'proofs'/f'{step}.lean';path.parent.mkdir(parents=True,exist_ok=True);path.write_bytes(raw)
    print(f'BORDER m={m} p={prime} {n}x{c} AB=I AND PACKED ROWS={n} bytes={len(raw)}',flush=True)
    return dict(file=str(path.relative_to(out)),m=m,prime=prime,rows=n,columns=c,rank=n,checked_entries=n*n,packed_rows=n,radix=R,matrix_sha256=sha(Ar.astype(np.uint8).tobytes()),inverse_sha256=sha(B.tobytes()),factor_sha256=sha(b''.join(a.astype(np.uint8).tobytes() for a in f)),bytes=len(raw),sha256=sha(raw),git_blob=blob(raw),official_check='NOT_RUN',historical_source_match=False)

def audit(out,cert,manifest):
    """Independently decode every row/column and every packed source literal."""
    records=[]
    for rec in manifest['proofs']:
        m=rec['m'];prime=rec['prime'];N,P=rec['rows'],rec['columns'];r=critical(m);d=m+2;stride=7+2*d;rowstride=4*(m+1);newcols=7*stride
        fs=factors(m,cert);X,Y,Z,x,y,z=fs;expected=matrix(m,fs);actual=np.zeros_like(expected)
        for a in range(N):
            i,q=divmod(a,rowstride)
            if q<2*d:j,k=divmod(q,d)
            else:j0,k=divmod(q-2*d,2);j=j0+2
            require(0<=i<7 and 0<=j<d and 0<=k<d and (j<2 or k<2),'row index')
            require(i*rowstride+(j*d+k if j<2 else 2*d+(j-2)*2+k)==a,'row roundtrip')
            for c in range(P):
                if c<newcols:
                    t,s=divmod(c,stride)
                    if s<7: val=int(Y[t,j]*Z[t,k]) if s==i else 0
                    elif s<7+d:val=int(X[t,i]*Z[t,k]) if s-7==j else 0
                    else:val=int(X[t,i]*Y[t,j]) if s-(7+d)==k else 0
                else:
                    t,s=divmod(c-newcols,4)
                    if s<2:val=int(x[t,i]*z[t,k-2]) if j==s and k>=2 else 0
                    else:val=int(x[t,i]*y[t,j-2]) if k==s-2 and j>=2 else 0
                actual[a,c]=val
        require(np.array_equal(actual,expected),'independent literal derivative differs')
        txt=(out/rec['file']).read_text();bits=4 if prime==11 else 2
        def get(name,shape):
            raw=txt.split(f'private def {name} : Array ℕ := #[\n',1)[1].split('\n]',1)[0];words=[int(w,16) for w in re.findall(r'0x[0-9a-f]+',raw)]
            require(len(words)==shape[0],'literal count')
            return np.asarray([[(word>>(bits*j))%2**bits for j in range(shape[1])] for word in words],dtype=np.int64)
        for name,arr in zip(('newXData','newYData','newZData','oldXData','oldYData','oldZData'),fs):require(np.array_equal(get(name,arr.shape),arr),'literal factors')
        B=get('inverseData',(P,N));require(np.array_equal(actual@B%prime,np.eye(N,dtype=np.int64)),'literal inverse');require(sha(B.astype(np.uint8).tobytes())==rec['inverse_sha256'],'literal inverse hash')
        ranges=[(int(start),int(start)+int(n)) for start,n in re.findall(r'private theorem check(\d+) : ∀ i : Fin (\d+), checkRow',txt)]
        require([q for s,e in ranges for q in range(s,e)]==list(range(N)),'row check coverage')
        require(txt.count('theorem OMA.solution :')==1 and '"' not in txt and not re.search(r'(?m)^\s*#(?:check|eval|print|reduce|synth)\b',txt),'source structural audit')
        require(sha(txt.encode())==rec['sha256'],'source hash')
        records.append(dict(m=m,entry_comparisons=N*P,decoded_factor_count=sum(a.size for a in fs),decoded_inverse_entries=N*P,row_check_groups=len(ranges),row_check_coverage=N,checks='PASS',lean='NOT_RUN'))
        print('INDEPENDENT_LITERAL_AUDIT',records[-1],flush=True)
    (out/'AUDIT.json').write_text(json.dumps({'scope':'independent external arithmetic only; no Lean verification','records':records},indent=2)+'\n')

def make_diagnostics(out,manifest):
    """Produce standalone checks with literal H1/H2, not an official ancestor build.
    Conditional variant retains the exact packed row-check statement as an
    explicit theorem parameter, not an axiom or sorry. Full retains all checks.
    Neither is eligible for submission in place of the original official file.
    """
    rid=ROOT+'.H2.R1';namespace=ns(rid)
    red=(out/manifest['reduction']['file']).read_text()
    defs='namespace '+namespace+'\n'+red.split('namespace '+namespace,1)[1].split('\ntheorem main',1)[0]+'\nend '+namespace+'\n\n'
    d=out/'diagnostics';d.mkdir(exist_ok=False);result=[]
    for rec in manifest['proofs']:
        m=rec['m'];loc=f'FriedlandBoundary{m}Packed';src=(out/rec['file']).read_text()
        prefix=f'import {imp(rid)}\nimport Mathlib\n';require(src.startswith(prefix),'proof import')
        body=src[len(prefix):]
        full='import Mathlib\n\n'+defs+body+'\n#print axioms OMA.solution\n'
        a=body.index(OPTS+'private theorem check0');b=body.index('private theorem list_range_sum_fin',a)
        conditional=body[:a]+body[b:]
        param=' (hchecks : ∀ i : Row, checkRow i.val)'
        pairs=[
            ('private theorem dot_mod (r j : Row)', 'private theorem dot_mod'+param+' (r j : Row)'),
            ('have h := checks r','have h := hchecks r'),
            ('private theorem mod_inverse :','private theorem mod_inverse'+param+' :'),
            ('have hh := dot_mod r j','have hh := dot_mod hchecks r j'),
            ('private theorem packed_surjective :','private theorem packed_surjective'+param+' :'),
            (' A B mod_inverse',' A B (mod_inverse hchecks)'),
            ('private theorem actual_surjective :','private theorem actual_surjective'+param+' :'),
            ('packed_surjective (fun r =>','packed_surjective hchecks (fun r =>'),
            ('theorem solve :','theorem solve'+param+' :'),
            ('actual_surjective data','actual_surjective hchecks data'),
        ]
        for old,new in pairs:require(conditional.count(old)==1,'diagnostic anchor '+old);conditional=conditional.replace(old,new)
        conditional=conditional.split('\ntheorem OMA.solution :',1)[0]+'\n#print axioms '+loc+'.solve\n'
        conditional='import Mathlib\n\n'+defs+conditional
        require('private theorem checks (i : Row)' not in conditional and 'hchecks : ∀ i : Row, checkRow i.val' in conditional,'conditional scope')
        for kind,data in [('Conditional',conditional),('Full',full)]:
            file=d/f'B{m}{kind}.lean';file.write_text(data,encoding='utf-8');result.append(dict(file=file.name,sha256=sha(file.read_bytes()),kind=kind,lean='NOT_RUN'))
    (d/'MANIFEST.json').write_text(json.dumps({'scope':'standalone literal-target diagnostics; conditional version explicitly assumes numerical checks; not official ancestor compilation','files':result},indent=2)+'\n')


def dependency(path):
    p=Path(path);step=p.stem
    if p.parts[0]=='reductions':
        require(re.search(r'\.R[1-3]$',step) is not None,'bad reduction id '+step)
        step=step.rsplit('.',1)[0]
    require(re.search(r'\.H[1-4]$',step) is not None,'not a child '+step)
    return 'reductions/'+step.rsplit('.',1)[0]+'.lean'


def audit_packet(entries,expected):
    """Check exact historical path set, not historical source identity."""
    require(len(entries)==len(expected)==96 and set(entries)==set(expected),'96-file path set differs')
    root=ROOT.removesuffix('.H1.R1')
    rootpath='reductions/'+root+'.lean'
    records=[]
    for path,raw in sorted(entries.items()):
        p=Path(path);require(len(p.parts)==2 and p.parts[0] in ('proofs','reductions') and re.fullmatch(r'[A-Za-z0-9_.-]+\.lean',p.name),'unsafe path '+path)
        require(0<len(raw)<=512*1024,'source size '+path)
        dep=dependency(path);require(dep==rootpath or dep in entries,'absent prerequisite '+dep)
        text=raw.decode();require(text.splitlines()[0]=='import '+imp(Path(dep).stem),'wrong first import '+path)
        # All descendants of a new reduction must see that exact new reduction.
        require(not re.search(r'(?m)^\s*#(?:check|eval|print|reduce|synth)\b',text),'diagnostic command '+path)
        records.append(dict(path=path,bytes=len(raw),sha256=sha(raw),git_blob=blob(raw),prerequisite=dep,official_check='NOT_RUN'))
    return records


def assemble(repo,out):
    """Generate one complete candidate archive without Git/network operations.
    The research checkout must contain the archived originals and the prior
    compact generators. Do not open a PR merely because this assembly passes.
    """
    repo=repo.resolve();out=out.resolve();require(not out.is_relative_to(repo) and not any((x/'.git').exists() for x in (out,*out.parents)),'output outside Git')
    require(not out.exists() or not any(out.iterdir()),'output directory not empty');out.mkdir(parents=True,exist_ok=True)
    root=repo/'Friedland/Research/2026-12-08';old=repo/'Friedland/Submissions/2026-12-08/formal-submit'
    hist=json.loads((old/'BATCH_MANIFEST.json').read_text());historical={r['file']:r for r in hist['files']};require(len(historical)==96,'historical manifest count')
    def run(script,*args):subprocess.run([sys.executable,str(script),*map(str,args)],check=True)
    with tempfile.TemporaryDirectory(prefix='friedland-h1-',dir=out) as td:
        t=Path(td);cert=t/'certificates';s28=t/'s28';bounds=t/'bounds';old85=t/'b85';first=t/'first'
        run(root/'compact-certificate-recovery/regenerate.py','--out',cert,'--cases','s28','b10')
        template=repo/'Friedland/Research/legacy/priority_seven/seven-even-square-radix/diagnostics/SevenSquareRadix.lean.in'
        run(root/'official-layout-recovery/build_s28_oma.py','--certificates',cert,'--template',template,'--out',s28)
        run(root/'official-layout-recovery/audit_and_stage.py','--root',s28,'--certificates',cert,'--mode','first','--research',repo,'--out',first)
        run(root/'official-layout-recovery/audit_and_stage.py','--root',s28,'--certificates',cert,'--mode','audit')
        run(Path(__file__).resolve(),'--certificates',cert,'--out',bounds,'--diagnostics')
        run(root/'lean-candidate-reconstruction/reconstruct_lean.py','b85','--repo',repo,'--out',old85)
        entries={};sources={}
        def add(path,raw,origin):
            require(path not in entries,'overlapping candidate '+path);entries[path]=raw;sources[path]=origin
        first_manifest=json.loads((first/'STAGING.json').read_text());require(len(first_manifest['files'])==7,'first seven')
        for r in first_manifest['files']:
            path=r['path'];raw=(first/'lean'/path).read_bytes();require(sha(raw)==r['sha256']==historical[path]['sha256'],'archived seven hash');add(path,raw,'historical_exact')
        for r in json.loads((s28/'candidate_manifest.json').read_text())['files']:
            path=r['file'];raw=(s28/path).read_bytes();require(sha(raw)==r['sha256'],'s28 source hash');add(path,raw,'new_s28')
        bm=json.loads((bounds/'BOUNDARY_MANIFEST.json').read_text())
        for r in [bm['reduction'],*bm['proofs']]:
            path=r['file'];raw=(bounds/path).read_bytes();require(sha(raw)==r['sha256'],'boundary source hash');add(path,raw,'new_boundary')
        b85='proofs/'+ROOT+'.H4.lean';raw=(old85/'b85_repaired_UNCOMPILED.lean').read_bytes();add(b85,raw,'new_b85_uncompiled')
        records=audit_packet(entries,historical)
        for r in records:r['origin']=sources[r['path']];r['matches_historical']=r['sha256']==historical[r['path']]['sha256']
        require(sum(r['matches_historical'] for r in records)>=7,'lost historical seven')
        manifest=dict(scope='COMPLETE CANDIDATE PATH SET ONLY; all official checks pending; no PR created',files=records,counts=dict(sources=96,reductions=sum(p.startswith('reductions/') for p in entries),proofs=sum(p.startswith('proofs/') for p in entries),historical_exact=sum(r['matches_historical'] for r in records)),source_set_sha256=sha(''.join(r['sha256']+'  '+r['path']+'\n' for r in records).encode()),official_check='NOT_RUN',submission='NOT_SUBMITTED')
        # Validate dependency order by computing it, not by assuming all prerequisites
        # have already been officially merged. Root PR #169348 is external.
        remaining=set(entries);ordered=[]
        while remaining:
            ready=sorted(p for p in remaining if dependency(p) not in remaining)
            require(bool(ready),'cyclic dependencies');ordered.extend(ready);remaining.difference_update(ready)
        manifest['topological_order']=ordered
        (out/'ASSEMBLY_MANIFEST.json').write_text(json.dumps(manifest,indent=2)+'\n')
        shutil.copytree(bounds/'diagnostics',out/'diagnostics')
        shutil.copyfile(bounds/'AUDIT.json',out/'BOUNDARY_AUDIT.json')
        shutil.copyfile(old85/'b85_report.json',out/'B85_REPORT.json')
        notice='Friedland H1 candidate sources. These are NOT accepted proofs and are NOT submitted. The 7 archived files retain their previous exact identity. The 85 s28, 3 boundary, and b85 sources are newly reconstructed candidates. The official upstream checker must verify each actual target and prerequisite. Do not submit diagnostic files. Preserve original source attribution.\n'
        for kind,selected in [('first-seven',[p for p in entries if sources[p]=='historical_exact']),('all-96',ordered)]:
            path=out/f'friedland-{kind}-UNCOMPILED.zip'
            with zipfile.ZipFile(path,'w',zipfile.ZIP_DEFLATED,compresslevel=9) as z:
                for name in selected:z.writestr(name,entries[name])
                z.writestr('CANDIDATE_STATUS.txt',notice)
                chosen=[r for r in records if r['path'] in selected]
                subset={**manifest,'files':chosen,'topological_order':[p for p in ordered if p in selected],
                    'counts':dict(sources=len(chosen),reductions=sum(r['path'].startswith('reductions/') for r in chosen),proofs=sum(r['path'].startswith('proofs/') for r in chosen),historical_exact=sum(r['matches_historical'] for r in chosen)),
                    'full_assembly_source_set_sha256':manifest['source_set_sha256'],
                    'source_set_sha256':sha(''.join(r['sha256']+'  '+r['path']+'\n' for r in chosen).encode())}
                z.writestr('ASSEMBLY_MANIFEST.json',json.dumps(subset,indent=2)+'\n')
            with zipfile.ZipFile(path) as z:
                require(z.testzip() is None,'archive corruption');require(all(z.read(name)==entries[name] for name in selected),'archive readback')
        print('ASSEMBLED_96_CANDIDATES_NOT_LEAN_VERIFIED',manifest['counts'],flush=True)


def verify_diagnostics(repo,folder,full=False,cases=(10,28)):
    """Run standalone checks only, in the pinned research environment.
    Fail closed on compiler failure, timeout, or unrecognized axiom output.
    """
    repo=repo.resolve();folder=folder.resolve();require((repo/'lean-toolchain').read_text().strip()=='leanprover/lean4:v4.33.1','unexpected Lean toolchain')
    allowed={'propext','Classical.choice','Quot.sound'}
    for m in cases:
        for kind in (['Conditional','Full'] if full else ['Conditional']):
            file=folder/f'B{m}{kind}.lean';require(file.is_file(),'missing '+str(file))
            log=folder/(file.stem+'.log');cmd=['lake','env','lean','-j1','-M6500','-DautoImplicit=false','-DrelaxedAutoImplicit=false','-DElab.async=false','--profile',str(file)]
            with log.open('w',encoding='utf-8') as f:
                run=subprocess.run(cmd,cwd=repo,stdout=f,stderr=subprocess.STDOUT,timeout=900 if kind=='Conditional' else 2400)
            result=log.read_text(errors='replace');print(result[-6000:],flush=True);require(run.returncode==0,'Lean failure '+file.name)
            reports=re.findall(r'depends on axioms:\s*\[([^\]]*)\]',result)
            require(len(reports)==1 or ('does not depend on any axioms' in result and not reports),'unrecognized axiom audit '+file.name)
            if reports:require(set(x.strip() for x in reports[0].split(',') if x.strip())<=allowed,'forbidden axiom '+file.name)
            print('STANDALONE_'+kind.upper()+'_PASS',file.name,sha(file.read_bytes()),flush=True)
    print('NOT_OFFICIAL_ANCESTOR_OR_CHECKER_ACCEPTANCE',flush=True)

def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--certificates',type=Path);p.add_argument('--out',type=Path,required=True);p.add_argument('--diagnostics',action='store_true');p.add_argument('--assemble',action='store_true');p.add_argument('--repo',type=Path);p.add_argument('--verify-diagnostics',action='store_true');p.add_argument('--full',action='store_true');p.add_argument('--case',type=int,choices=(10,28),action='append');a=p.parse_args()
    if a.verify_diagnostics:
        require(a.repo is not None,'verification requires --repo');verify_diagnostics(a.repo,a.out,a.full,tuple(a.case or (10,28)));return
    if a.assemble:
        require(a.repo is not None,'assembly requires --repo');assemble(a.repo,a.out);return
    require(a.certificates is not None,'boundary generation requires --certificates')
    require(not a.out.exists() or not any(a.out.iterdir()),'output directory not empty')
    require(not any((x/'.git').exists() for x in (a.out.resolve(),*a.out.resolve().parents)),'output outside Git')
    a.out.mkdir(parents=True,exist_ok=True);path=a.out/'reductions'/f'{ROOT}.H2.R1.lean';path.parent.mkdir(exist_ok=True);path.write_text(reduction(),encoding='utf-8')
    records=[generate(m,a.certificates,LEAN_TEMPLATE,a.out) for m in (10,28)]
    manifest={'scope':'new exact numerical certificates and uncompiled Lean candidate sources; not official lint or acceptance','reduction':{'file':str(path.relative_to(a.out)),'bytes':len(path.read_bytes()),'sha256':sha(path.read_bytes()),'git_blob':blob(path.read_bytes())},'proofs':records}
    (a.out/'BOUNDARY_MANIFEST.json').write_text(json.dumps(manifest,indent=2)+'\n');audit(a.out,a.certificates,manifest)
    if a.diagnostics:make_diagnostics(a.out,manifest)
    print(json.dumps(manifest,indent=2));print('LEAN_NOT_RUN; NOT_SUBMITTED')
if __name__=='__main__':main()

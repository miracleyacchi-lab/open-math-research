import QuotientLift
import PackedQuotient
namespace RectangularH3.QuotientBinary
open scoped BigOperators
open Binary (bit val bit_zero bit_xor bit_accum coeff factor unpack)

def kmap {a b e : Nat} (d : Data) : W a b →ₗ[F] Q e where
  toFun P q := ∑ i : Fin a, ∑ j : Fin b, bit (d.proj.at q) (i.val*b+j.val) * P (i,j)
  map_add' P T := by
    ext q
    simp [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' s P := by
    ext q
    simp [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm]

theorem if_bit (v w l : Nat) (p : Bool) :
    bit (if p then v else w) l = if p then bit v l else bit w l := by
  cases p <;> rfl

theorem bit_cond_product (x y : Bool) (w l : Nat) :
    bit (if x && y then w else 0) l = val x * val y * bit w l := by
  cases x <;> cases y <;> simp [val,bit_zero]

theorem bit_oldRow (d : Data) (a b e r i j l : Nat) :
    bit (oldRow d a b i j e r) l =
      (∑ t : Fin r, val (coeff d.x a t i) * val (coeff d.y b t j) * bit (d.old.at t) l) +
      (∑ q : Fin e, bit (d.sectionQ.at (i*b+j)) q * bit (d.proj.at q) l) := by
  unfold oldRow
  rw [bit_xor,bit_accum,bit_accum]
  congr 1
  · apply Finset.sum_congr rfl
    intro t _
    exact bit_cond_product _ _ _ _
  · apply Finset.sum_congr rfl
    intro t _
    cases h : (d.sectionQ.at (i*b+j)).testBit t <;> simp [h,bit,val]

theorem bit_projRow (d : Data) (a b c r q k l : Nat) :
    bit (projRow d a b c r q k) l =
      ∑ i : Fin a, ∑ j : Fin b,
        bit (d.proj.at q) (i.val*b+j.val) *
        (∑ t : Fin r,
          (bit (d.u.at (t.val*a+i.val)) l * (val (coeff d.y b t j) * val (coeff d.z c t k)) +
          val (coeff d.x a t i) * (bit (d.v.at (t.val*b+j.val)) l * val (coeff d.z c t k)))) := by
  unfold projRow
  rw [bit_accum]
  apply Finset.sum_congr rfl
  intro i _
  rw [bit_accum]
  apply Finset.sum_congr rfl
  intro j _
  rw [if_bit]
  cases h : (d.proj.at q).testBit (i.val*b+j.val)
  · simp [h,bit,val]
  · rw [bit_accum]
    have hh : bit (d.proj.at q) (i.val*b+j.val) = 1 := by simp [bit,val,h]
    rw [hh,one_mul]
    apply Finset.sum_congr rfl
    intro t _
    rw [bit_xor]
    cases coeff d.x a t i <;> cases coeff d.y b t j <;> cases coeff d.z c t k <;>
      simp [val,bit_zero]

theorem basis_bit {a b : Nat} (i s : Fin a) (j t : Fin b) :
    bit (2^(i.val*b+j.val)) (s.val*b+t.val) =
      if i = s ∧ j = t then 1 else 0 := by
  simp only [bit,Nat.testBit_two_pow,val]
  have hh : i.val*b+j.val = s.val*b+t.val ↔ i = s ∧ j = t := by
    constructor
    · intro h
      obtain ⟨h₁,h₂⟩ := unpack j.isLt t.isLt h
      exact ⟨Fin.ext h₁,Fin.ext h₂⟩
    · rintro ⟨rfl,rfl⟩
      rfl
  simp [hh]

theorem ker_from_old {d : Data} {a b e r : Nat} (h : checkOld d a b e r = true)
    (P : W a b) (hk : kmap (e:=e) d P = 0) :
    ∃ w : H r, pairMap (factor d.x r a) (factor d.y r b) w = P := by
  let w : H r := fun t => ∑ s : Fin a, ∑ v : Fin b, bit (d.old.at t) (s.val*b+v.val) * P (s,v)
  refine ⟨w,?_⟩
  ext ⟨i,j⟩
  have hpid : ∀ q : Fin e, ∑ s : Fin a, ∑ v : Fin b,
      bit (d.proj.at q) (s.val*b+v.val) * P (s,v) = 0 := congrFun hk
  rw [pairMap]
  simp only [w, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  apply Eq.trans (Finset.sum_congr rfl (fun s _ => Finset.sum_comm))
  have hbid : ∀ (s : Fin a) (v : Fin b),
      (∑ t : Fin r, factor d.x r a t i * factor d.y r b t j * bit (d.old.at t) (s.val*b+v.val)) +
      (∑ q : Fin e, bit (d.sectionQ.at (i.val*b+j.val)) q * bit (d.proj.at q) (s.val*b+v.val)) =
      if i = s ∧ j = v then 1 else 0 := by
    intro s v
    rw [← basis_bit i s j v, ← checkedOld h i j, bit_oldRow]
    rfl
  have hz : (∑ s : Fin a, ∑ v : Fin b,
      (∑ q : Fin e, bit (d.sectionQ.at (i.val*b+j.val)) q * bit (d.proj.at q) (s.val*b+v.val)) *
        P (s,v)) = 0 := by
    simp only [Finset.sum_mul,mul_assoc]
    simp only [Finset.sum_comm (s := (Finset.univ : Finset (Fin b))) (t := (Finset.univ : Finset (Fin e))),
      Finset.sum_comm (s := (Finset.univ : Finset (Fin a))) (t := (Finset.univ : Finset (Fin e)))]
    simp only [← Finset.mul_sum,hpid,mul_zero,Finset.sum_const_zero]
  simp only [← Finset.sum_mul]
  rw [← add_zero (∑ s : Fin a, ∑ v : Fin b, _), ← hz]
  simp_rw [← Finset.sum_add_distrib,← add_mul,hbid]
  simp only [@eq_comm _ i,@eq_comm _ j, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single i]
  · simp
  · intro s _ hs
    simp [hs]
  · simp


theorem five_sum {I J A B C : Type*} [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype C]
    (w : I → J → A → B → C → F) :
    (∑ i, ∑ j, ∑ t, ∑ p, ∑ s, w i j t p s) = ∑ p, ∑ s, ∑ i, ∑ j, ∑ t, w i j t p s := by
  simp only [
    Finset.sum_comm (s := (Finset.univ : Finset A)) (t := (Finset.univ : Finset B)),
    Finset.sum_comm (s := (Finset.univ : Finset J)) (t := (Finset.univ : Finset B)),
    Finset.sum_comm (s := (Finset.univ : Finset I)) (t := (Finset.univ : Finset B)),
    Finset.sum_comm (s := (Finset.univ : Finset A)) (t := (Finset.univ : Finset C)),
    Finset.sum_comm (s := (Finset.univ : Finset J)) (t := (Finset.univ : Finset C)),
    Finset.sum_comm (s := (Finset.univ : Finset I)) (t := (Finset.univ : Finset C))]

theorem projection_from_check {d : Data} {a b c e r : Nat}
    (h : checkProj d a b c e r = true) (T : Fin c → Q e) :
    ∃ u v, ∀ k, kmap d (firstArms (factor d.x r a) (factor d.y r b) (factor d.z r c) u v k) = T k := by
  let u := fun (t : Fin r) (i : Fin a) => ∑ p : Fin e, ∑ s : Fin c,
    bit (d.u.at (t.val*a+i.val)) (p.val*c+s.val) * T s p
  let v := fun (t : Fin r) (j : Fin b) => ∑ p : Fin e, ∑ s : Fin c,
    bit (d.v.at (t.val*b+j.val)) (p.val*c+s.val) * T s p
  refine ⟨u,v,fun k => ?_⟩
  ext q
  have hh : ∀ (p : Fin e) (s : Fin c),
      bit (projRow d a b c r q k) (p.val*c+s.val) = if p = q ∧ s = k then 1 else 0 := by
    intro p s
    rw [checkedProj h q k, basis_bit]
    simp [@eq_comm _ q,@eq_comm _ k]
  calc
    _ = ∑ p : Fin e, ∑ s : Fin c,
        bit (projRow d a b c r q k) (p.val*c+s.val) * T s p := by
      have heq (i : Fin a) (j : Fin b) (t : Fin r) :
          u t i * (val (coeff d.y b t j) * val (coeff d.z c t k)) +
          val (coeff d.x a t i) * (v t j * val (coeff d.z c t k)) =
          ∑ p : Fin e, ∑ s : Fin c,
            (bit (d.u.at (t.val*a+i.val)) (p.val*c+s.val) *
                (val (coeff d.y b t j) * val (coeff d.z c t k)) +
              val (coeff d.x a t i) *
                (bit (d.v.at (t.val*b+j.val)) (p.val*c+s.val) * val (coeff d.z c t k))) *
            T s p := by
        simp only [u,v,Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro p _
        apply Finset.sum_congr rfl
        intro s _
        ring
      simp only [kmap,LinearMap.coe_mk,AddHom.coe_mk,firstArms,factor,bit_projRow,heq,
        Finset.mul_sum,Finset.sum_mul]
      rw [five_sum]
      simp only [mul_assoc]
    _ = _ := by
      simp only [hh,ite_mul,one_mul,zero_mul]
      rw [Finset.sum_eq_single q]
      · simp
      · intro p _ hp
        simp [hp]
      · simp

theorem quotient_grid {d : Data} {a b c e r : Nat} (hpos : 0 < a*b*c)
    (ho : checkOld d a b e r = true) (hp : checkProj d a b c e r = true) :
    GridSpan a b c r :=
  grid_of_checked_quotient hpos _ _ _ (kmap d) (ker_from_old ho) (projection_from_check hp)

#print axioms quotient_grid

end RectangularH3.QuotientBinary


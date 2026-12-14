import Mask
namespace Friedland.Binary

def selected (a b c r : ℕ) (P : Array Point) (s t k cols len op : ℕ) : Bool :=
  let d := a+(b+c)
  let w := a*(b*c)
  let f := row a b c P
  let q := mark f (r*d-s*d) (s*d) t
  let mask := geometric w (k*len)
  let g := fun i => f (((cols >>> (12*i))%4096)%(r*d))
  decide (s ≤ r ∧ 0<r*d) && sweep w mask (k*len)
    (groupRows w len g k 0 &&& (mask * keep w q)) op q

theorem selected_kernel (a b c r : ℕ) (P : Array Point) (s t k cols len op : ℕ)
    (hw : 0<a*(b*c)) (hc : selected a b c r P s t k cols len op=true)
    (v : Fin (a*(b*c)) → F) (hv : ((jac a b c r P).map (Int.castRingHom F)).mulVec v=0) :
    v=0 := by
  let w := a*(b*c)
  let d := a+(b+c)
  let f := row a b c P
  let q := mark f (r*d-s*d) (s*d) t
  have he (i : ℕ) (hi : i<r*d) : value v (f i)=0 := by
    refine Eq.trans ?_ (congrFun hv ⟨i,hi⟩)
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [coeff,Matrix.map_apply,jac,f,apply_ite,map_one,map_zero]
  simp only [selected,geo_eq _ _ hw,Bool.and_eq_true,decide_eq_true_eq,grouped] at hc
  obtain ⟨⟨hs,hm⟩,hc⟩ := hc
  have hl := Nat.mul_le_mul_right d hs
  let g := fun i => f (((cols >>> (12*i))%4096)%(r*d))
  have gl : ∀ i,g i<base w := fun i => row_lt a b c P _
  have hq : ∀ l : Fin w,q.testBit l.val=true → v l=0 :=
    mark_sound v f _ _ _ (fun j _ u => he j (by omega))
  have hm' (i : ℕ) (hi : i<k*len) : word w (line w (k*len)) i * keep w q < base w := by
    rw [w_line _ _ _ hw hi,one_mul]
    simp only [keep,Nat.shiftLeft_eq,one_mul]
    exact Nat.mod_lt _ (Nat.two_pow_pos _)
  funext l
  change v l=0
  cases hk : q.testBit l.val with
  | true => exact hq l hk
  | false =>
    refine sweep_sound v hw (k*len) (k*len) _ op q le_rfl ?_ hc l hk
    intro i hi
    have hi' : i<k*len := hi
    rw [w_and,w_mul _ _ _ _ hm' i hi',w_line _ _ _ hw hi',one_mul,
        row_at _ g gl _ _ _ hi',zero_add]
    exact kept v q _ hq (he _ (Nat.mod_lt _ hm))
end Friedland.Binary

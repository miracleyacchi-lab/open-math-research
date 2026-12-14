import Clip16
namespace Friedland.Binary.Clip16
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

def test (P : Array Point) (t cols op : ℕ) : Bool :=
  let f := row 11 16 16 P
  let q := mark f 688 2279 t
  let mask := geometric 2640 2170
  let g := fun i => clip (f (((cols >>> (12*i))%4096)%2967))
  marked q && sweep 2640 mask 2170
    (groupRows 2640 35 g 62 0 &&& (mask * keep 2640 (clip q))) op (clip q)

theorem value_zero {a b c r : ℕ} (P : Array Point)
    (v : Fin (a*(b*c)) → F) (hv : ((jac a b c r P).map (Int.castRingHom F)).mulVec v=0)
    (i : ℕ) (hi : i<r*(a+(b+c))) : value v (row a b c P i)=0 := by
  refine Eq.trans ?_ (congrFun hv ⟨i,hi⟩)
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [coeff,Matrix.map_apply,jac,apply_ite,map_one,map_zero]

theorem kernel (P : Array Point) (t cols op : ℕ) (hc : test P t cols op=true)
    (v : Fin 2816 → F) (hv : ((jac 11 16 16 69 P).map (Int.castRingHom F)).mulVec v=0) :
    v=0 := by
  let f := row 11 16 16 P
  let q := mark f 688 2279 t
  have he (i : ℕ) (hi : i<2967) : value v (f i)=0 :=
    value_zero (a:=11) (b:=16) (c:=16) (r:=69) P v hv i hi
  simp only [test,geo_eq 2640 2170 (by decide),Bool.and_eq_true,grouped] at hc
  obtain ⟨hmark,hc⟩ := hc
  let g := fun i => clip (f (((cols >>> (12*i))%4096)%2967))
  have gl : ∀ i,g i<base 2640 := fun _ => small _
  have hq : ∀ l : Fin 2816,q.testBit l.val=true → v l=0 :=
    mark_sound v f _ _ _ (fun j _ u => he j (by omega))
  have hclip : ∀ i : Fin 2640,(clip q).testBit i.val=true → (v ∘ embed) i=0 := by
    intro i hi
    rw [at_bit] at hi
    exact hq _ hi
  have hm (i : ℕ) (hi : i<2170) :
      word 2640 (line 2640 2170) i * keep 2640 (clip q) < base 2640 := by
    rw [w_line _ _ _ (by decide) hi,one_mul]
    exact trunc_lt _ _
  funext l
  change v l=0
  rcases cover q hmark l with hk|⟨k,rfl⟩
  · exact hq l hk
  cases hh : (clip q).testBit k.val with
  | true => exact hclip k hh
  | false =>
    refine sweep_sound (v ∘ embed) (by decide) 2170 2170 _ op (clip q) le_rfl ?_ hc k hh
    intro i hi
    rw [w_and,w_mul _ _ _ _ hm i hi,w_line _ _ _ (by decide) hi,one_mul,
        row_at 2640 g gl (62*35) 0 i hi]
    apply kept _ _ _ hclip
    unfold g
    rw [clipped_value v q _ hmark hq]
    exact he _ (Nat.mod_lt _ (by decide))
end Friedland.Binary.Clip16

import PivotSteps
namespace Friedland.Binary.Wide
set_option maxHeartbeats 1700000
variable {w : ℕ}
def sweep (w mask : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, used => used == (1 <<< w) - 1
  | m+1, x, ops, used =>
    let j := ops % 16777216
    if j < w then
      (word w x 0).testBit j &&
      sweep w mask m (clean w mask x j >>> w) (ops >>> 24) (used ||| (1 <<< j))
    else sweep w mask m (x >>> w) (ops >>> 24) used

theorem sweep_sound (v : Fin w → F) (hw : 0<w) (M m x ops used : ℕ) (hm : m ≤ M)
    (hx : ∀ i,i<m → Ok v used (word w x i))
    (hc : sweep w (line w M) m x ops used=true) :
    ∀ k : Fin w,used.testBit k.val=false → v k=0 := by
  induction m generalizing x ops used with
  | zero =>
    have he : used = (1 <<< w)-1 := eq_of_beq hc
    intro k hk
    simp [he,Nat.shiftLeft_eq,Nat.testBit_two_pow_sub_one,k.isLt] at hk
  | succ m ih =>
    rw [sweep] at hc
    split at hc
    next hj =>
      obtain ⟨hp,ht⟩ := Bool.and_eq_true_iff.mp hc
      have hr := hx 0 (by omega)
      apply solve_pivot v used (word w x 0) hr _ hj hp
      refine ih _ _ _ (by omega) ?_ ht
      intro i hi
      rw [← w_step,w_clean _ _ _ _ _ hw (by omega) hj]
      exact insert_ok v _ _ _ hr (hx (i+1) (by omega)) _ hp
    next =>
      refine ih _ _ _ (by omega) ?_ hc
      intro i hi
      rw [← w_step]
      exact hx (i+1) (by omega)

def mark (f : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0,_,_ => 0
  | d+1,s,t =>
    let e := 1 <<< (t % 16777216)
    (if f s == e then e else 0) ||| mark f d (s+1) (t >>> 24)

theorem mark_sound {w : ℕ} (v : Fin w → F) (f : ℕ → ℕ) (d s t : ℕ)
    (hv : ∀ j, s ≤ j → j < s+d → value v (f j)=0) (k : Fin w)
    (h : (mark f d s t).testBit k.val=true) : v k=0 := by
  induction d generalizing s t with
  | zero => simp [mark] at h
  | succ d ih =>
    simp only [mark,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with h|h
    · split at h
      next he =>
        have hs := hv s le_rfl (by omega)
        rw [eq_of_beq he] at hs
        simp only [Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow,decide_eq_true_eq] at h
        simp only [Nat.shiftLeft_eq,one_mul,h,value,coeff,Nat.testBit_two_pow,
          decide_eq_true_eq,Fin.val_inj] at hs
        simpa using hs
      next => simp at h
    · exact ih (s+1) _ (fun j l u => hv j (by omega) (by omega)) h

def selected (a b c r : ℕ) (P : Array Point) (s t k cols len op : ℕ) : Bool :=
  let d := a+(b+c)
  let w := a*(b*c)
  let f := row a b c P
  let q := mark f (r*d-s*d) (s*d) t
  let mask := geometric w (k*len)
  let g := fun i => f (((cols >>> (24*i))%16777216)%(r*d))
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
  let g := fun i => f (((cols >>> (24*i))%16777216)%(r*d))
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

abbrev State := ℕ × ℕ × ℕ

def advance (w mask : ℕ) : ℕ → State → Option State
  | 0, z => some z
  | n+1, (x,ops,used) =>
    let j := ops % 16777216
    if j < w then
      if (word w x 0).testBit j then
        advance w mask n (clean w mask x j >>> w,ops >>> 24,used ||| (1 <<< j))
      else none
    else advance w mask n (x >>> w,ops >>> 24,used)

def pass (w mask n : ℕ) (z : State) : Bool := sweep w mask n z.1 z.2.1 z.2.2

theorem append (w mask n m : ℕ) (z t : State)
    (h : advance w mask n z=some t) (ht : pass w mask m t=true) :
    pass w mask (n+m) z=true := by
  induction n generalizing z with
  | zero =>
    simp only [advance,Option.some.injEq] at h
    rw [zero_add,h]
    exact ht
  | succ n ih =>
    obtain ⟨x,op,u⟩ := z
    simp only [Nat.succ_add,pass,sweep]
    rw [advance] at h
    by_cases hj : op % 16777216 < w
    · simp only [hj,↓reduceIte] at h ⊢
      split at h
      next hp =>
        apply Bool.and_eq_true_iff.mpr
        exact ⟨hp,ih _ h⟩
      next => contradiction
    · simp only [hj,↓reduceIte] at h ⊢
      exact ih _ h

def start (a b c r : ℕ) (P : Array Point) (s t k cols len op : ℕ) : State :=
  let d := a+(b+c)
  let w := a*(b*c)
  let f := row a b c P
  let q := mark f (r*d-s*d) (s*d) t
  let mask := geometric w (k*len)
  let g := fun i => f (((cols >>> (24*i))%16777216)%(r*d))
  (groupRows w len g k 0 &&& (mask * keep w q),op,q)

theorem select (a b c r : ℕ) (P : Array Point) (s t k cols len op : ℕ)
    (hs : s≤r ∧ 0<r*(a+(b+c)))
    (h : pass (a*(b*c)) (geometric (a*(b*c)) (k*len)) (k*len)
      (start a b c r P s t k cols len op)=true) :
    selected a b c r P s t k cols len op=true :=
  Bool.and_eq_true_iff.mpr ⟨decide_eq_true hs,h⟩

end Friedland.Binary.Wide

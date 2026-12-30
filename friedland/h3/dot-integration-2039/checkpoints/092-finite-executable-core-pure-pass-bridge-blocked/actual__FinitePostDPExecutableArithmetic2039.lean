import FiniteRankEnumeration2039

/-! SOURCE-ONLY executable arithmetic transport. Actual rate/L/DP equalities
    must be kernel-proved in the bridge before any computed certificate is used.
    No fresh geometric claim and no enumeration result. -/
namespace RectangularH3.DotFiniteCoverage2039

def LNumeric2039 (a b : Nat) : Nat := a+b-2

def rateNumeric2039 (a b : Nat) :=
  let v := 10*b/a
  if a≤24 then
    if 35≤v then 299 else if 30≤v then 277 else if 22≤v then 263 else
    if 20≤v then 255 else if 18≤v then 250 else if 15≤v then 230 else
    if 12≤v then 212 else 181
  else
    if 30≤v then 329 else if 25≤v then 322 else if 22≤v then 309 else
    if 20≤v then 295 else if 18≤v then 290 else if 15≤v then 267 else
    if 12≤v then 238 else 195


/-- Rank endpoint formulas after the exact original/selected raw AST audit.
    `Upper=(a-1)*(b-1)` and each complete equality remain explicit kernel
    obligations in the bridge. -/
def rankLowNumeric2039 (a b r : Nat) : Nat :=
  max (b+1) ((r-1)*LNumeric2039 a b/(a*b-r+1)+1)

def rankHighNumeric2039 (a b r : Nat) : Nat :=
  min ((a-1)*(b-1)-1) (r*LNumeric2039 a b/(a*b-r))

def endpointNumeric2039 (x : RankRow2039) : Bool := decide
  (rankLowNumeric2039 x.a x.b x.r ≤ rankHighNumeric2039 x.a x.b x.r ∧
   LNumeric2039 x.a x.b + 5 ≤ rankHighNumeric2039 x.a x.b x.r)

/-- Arithmetic necessity only after membership in the literal rate range.
    FA keeps both conditional gates; FB uses 25≤a and 16≤a. -/
abbrev OldArithmeticNumeric2039 (a b r : Nat) : Prop :=
  (12≤a → 44≤b → (16≤a ∨ 4*(a*b-r+1)≤a*b) → 3*LNumeric2039 a b<a*b-r) ∧
  (25≤a ∨ 2*LNumeric2039 a b≤a*b-r → a*b*rateNumeric2039 a b<1000*(a*b-r))

def oldArithmeticNumeric2039 (x : RankRow2039) : Bool :=
  decide (OldArithmeticNumeric2039 x.a x.b x.r)

/-- Exact source copy of the three pure DP29 definitions, apart from names
    and Nat notation. Their actual selected originals are compared by kernel
    definitional equality in the bridge, not by numerical tests. -/
def dpScanNumeric2039 (n:Nat) (p:Nat→Bool) : Bool := Nat.rec true (fun j ok=>Bool.and ok (p j)) n
def dpLaneNumeric2039 (a b c r k w i : Nat) : Bool :=
  let j := (Nat.mod (Nat.sub (Nat.add i a) 1) a)
  let mi := (Nat.sub (Nat.div (Nat.mul (Nat.add i 1) r) a) (Nat.div (Nat.mul i r) a))
  let mj := (Nat.sub (Nat.div (Nat.mul (Nat.add j 1) r) a) (Nat.div (Nat.mul j r) a))
  let d := (Nat.sub (Nat.sub (Nat.div (Nat.mul (Nat.add i 2) r) a) (Nat.div (Nat.mul i r) a)) b)
  let e := (Nat.sub (Nat.add mj mi) b)
  let g := (Nat.add i k)
  let mg := (Nat.sub (Nat.div (Nat.mul (Nat.add g 1) r) a) (Nat.div (Nat.mul g r) a))
  let mp := (Nat.sub (Nat.div (Nat.mul g r) a) (Nat.div (Nat.mul (Nat.sub g 1) r) a))
  let mn := (Nat.sub (Nat.div (Nat.mul (Nat.add g 2) r) a) (Nat.div (Nat.mul (Nat.add g 1) r) a))
  let u := (Nat.mod (Nat.shiftRight w (Nat.mul 11 i)) 2048)
  let v := (Nat.mod (Nat.shiftRight w (Nat.mul 11 j)) 2048)
  let q := (Nat.div u d)
  let sr := (Nat.mod u d)
  let ss := (Nat.mod v e)
  let pi := (Nat.sub mi q)
  let qi := (Nat.div (Nat.sub (Nat.add u d) 1) d)
  let qj := (Nat.div (Nat.sub (Nat.add v e) 1) e)
  let pc := (Nat.sub mi qi)
  let pd := (Nat.sub mj qj)
  let ell := (Nat.sub c (Nat.add mg mp))
  let h := (Nat.sub b mg)
  let need := (Nat.add (Nat.add (Nat.sub (Nat.mul pi (Nat.add d 1)) sr) v) qj)
  let vol := (Nat.mul h ell)
  let cap := (Nat.sub (Nat.sub (Nat.sub (Nat.sub r mg) mp) pi) qj)
  let de := (Nat.sub vol need)
  (Bool.and (Nat.ble 2 d) (Bool.and (Nat.ble (Nat.succ d) h) (Bool.and (Nat.ble (Nat.succ d) (Nat.sub b mn)) (Bool.and (Nat.ble (Nat.add h 3) pc) (Bool.and (Bool.or (Nat.beq sr 0) (Nat.ble (Nat.sub (Nat.mul 2 d) sr) pc)) (Bool.and (Nat.ble (Nat.add mp mg) c) (Bool.and (Nat.ble (Nat.succ qj) ell) (Bool.and (Nat.ble (Nat.mul pi (Nat.add d 1)) (Nat.mul h (Nat.sub ell qj))) (Bool.and (Nat.ble need vol) (Bool.and (Bool.or (Bool.and (Nat.beq ss 0) (Nat.ble (Nat.mul (Nat.sub a 3) h) de)) (Bool.and (Bool.not (Nat.beq ss 0)) (Bool.and (Nat.ble (Nat.add (Nat.mul (Nat.sub a 4) h) pd) de) (Nat.ble (Nat.add pd (Nat.mul (Nat.sub h (Nat.sub pd (Nat.sub e ss))) ell)) de)))) (Nat.ble de cap)))))))))))
def dpFastNumeric2039 (a b c k w : Nat) : Bool :=
  let r:=(Nat.div (Nat.sub (Nat.add (Nat.add (Nat.add (Nat.mul (Nat.mul a b) c) a) b) c) 3) (Nat.sub (Nat.add (Nat.add a b) c) 2))
  Bool.and (Bool.and (Nat.ble 13 a) (Bool.and (Nat.ble 2 k) (Nat.ble k 4))) (dpScanNumeric2039 a (dpLaneNumeric2039 a b c r k w))

/-- Independent finite table format. A witness is, as in the actual checker,
    a (shift, packed digit integer) pair. Lookup may be arbitrarily incomplete. -/
def ExecutableDPWitness2039 := RankRow2039 → Option (Nat × Nat)

def dpHitNumeric2039 (wit : ExecutableDPWitness2039) (x : RankRow2039) : Bool :=
  match wit x with
  | none => false
  | some (k,w) => decide (13≤x.a ∧ 2≤k ∧ k≤4) &&
      dpFastNumeric2039 x.a x.b (rankHighNumeric2039 x.a x.b x.r) k w

/-- Small slice only. `keep` is ANY additional filter; use the constant-true
    filter unless necessity for actual rows is independently proved. The
    consumer must supply necessity. No true residual equality is asserted. -/
def executableResidualSlice2039 (keep : RankRow2039 → Bool) (wit : ExecutableDPWitness2039)
    (rCap a b : Nat) : List RankRow2039 :=
  (((closedRange2039 (rowRankLow2039 a b) (rowRankHigh2039 rCap a b)).map
      fun r => (⟨a,b,r⟩ : RankRow2039)).filter
      (fun x => endpointNumeric2039 x && keep x)).filter
      (fun x => !(dpHitNumeric2039 wit x))

theorem mem_executableResidualSlice2039 (keep : RankRow2039 → Bool) (wit : ExecutableDPWitness2039)
    {a b r rCap : Nat} (cap : r≤rCap) (area : a*b<2*r) (high : 3*b<a*b-r)
    (endpoint : endpointNumeric2039 ⟨a,b,r⟩ = true)
    (old : keep ⟨a,b,r⟩ = true)
    (nonhit : dpHitNumeric2039 wit ⟨a,b,r⟩ = false) :
    (⟨a,b,r⟩ : RankRow2039) ∈ executableResidualSlice2039 keep wit rCap a b := by
  have hd : a*b/2 < r := (Nat.div_lt_iff_lt_mul (by decide : 0<2)).mpr
    (by simpa [Nat.mul_comm] using area)
  have lo : rowRankLow2039 a b≤r := by unfold rowRankLow2039; omega
  have hi : r≤rowRankHigh2039 rCap a b := by
    unfold rowRankHigh2039
    exact Nat.le_min.mpr ⟨cap,by omega⟩
  unfold executableResidualSlice2039
  exact List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨List.mem_map.mpr
    ⟨r,mem_closedRange2039.mpr ⟨lo,hi⟩,rfl⟩,by simp [endpoint,old]⟩,by simp [nonhit]⟩

/-- Local packed certificates may supply any Nat-valued checker and any proof
    consumer. Kernel-verified List.all on a SMALL slice alone is sufficient.
    Computation does not generate any geometric assumption. -/
theorem all_slice_rows2039 {P : RankRow2039 → Prop} (check keep : RankRow2039 → Bool)
    (wit : ExecutableDPWitness2039) {rCap a b : Nat}
    (sound : ∀ x, check x=true → P x)
    (cert : (executableResidualSlice2039 keep wit rCap a b).all check = true) :
    ∀ x ∈ executableResidualSlice2039 keep wit rCap a b, P x := by
  intro x hx
  exact sound x ((List.all_eq_true.mp cert) x hx)

end RectangularH3.DotFiniteCoverage2039

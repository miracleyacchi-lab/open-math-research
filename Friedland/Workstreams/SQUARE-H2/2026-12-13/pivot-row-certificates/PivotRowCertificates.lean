import ResearchVerification.Friedland.SquareH2.SimplifiedSubmissionSparseReplayChunks

/-! Only the selected pivot rows are certified. Each is derived from
an actual original row by a list of previously certified operations.
Unselected intermediate rows need not be computed or stored. -/
namespace ResearchVerification.Friedland.SquareH2.PivotRowCertificates

open SparseReplay1009 SparseReplayChunks
open scoped BigOperators

structure Witness (n : ℕ) where
  p : Pivot n
  reduced : Row n
  uses : List ℕ

/-- Untrusted uses may omit operations. Soundness requires only that
every row actually used has already been certified. -/
def derive {n : ℕ} (prior : List (Witness n)) :
    Row n → List ℕ → Option (Row n)
  | r,[] => some r
  | r,i::is =>
    match pick prior i with
    | none => none
    | some w => derive prior (clear w.p w.reduced r) is

theorem derive_sound {n : ℕ} (prior : List (Witness n))
    (v : Fin n → F) (hp : ∀ w ∈ prior,value v w.reduced=0)
    (r s : Row n) (uses : List ℕ)
    (hr : value v r=0) (h : derive prior r uses=some s) :
    value v s=0 := by
  induction uses generalizing r with
  | nil =>
    have he : r=s := Option.some.inj h
    subst s
    exact hr
  | cons i is ih =>
    cases hw : pick prior i with
    | none => simp [derive,hw] at h
    | some w =>
      have H : derive prior (clear w.p w.reduced r) is=some s := by
        simpa only [derive,hw] using h
      exact ih _ (clear_sound w.p w.reduced r v
        (hp w (pick_mem prior i w hw)) hr) H

def checkAt {n : ℕ} (origin : ℕ → Option (Row n))
    (ws : List (Witness n)) (i : ℕ) : Bool :=
  if hi : i < ws.length then
    let w := ws[i]
    match origin w.p.row with
    | none => false
    | some r => decide (derive (ws.take i) r w.uses=some w.reduced)
  else true

/-- Prove all retained equations are necessary by induction on the
length of the already checked prefix. No numeric output is trusted. -/
theorem all_sound {n : ℕ} (origin : ℕ → Option (Row n))
    (ws : List (Witness n)) (v : Fin n → F)
    (ho : ∀ i r,origin i=some r → value v r=0)
    (h : ∀ i < ws.length,checkAt origin ws i=true) :
    ∀ w ∈ ws,value v w.reduced=0 := by
  have H (j : ℕ) (hj : j ≤ ws.length) :
      ∀ w ∈ ws.take j,value v w.reduced=0 := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hj' : j < ws.length := by omega
      have hprev := ih (by omega)
      let w := ws[j]
      have hc := h j hj'
      unfold checkAt at hc
      rw [dif_pos hj'] at hc
      change (match origin w.p.row with
        | none => false
        | some r => decide (derive (ws.take j) r w.uses=some w.reduced))=true at hc
      have hw : value v w.reduced=0 := by
        cases he : origin w.p.row with
        | none => simp only [he,Bool.false_eq_true] at hc
        | some r =>
          rw [he] at hc
          exact derive_sound _ v hprev r w.reduced w.uses
            (ho _ _ he) (of_decide_eq_true hc)
      intro u hu
      rw [List.take_succ_eq_append_getElem hj'] at hu
      rcases List.mem_append.mp hu with hu|hu
      · exact hprev u hu
      · have he : u=w := List.mem_singleton.mp hu
        rwa [he]
  simpa only [List.take_length] using H ws.length le_rfl

def triangular {n : ℕ} : List (Witness n) → Bool
  | [] => true
  | w::ws => decide ((coeff w.p.col w.reduced : F)≠0) &&
      (allowed w.p (ws.map Witness.p) w.reduced && triangular ws)

theorem triangular_sound {n : ℕ} (ws : List (Witness n))
    (v : Fin n → F) (hs : ∀ w ∈ ws,value v w.reduced=0)
    (ht : triangular ws=true) :
    ∀ j ∈ (ws.map Witness.p).map Pivot.col,v j=0 := by
  let : Fact (Nat.Prime 1009) := ⟨SparseReplay1009.prime1009⟩
  induction ws with
  | nil => simp
  | cons w ws ih =>
    change (decide ((coeff w.p.col w.reduced : F)≠0) &&
        (allowed w.p (ws.map Witness.p) w.reduced && triangular ws))=true at ht
    obtain ⟨hn,ht⟩ := Bool.and_eq_true_iff.mp ht
    obtain ⟨ha,ht⟩ := Bool.and_eq_true_iff.mp ht
    have hz := ih (fun u hu => hs u (List.mem_cons_of_mem _ hu)) ht
    have hp := hs w List.mem_cons_self
    have hrow : ∀ t ∈ w.reduced,t.1≠w.p.col → v t.1=0 := by
      intro t ht hne
      have J := of_decide_eq_true (List.all_eq_true.mp ha t ht)
      exact hz t.1 (J.resolve_left hne)
    rw [value_only v w.reduced w.p.col hrow] at hp
    have hw := (mul_eq_zero.mp hp).resolve_left (of_decide_eq_true hn)
    intro j hj
    change j ∈ w.p.col :: (ws.map Witness.p).map Pivot.col at hj
    rcases List.mem_cons.mp hj with he|he
    · rwa [he]
    · exact hz j he

/-- Form only the requested actual original row, not the entire matrix. -/
def origin {r n : ℕ} (A : Matrix (Fin r) (Fin n) ℤ) (i : ℕ) : Option (Row n) :=
  if hi : i < r then some (prune (List.ofFn (fun j => (j,A ⟨i,hi⟩ j))))
  else none

theorem origin_sound {r n : ℕ} (A : Matrix (Fin r) (Fin n) ℤ)
    (v : Fin n → F) (hv : (A.map (Int.castRingHom F)).mulVec v=0)
    (i : ℕ) (row : Row n) (h : origin A i=some row) :
    value v row=0 := by
  by_cases hi : i < r
  · have he : prune (List.ofFn (fun j => (j,A ⟨i,hi⟩ j)))=row := by
      exact Option.some.inj (by simpa only [origin,dif_pos hi] using h)
    rw [← he,value_prune,value_ofFn]
    exact congrFun hv ⟨i,hi⟩
  · simp [origin,hi] at h

theorem kernel_zero {r n : ℕ} (A : Matrix (Fin r) (Fin n) ℤ)
    (ws : List (Witness n))
    (h : ∀ i < ws.length,checkAt (origin A) ws i=true)
    (ht : triangular ws=true) (hc : cover (ws.map Witness.p)=true)
    (v : Fin n → F) (hv : (A.map (Int.castRingHom F)).mulVec v=0) :
    v=0 := by
  have hs := all_sound (origin A) ws v (origin_sound A v hv) h
  have H := triangular_sound ws v hs ht
  funext j
  exact H j (of_decide_eq_true (List.all_eq_true.mp hc j (List.mem_finRange j)))

/-- Independent finite row checks are bundled in blocks of eight. -/
def blockOK {n : ℕ} (orig : ℕ → Option (Row n))
    (ws : List (Witness n)) (b : ℕ) : Bool :=
  (List.range 8).all (fun j => checkAt orig ws (8*b+j))

theorem rows_of_blocks {n : ℕ} (orig : ℕ → Option (Row n))
    (ws : List (Witness n))
    (h : ∀ b < (ws.length+7)/8,blockOK orig ws b=true) :
    ∀ i < ws.length,checkAt orig ws i=true := by
  intro i hi
  have hb : i/8 < (ws.length+7)/8 := by omega
  have H := List.all_eq_true.mp (h (i/8) hb) (i%8)
    (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  rwa [Nat.div_add_mod] at H

#print axioms derive_sound
#print axioms all_sound
#print axioms kernel_zero
#print axioms rows_of_blocks

end ResearchVerification.Friedland.SquareH2.PivotRowCertificates

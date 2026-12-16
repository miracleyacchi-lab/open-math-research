import WideSplice40
import EchoForestBank39

/-! Geometric data for inserting two rows. The old finite index set
is carried along: no fresh matrix, no post-splice oracle. -/
namespace RectangularH3.Wide29.Forest39.Splice
noncomputable section

structure Drawing (E K W : Type) (q : ℕ) where
  B : Frame (Fin 2) E K q
  t : E → ℕ
  z : K → ℤ
  σ : W → E × K
  c : K
  two : K
  three : K
  back : K
  n : ℕ
  wire : Fin 2 → E
  pre : E
  lo : 15 ≤ n
  hi : n+15 < q
  tb : ∀ e, 4 ≤ t e ∧ t e+9 ≤ q
  zb : ∀ k, -11 ≤ z k ∧ z k ≤ 10
  zc : z c = 0
  ztwo : z two = 2
  zthree : z three = 3
  zback : z back = -2
  tw : ∀ i, t (wire i)+2=n+i.val
  tp : t pre+3=n
  p : ∀ r, B.p r = -(r.val : ZMod q)
  u : ∀ e, B.U e = (t e : ZMod q)
  col : ∀ k, B.C k = (z k : ZMod q)
  cuts : ∀ e k, free (arm σ) e k →
    (t e < n ↔ (t e : ℤ)+z k < n) ∨
    (k=two ∧ ∃ i, e=wire i) ∨ (k=three ∧ e=pre)
  xc : ∀ r i, B.x r (wire i)=1
  xp : ∀ r, B.x r pre=1
  wc : ∀ r, B.w r c=1
  wt : ∀ r, B.w r two=1
  wh : ∀ r, B.w r three=r.val+1
  wb : ∀ r, B.w r back=r.val+1
  vf : ∀ r (h : ℕ), h≤n+1 → n≤h+2 → B.v r (h : ZMod q)=1

abbrev Entry (W : Type) := W ⊕ (Fin 2 ⊕ (Fin 2 ⊕ (Fin 2 ⊕ Fin 2)))

namespace Drawing
variable {E K W : Type} {q : ℕ} (D : Drawing E K W q)

def extra : E ⊕ Fin 2 → ℕ :=
  Sum.elim (fun e => push D.n (D.t e)) (fun i => D.n+i.val)

def rows : Entry W → (E ⊕ Fin 2) × K
  | .inl u => (.inl (D.σ u).1, (D.σ u).2)
  | .inr (.inl i) => (.inl (D.wire i), D.three)
  | .inr (.inr (.inl i)) => (.inr i,D.c)
  | .inr (.inr (.inr (.inl i))) => (.inr i,D.two)
  | .inr (.inr (.inr (.inr i))) => (.inr i,D.back)

def insertV (r : Fin 2) (h : ZMod (q+2)) : ℂ :=
  if h.val<D.n then D.B.v r (h.val : ZMod q)
  else if h.val<D.n+2 then 1 else D.B.v r ((h.val-2 : ℕ) : ZMod q)

def A : Frame (Fin 2) (E ⊕ Fin 2) K (q+2) where
  p := fun r => -(r.val : ZMod (q+2))
  U := fun e => (D.extra e : ZMod (q+2))
  C := fun k => (D.z k : ZMod (q+2))
  x := fun r => Sum.elim (D.B.x r) (fun _ => 1)
  v := D.insertV
  w := D.B.w

theorem keep (e : E) (k : K) (h : free (arm D.rows) (.inl e) k) :
    free (arm D.σ) e k ∨ (k=D.three ∧ ∃ i, e=D.wire i) := by
  obtain ⟨u,h⟩ := (active D.rows _ _).mp h
  rcases u with u|i|i|i|i
  · left
    exact (active D.σ _ _).mpr ⟨u,by
      simp only [rows,Prod.mk.injEq,Sum.inl.injEq] at h
      exact Prod.ext h.1 h.2⟩
  · right
    simp only [rows,Prod.mk.injEq,Sum.inl.injEq] at h
    exact ⟨h.2.symm,i,h.1.symm⟩
  all_goals simp [rows] at h

theorem fresh (i : Fin 2) (k : K) (h : free (arm D.rows) (.inr i) k) :
    k=D.c ∨ k=D.two ∨ k=D.back := by
  obtain ⟨u,h⟩ := (active D.rows _ _).mp h
  rcases u with u|j|j|j|j <;> simp [rows] at h
  · exact .inl h.2.symm
  · exact .inr (.inl h.2.symm)
  exact .inr (.inr h.2.symm)

theorem extra_bounds (e : E ⊕ Fin 2) : 4≤D.extra e ∧ D.extra e+9≤q+2 := by
  have h := D.hi
  have l := D.lo
  rcases e with e|i
  · have := D.tb e
    simp only [extra,Sum.elim_inl,push]
    split <;> omega
  simp only [extra,Sum.elim_inr]
  omega

theorem inserted (r : Fin 2) (h : ℕ) (u : h≤D.n+3) (v : D.n≤h+2) :
    D.insertV r (h : ZMod (q+2))=1 := by
  have := D.hi
  rw [insertV,ZMod.val_natCast_of_lt (show h<q+2 by omega)]
  split
  · exact D.vf _ _ (by omega) v
  split
  · rfl
  exact D.vf _ _ (by omega) (by omega)

#print axioms keep
#print axioms fresh
#print axioms inserted
end Drawing
end
end RectangularH3.Wide29.Forest39.Splice


/-! Preservation of the three and only three transversal possibilities.
The old right wire is the new auxiliary source. -/
namespace RectangularH3.Wide29.Forest39.Splice.Drawing
noncomputable section
variable {E K W : Type} {q : ℕ} (D : Drawing E K W q)

theorem old_low (e : E) (k : K) (h : free (arm D.σ) e k) (u : D.t e<D.n) :
    (D.t e : ℤ)+D.z k≤(D.n : ℤ)+1 := by
  rcases D.cuts e k h with f|⟨rfl,i,rfl⟩|⟨rfl,rfl⟩
  · have := f.mp u
    omega
  · rw [D.ztwo]
    have := D.tw i
    omega
  rw [D.zthree]
  have := D.tp
  omega

theorem old_high (e : E) (k : K) (h : free (arm D.σ) e k) (u : D.n≤D.t e) :
    (D.n : ℤ)≤(D.t e : ℤ)+D.z k := by
  rcases D.cuts e k h with f|⟨rfl,i,rfl⟩|⟨rfl,rfl⟩
  · exact le_of_not_gt (fun v => (not_lt_of_ge u) (f.mpr v))
  · have := D.tw i
    omega
  have := D.tp
  omega

theorem third_pre : D.extra (.inl (D.wire 1))+3=D.n+2 := by
  have := D.tw 1
  simp only [extra,Sum.elim_inl,push]
  split <;> omega

theorem cuts_next (e : E ⊕ Fin 2) (k : K) (h : free (arm D.rows) e k) :
    (D.extra e < D.n+2 ↔ (D.extra e : ℤ)+D.z k < ((D.n+2 : ℕ) : ℤ)) ∨
    (k=D.two ∧ ∃ i : Fin 2, e=.inr i) ∨ (k=D.three ∧ e=.inl (D.wire 1)) := by
  rcases e with e|i
  · rcases D.keep e k h with f|⟨rfl,j,rfl⟩
    · left
      simp only [extra,Sum.elim_inl,push]
      split
      · have := D.old_low e k f (by assumption)
        omega
      have := D.old_high e k f (by omega)
      omega
    by_cases u : j=1
    · exact .inr (.inr ⟨rfl,by rw [u]⟩)
    left
    have := D.tw j
    simp only [extra,Sum.elim_inl,push,D.zthree]
    split <;> omega
  rcases D.fresh i k h with rfl|rfl|rfl
  · left
    simp only [extra,Sum.elim_inr,D.zc]
    omega
  · exact .inr (.inl ⟨rfl,i,rfl⟩)
  left
  simp only [extra,Sum.elim_inr,D.zback]
  omega

def rise : Drawing (E ⊕ Fin 2) K (Entry W) (q+2) where
  B := D.A
  t := D.extra
  z := D.z
  σ := D.rows
  c := D.c
  two := D.two
  three := D.three
  back := D.back
  n := D.n+2
  wire := Sum.inr
  pre := .inl (D.wire 1)
  lo := by have := D.lo; omega
  hi := by have := D.hi; omega
  tb := D.extra_bounds
  zb := D.zb
  zc := D.zc
  ztwo := D.ztwo
  zthree := D.zthree
  zback := D.zback
  tw := by intro i; simp only [extra,Sum.elim_inr]; omega
  tp := D.third_pre
  p := fun _ => rfl
  u := fun _ => rfl
  col := fun _ => rfl
  cuts := D.cuts_next
  xc := fun _ _ => rfl
  xp := fun r => D.xc r 1
  wc := D.wc
  wt := D.wt
  wh := D.wh
  wb := D.wb
  vf := fun r h a b => D.inserted r h (by omega) (by omega)

#print axioms cuts_next
#print axioms rise
end
end RectangularH3.Wide29.Forest39.Splice.Drawing

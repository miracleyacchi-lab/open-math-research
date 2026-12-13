import ResearchVerification.Friedland.SquareH2.TorusAnchor13_258Input

/-! Direct evaluation of the original torus local/stacked entries.
The original global coefficients and matrix order are unchanged.
Symbolic entry equality is required before any fast check is used. -/
namespace ResearchVerification.Friedland.SquareH2.TorusAnchor13_258

open Matrix HeadCoreFactorPort

def fastX : Point 126 13 4 → Fin 13 → ℤ
  | .inl (b,t),i => pureValue b.val t.val i.val
  | .inr t,i => read base.marks 25 t.val i.val

def fastY : Point 126 13 4 → Axis 126 6 → ℤ
  | .inl (b,t),.inl (c,j) =>
      if b=c then pureValue b.val t.val (13+j.val) else 0
  | .inl (b,t),.inr j => pureValue b.val t.val (15+j.val)
  | .inr _,.inl _ => 0
  | .inr t,.inr j => read base.marks 25 t.val (13+j.val)

def fastZ : Point 126 13 4 → Axis 126 6 → ℤ
  | .inl (b,t),.inl (c,j) =>
      if b=c then pureValue b.val t.val (21+j.val) else 0
  | .inl (b,t),.inr j => pureValue b.val t.val (23+j.val)
  | .inr _,.inl _ => 0
  | .inr t,.inr j => read base.marks 25 t.val (19+j.val)

theorem fastX_eq (t : Point 126 13 4) (i : Fin 13) :
    X (h:=6) data t i=fastX t i := by
  rcases t with ⟨b,t⟩|t
  · change read data.pure 29 (b.val*13+t.val) i.val=_
    exact pure_read b t ⟨i.val,by have hi := i.isLt; omega⟩
  · rfl

theorem fastY_eq (t : Point 126 13 4) (j : Axis 126 6) :
    Y data t j=fastY t j := by
  rcases t with ⟨b,t⟩|t <;> rcases j with ⟨c,j⟩|j
  · change (if b=c then read data.pure 29 (b.val*13+t.val) (13+j.val)
      else 0) = (if b=c then pureValue b.val t.val (13+j.val) else 0)
    by_cases he : b=c
    · simp only [if_pos he]
      exact pure_read b t ⟨13+j.val,by have hj := j.isLt; omega⟩
    · simp only [if_neg he]
  · change read data.pure 29 (b.val*13+t.val) (15+j.val)=_
    exact pure_read b t ⟨15+j.val,by have hj := j.isLt; omega⟩
  · rfl
  · rfl

theorem fastZ_eq (t : Point 126 13 4) (j : Axis 126 6) :
    Z data t j=fastZ t j := by
  rcases t with ⟨b,t⟩|t <;> rcases j with ⟨c,j⟩|j
  · change (if b=c then read data.pure 29 (b.val*13+t.val) (21+j.val)
      else 0) = (if b=c then pureValue b.val t.val (21+j.val) else 0)
    by_cases he : b=c
    · simp only [if_pos he]
      exact pure_read b t ⟨21+j.val,by have hj := j.isLt; omega⟩
    · simp only [if_neg he]
  · change read data.pure 29 (b.val*13+t.val) (23+j.val)=_
    exact pure_read b t ⟨23+j.val,by have hj := j.isLt; omega⟩
  · rfl
  · rfl

def fastEntry (j : Row 13 126 6) (c : Col 13 126 6 4) : ℤ :=
  match c with
  | (t,.inl i) => if i=j.1 then fastY t j.2.1*fastZ t j.2.2 else 0
  | (t,.inr (.inl u)) => if u=j.2.1 then fastX t j.1*fastZ t j.2.2 else 0
  | (t,.inr (.inr v)) => if v=j.2.2 then fastX t j.1*fastY t j.2.1 else 0

theorem fastEntry_eq (j : Row 13 126 6) (c : Col 13 126 6 4) :
    entry data j c=fastEntry j c := by
  rcases c with ⟨t,i|u|v⟩ <;>
    simp only [entry,fastEntry,fastX_eq,fastY_eq,fastZ_eq]

def fastLocal (b : Fin 126) :
    Matrix (Fin (nl 13 6 4)) (Fin (nb 13 6+nc 13 6)) ℤ :=
  fun u j => fastEntry (localAt b j) (localEq b (leCode.symm u))

theorem local_fast_eq (b : Fin 126) :
    localMatrix (a:=13) (h:=6) (k:=4) data b=fastLocal b := by
  funext u j
  exact fastEntry_eq _ _

theorem local_family_fast_eq :
    localMatrix (a:=13) (q:=126) (h:=6) (k:=4) data=fastLocal :=
  funext local_fast_eq

#print axioms fastX_eq
#print axioms fastY_eq
#print axioms fastZ_eq
#print axioms fastEntry_eq
#print axioms local_fast_eq
#print axioms local_family_fast_eq
end ResearchVerification.Friedland.SquareH2.TorusAnchor13_258

import ResearchVerification.Friedland.SquareH2.TorusAnchor13_258Input

/-! Exact direct coefficient lookup for the retained torus cross
matrix. The proof uses the original factor and index definitions;
no equality is accepted from a numerical audit alone. In particular
the concrete checker need not expand the 47502-entry global array. -/
namespace ResearchVerification.Friedland.SquareH2.TorusAnchor13_258

open Matrix HeadCoreFactorPort

theorem directX (b : Fin 126) (t i : Fin 13) :
    X (a:=13) (q:=126) (h:=6) (k:=4) data (.inl (b,t)) i =
      pureValue b.val t.val i.val := by
  change read data.pure 29 (b.val*13+t.val) i.val = _
  exact pure_read b t ⟨i.val,by have h := i.isLt; omega⟩

theorem directY (b : Fin 126) (t : Fin 13) (u : Fin 2) :
    Y (a:=13) (q:=126) (h:=6) (k:=4) data (.inl (b,t)) (.inl (b,u)) =
      pureValue b.val t.val (13+u.val) := by
  change (if b=b then read data.pure 29 (b.val*13+t.val) (13+u.val)
    else 0)=pureValue b.val t.val (13+u.val)
  rw [if_pos rfl]
  exact pure_read b t ⟨13+u.val,by have h := u.isLt; omega⟩

theorem directZ (b : Fin 126) (t : Fin 13) (v : Fin 2) :
    Z (a:=13) (q:=126) (h:=6) (k:=4) data (.inl (b,t)) (.inl (b,v)) =
      pureValue b.val t.val (21+v.val) := by
  change (if b=b then read data.pure 29 (b.val*13+t.val) (21+v.val)
    else 0)=pureValue b.val t.val (21+v.val)
  rw [if_pos rfl]
  exact pure_read b t ⟨21+v.val,by have h := v.isLt; omega⟩

/-- A literal 52×52 cross matrix, with precisely the original
xeCode/xrCode row and column order. -/
def directCross (b c : Fin 126) : Matrix (Fin (nx 13)) (Fin (nx 13)) ℤ :=
  fun r s =>
    let (t,arm) := (xeCode (a:=13)).symm r
    let (i,u,v) := (xrCode (a:=13)).symm s
    match arm with
    | .inl j => if j=v then
        pureValue b.val t.val i.val*pureValue b.val t.val (13+u.val)
      else 0
    | .inr j => if j=u then
        pureValue c.val t.val i.val*pureValue c.val t.val (21+v.val)
      else 0

theorem cross_direct_eq (b c : Fin 126) :
    crossMatrix (a:=13) (h:=6) (k:=4) data b c=directCross b c := by
  ext r s
  rcases hr : (xeCode (a:=13)).symm r with ⟨t,arm⟩
  rcases hs : (xrCode (a:=13)).symm s with ⟨i,u,v⟩
  rcases arm with j|j
  · simp [crossMatrix,crossAt,crossEq,entry,directCross,hr,hs,directX,directY]
  · simp [crossMatrix,crossAt,crossEq,entry,directCross,hr,hs,directX,directZ]

#print axioms directX
#print axioms directY
#print axioms directZ
#print axioms cross_direct_eq
end ResearchVerification.Friedland.SquareH2.TorusAnchor13_258

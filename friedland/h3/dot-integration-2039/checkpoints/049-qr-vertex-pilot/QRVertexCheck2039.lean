import V24Exclusion1134

/-!
Exact witness for the old convex test. Avoid reducing the well-founded
minimumV recursion in decide+kernel; one positive local minimizer and
two adjacent inequalities suffice by the already accepted convex lemmas.
-/
namespace FAHall2039
open RectangularH3.AppendixV
set_option Elab.async false

def vertexOK2039 (f:Nat→Int) (l r v:Nat):Bool :=
  decide (r<l ∨ (l≤v ∧ v≤r ∧ 0<f v ∧
    (l<v→f v≤f (v-1)) ∧ (v<r→f v≤f (v+1))))

theorem vertexOK_positive2039 {f:Nat→Int} {l r v:Nat}
    (hf:convexV f) (ok:vertexOK2039 f l r v=true) :
    ∀ i,l≤i→i≤r→0<f i := by
  unfold vertexOK2039 at ok
  rcases of_decide_eq_true ok with empty|⟨vl,vr,pos,left,right⟩
  · intro i il ir
    omega
  · intro i il ir
    by_cases h:i<v
    · have hb:f v≤f (v-1):=left (by omega)
      have hv:(v-1)+1=v := by omega
      have low:=leftV hf (show i≤v-1 by omega) (by rwa [hv] : f (v-1+1)≤f (v-1))
      rw [hv] at low
      omega
    · by_cases eq:i=v
      · rwa [eq]
      · have low:=rightV hf (show v≤i by omega) (right (by omega))
        omega

def qrVertexLocalOK2039 (b l E c r t k w v:Nat):Bool :=
  let m:=l-w
  let δ:=deltaV b m w t
  let lo:=loV l E c r w δ
  let hi:=hiV l E t w
  let f:=faceV t k m w E c r (B115 b k m w) (E+2-2*l)
  vertexOK2039 f lo hi v

theorem qrVertexLocal_spec2039 {b l E c r t k w v:Nat}
    (ok:qrVertexLocalOK2039 b l E c r t k w v=true) :
    checkV b l E c r t k w=true := by
  apply (checkV_exact b l E c r t k w).mpr
  exact vertexOK_positive2039 (convexFaceV _ _ _ _ _ _ _ _ _) ok

def qrScanVertexOK2039 (b l E c r t k:Nat) (vs:List Nat):Bool :=
  decide (vs.length=l-1) &&
  (List.range (l-1)).all fun i=>qrVertexLocalOK2039 b l E c r t k (i+1) vs[i]!

theorem qrScanVertex_spec2039 {b l E c r t k:Nat} {vs:List Nat}
    (ok:qrScanVertexOK2039 b l E c r t k vs=true) :
    scanV b l E c r t k (l-1)=true := by
  unfold qrScanVertexOK2039 at ok
  obtain ⟨_,hs⟩:=Bool.and_eq_true_iff.mp ok
  unfold scanV
  exact List.all_eq_true.mpr fun i hi =>
    qrVertexLocal_spec2039 (List.all_eq_true.mp hs i hi)

#print axioms vertexOK_positive2039
#print axioms qrVertexLocal_spec2039
#print axioms qrScanVertex_spec2039
end FAHall2039

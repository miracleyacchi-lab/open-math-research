import SeedAssembly


/-! Coordinates of one unscaled template. The finite checker can first
certify the three short factor tables, then form any desired entry using
two table lookups and one multiplication in the residue field. -/
namespace ResearchVerification.Friedland.SquareH2.PivotWitness.LocalData
open Matrix LiteralParameterGlue HeadCoreFiniteKernel
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 8000
variable {a q h k n:ℕ}

structure Values (a h k:ℕ) where
  x : Fin a ⊕ Fin k → Fin a → ℕ
  y : Fin a ⊕ Fin k → LA h → ℕ
  z : Fin a ⊕ Fin k → LA h → ℕ

def pointAt (b:Fin q) (t:Fin a ⊕ Fin k) : Point q a k :=
  Sum.elim (fun i => .inl (b,i)) Sum.inr t

def Fits (D:Data F a q h k) (b:Fin q) (A:Values a h k) : Prop :=
  (∀ t i,D.x (pointAt b t) i=(A.x t i:F)) ∧
  (∀ t j,Y D (pointAt b t) (axisAt b j)=(A.y t j:F)) ∧
  (∀ t j,Z D (pointAt b t) (axisAt b j)=(A.z t j:F))

def get (A:Values a h k) (v:LR a h) : LE a h k → ℕ
  | .inl (t,.inl i) =>
      if i=v.1 then A.y (.inl t) v.2.1*A.z (.inl t) v.2.2%1009 else 0
  | .inl (t,.inr (.inl j)) =>
      if j=v.2.1 then A.x (.inl t) v.1*A.z (.inl t) v.2.2%1009 else 0
  | .inl (t,.inr (.inr j)) =>
      if j=v.2.2 then A.x (.inl t) v.1*A.y (.inl t) v.2.1%1009 else 0
  | .inr (t,.inl j) =>
      if Sum.inl j=v.2.1 then A.x (.inr t) v.1*A.z (.inr t) v.2.2%1009 else 0
  | .inr (t,.inr j) =>
      if Sum.inl j=v.2.2 then A.x (.inr t) v.1*A.y (.inr t) v.2.1%1009 else 0

theorem get_entry (D:Data F a q h k) (b:Fin q) (A:Values a h k) (hf:Fits D b A)
    (v:LR a h) (e:LE a h k) :
    LiteralParameterGlue.entry D (v.1,axisAt b v.2.1,axisAt b v.2.2) (localEq b e) =
      (get A v e:F) := by
  obtain ⟨hx,hy,hz⟩:=hf
  have hi:=@axisAt_injective q h b
  have h0 (j:Fin 2) (l:LA h) :
      (Sum.inl (b,j):Axis q h)=axisAt b l ↔ Sum.inl j=l:=by
    change axisAt b (.inl j)=axisAt b l ↔ _
    exact hi.eq_iff
  have hp (j l:LA h) : axisAt b j=axisAt b l ↔ j=l:=hi.eq_iff
  rcases e with ⟨t,i|j|j⟩|⟨t,j|j⟩
  · simp only [get,localEq,LiteralParameterGlue.entry]
    rw [show Y D (.inl (b,t)) (axisAt b v.2.1)=_ from hy (.inl t) v.2.1,
      show Z D (.inl (b,t)) (axisAt b v.2.2)=_ from hz (.inl t) v.2.2]
    split <;> simp [ZMod.natCast_mod]
  · simp only [get,localEq,LiteralParameterGlue.entry,hp,X]
    rw [show D.x (.inl (b,t)) v.1=_ from hx (.inl t) v.1,
      show Z D (.inl (b,t)) (axisAt b v.2.2)=_ from hz (.inl t) v.2.2]
    split <;> simp [ZMod.natCast_mod]
  · simp only [get,localEq,LiteralParameterGlue.entry,hp,X]
    rw [show D.x (.inl (b,t)) v.1=_ from hx (.inl t) v.1,
      show Y D (.inl (b,t)) (axisAt b v.2.1)=_ from hy (.inl t) v.2.1]
    split <;> simp [ZMod.natCast_mod]
  · simp only [get,localEq,LiteralParameterGlue.entry,h0,X]
    rw [show D.x (.inr t) v.1=_ from hx (.inr t) v.1,
      show Z D (.inr t) (axisAt b v.2.2)=_ from hz (.inr t) v.2.2]
    split <;> simp [ZMod.natCast_mod]
  · simp only [get,localEq,LiteralParameterGlue.entry,h0,X]
    rw [show D.x (.inr t) v.1=_ from hx (.inr t) v.1,
      show Y D (.inr t) (axisAt b v.2.1)=_ from hy (.inr t) v.2.1]
    split <;> simp [ZMod.natCast_mod]

theorem local_entry (D:Data F a q h k) (b:Fin q) (A:Values a h k) (hf:Fits D b A)
    (v:LR a h) (e:LE a h k) :
    localMatrix D b (leCode e) (localCode.symm v)=(get A v e:F) := by
  unfold localMatrix localAt
  rw [Equiv.apply_symm_apply,Equiv.symm_apply_apply]
  exact get_entry D b A hf v e
#print axioms local_entry
end
end ResearchVerification.Friedland.SquareH2.PivotWitness.LocalData

namespace ResearchVerification.Friedland.SquareH2.PivotWitness.LocalData
open Matrix LiteralParameterGlue HeadCoreFiniteKernel
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 8000
variable {a q h k n:ℕ}

def gathered (h seed:ℕ) (r:Fin n) (hk:k≤a) : Values a h k :=
  let v:Fin a→ℕ→ℕ:=fun t j =>
    Jump.fast seed (2*k*h+(r.val*a+t.val)*(a+2*(h+2))+j)
  { x:=fun t i => Sum.elim (fun u => v u i.val)
      (fun j => if i=Fin.castLE hk j then 1 else 0) t
    y:=fun t j => Sum.elim (fun u => v u (a+axisCode j))
      (fun i => Sum.elim (fun _ => 0) (fun l:Fin h => Jump.fast seed (i.val*h+l.val)) j) t
    z:=fun t j => Sum.elim (fun u => v u (a+(h+2)+axisCode j))
      (fun i => Sum.elim (fun _ => 0) (fun l:Fin h => Jump.fast seed (k*h+i.val*h+l.val)) j) t }

theorem gathered_fits (seed:ℕ) (hn:0<n) (hnq:n≤q) (hk:k≤a) (r:Fin n)
    (hb:2*k*h+n*a*(a+2*(h+2))<2^20) :
    Fits (input a q h k n seed hn hk) (rep hnq r) (gathered h seed r hk) := by
  have hd (l:ℕ) (hl:l+1<2^20) : draw seed l=Jump.fast seed l :=
    Jump.draw_eq lcg (fun _ => rfl) (fun _ _ => rfl) seed _ hl
  have hv (t:Fin a) (j:ℕ) (hj:j<a+2*(h+2)) :
      draw seed (2*k*h+(r.val*a+t.val)*(a+2*(h+2))+j)=
        Jump.fast seed (2*k*h+(r.val*a+t.val)*(a+2*(h+2))+j):=by
    apply hd
    have hu:=Nat.mul_le_mul_right a r.isLt
    rw [Nat.succ_mul] at hu
    have hm:=Nat.mul_le_mul_right (a+2*(h+2)) (show r.val*a+t.val+1≤n*a by omega)
    rw [Nat.succ_mul] at hm
    omega
  have hy (i:Fin k) (l:Fin h) : draw seed (i.val*h+l.val)=Jump.fast seed (i.val*h+l.val):=by
    apply hd
    have := Nat.mul_le_mul_right h i.isLt
    rw [Nat.succ_mul] at this
    rw [Nat.mul_assoc 2 k h] at hb
    omega
  have hz (i:Fin k) (l:Fin h) : draw seed (k*h+i.val*h+l.val)=Jump.fast seed (k*h+i.val*h+l.val):=by
    apply hd
    have := Nat.mul_le_mul_right h i.isLt
    rw [Nat.succ_mul] at this
    rw [Nat.mul_assoc 2 k h] at hb
    omega
  refine ⟨?_,?_,?_⟩
  · rintro (t|t) i
    · simp [pointAt,input,mapData,factors,slot_rep,gathered,hv t i.val (by omega)]
    · by_cases hi:i=Fin.castLE hk t <;> simp [pointAt,input,mapData,factors,gathered,hi]
  · rintro (t|t) (j|j)
    · simp [pointAt,input,mapData,factors,slot_rep,gathered,Y,axisAt,axisCode,hv t (a+j.val) (by omega)]
    · simp [pointAt,input,mapData,factors,slot_rep,gathered,Y,axisAt,axisCode,hv t (a+(2+j.val)) (by omega)]
    · simp [pointAt,gathered,Y,axisAt]
    · simp [pointAt,input,mapData,factors,gathered,Y,axisAt,hy]
  · rintro (t|t) (j|j)
    · simp [pointAt,input,mapData,factors,slot_rep,gathered,Z,axisAt,axisCode,hv t (a+(h+2)+j.val) (by omega)]
    · simp [pointAt,input,mapData,factors,slot_rep,gathered,Z,axisAt,axisCode,
        hv t (a+(h+2)+(2+j.val)) (by omega)]
    · simp [pointAt,gathered,Z,axisAt]
    · simp [pointAt,input,mapData,factors,gathered,Z,axisAt,hz]
#print axioms gathered_fits
end
end ResearchVerification.Friedland.SquareH2.PivotWitness.LocalData

/-! Exact border and central row restrictions for the template products. -/
namespace ResearchVerification.Friedland.SquareH2.PivotWitness.LocalData
open Matrix LiteralParameterGlue HeadCoreFiniteKernel
noncomputable section
set_option maxHeartbeats 2700000
set_option maxRecDepth 7200
variable {a q h k n l:ℕ}

def borderTable (A:Values a h k) (r:Fin l→LE a h k) :
    Matrix (Fin l) (Fin (nb a h)) F :=
  fun i j => (get A (localPartition (.inl (brCode.symm j))) (r i):F)

def centerTable (A:Values a h k) (r:Fin l→LE a h k) :
    Matrix (Fin l) (Fin (nc a h)) F :=
  fun i j => (get A (localPartition (.inr (crCode.symm j))) (r i):F)

theorem template_slices (D:Data F a q h k) (b:Fin q) (A:Values a h k) (hf:Fits D b A)
    (r:Fin l→LE a h k) :
    (border (b:=nb a h) (c:=nc a h) (localMatrix D b)).submatrix
       (fun i => leCode (r i)) id = borderTable A r ∧
    (center (b:=nb a h) (c:=nc a h) (localMatrix D b)).submatrix
       (fun i => leCode (r i)) id = centerTable A r := by
  have he (e:LE a h k) (t:Fin (nb a h+nc a h)) :
      localMatrix D b (leCode e) t=(get A (localCode t) e:F):=by
    simpa only [Equiv.symm_apply_apply] using local_entry D b A hf (localCode t) e
  constructor
  · ext i j
    simp only [border,borderTable,Matrix.submatrix_apply,id_eq,he]
    simp [localCode]
  · ext i j
    simp only [center,centerTable,Matrix.submatrix_apply,id_eq,he]
    simp [localCode]

theorem template_certificate (seed:ℕ) (hn:0<n) (hnq:n≤q) (hk:k≤a) (t:Fin n)
    (hb:2*k*h+n*a*(a+2*(h+2))<2^20) (r:Fin l→LE a h k) :
    let D:=input a q h k n seed hn hk
    let M:=localMatrix D (rep hnq t)
    let A:=gathered h seed t hk
    (border (b:=nb a h) (c:=nc a h) M).submatrix
      (fun i => leCode (r i)) id=borderTable A r ∧
    (center (b:=nb a h) (c:=nc a h) M).submatrix
      (fun i => leCode (r i)) id=centerTable A r :=
  template_slices _ _ _ (gathered_fits seed hn hnq hk t hb) r
#print axioms template_certificate
end
end ResearchVerification.Friedland.SquareH2.PivotWitness.LocalData

/-! The border and central products can be certified directly on the
small factor tables. No occurrence of the ambient tensor matrix is
evaluated by the arithmetic checker. -/
namespace ResearchVerification.Friedland.SquareH2.PivotWitness.LocalData
open Matrix LiteralParameterGlue HeadCoreFiniteKernel
open _root_.Friedland.Word.Sparse _root_.Friedland.Word.Numeric
noncomputable section
set_option maxHeartbeats 3600000
set_option maxRecDepth 8000
variable {a q h k n r:ℕ}

theorem computed_template (seed:ℕ) (hn:0<n) (hnq:n≤q) (hk:k≤a) (t:Fin n)
    (hb:2*k*h+n*a*(a+2*(h+2))<2^20) (hsize:nb a h≤262144)
    (p:Fin (nb a h)→LE a h k) (j:Fin r→LE a h k)
    (S:Matrix (Fin r) (Fin (nc a h)) F)
    (A V H X X' Y Y':Array ℕ)
    (ha:borderTable (gathered h seed t hk) p=mat (nb a h) A)
    (hx:decode (nb a h) (fun i:Fin (nb a h) => X[i.val]?.getD 0)=borderTable (gathered h seed t hk) p)
    (hx':decode (nc a h) (fun i:Fin (nb a h) => X'[i.val]?.getD 0)=centerTable (gathered h seed t hk) p)
    (hy:borderTable (gathered h seed t hk) j= -rectangle r (nb a h) Y)
    (hy':centerTable (gathered h seed t hk) j-S= -rectangle r (nc a h) Y')
    (hv:check (nb a h) A V=true)
    (hu:productCheck r (nb a h) (nb a h) H X Y=true)
    (hw:productCheck r (nb a h) (nc a h) H X' Y'=true) :
    let D:=input a q h k n seed hn hk
    let M:=localMatrix D (rep hnq t)
    LocalProducts (border (b:=nb a h) (c:=nc a h) M) (center (b:=nb a h) (c:=nc a h) M)
      (fun i => leCode (p i)) (fun i => leCode (j i)) S := by
  obtain ⟨h₁,h₂⟩:=template_certificate seed hn hnq hk t hb p
  obtain ⟨h₃,h₄⟩:=template_certificate seed hn hnq hk t hb j
  exact Mark.local_certificate _ _ _ _ _ A V H X X' Y Y' hsize (h₁.trans ha)
    (hx.trans h₁.symm) (hx'.trans h₂.symm) (h₃.trans hy)
    ((congrArg (fun M => M-S) h₄).trans hy') hv hu hw
#print axioms computed_template
end
end ResearchVerification.Friedland.SquareH2.PivotWitness.LocalData

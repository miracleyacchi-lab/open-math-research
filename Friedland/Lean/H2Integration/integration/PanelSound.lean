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
  unfold LiteralParameterGlue.localMatrix LiteralParameterGlue.localAt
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

/-! A row which is a rank-one array on the long axis needs one
short table and a scalar per slice. All coordinates of a slice are
multiplied in one integer operation. The representative may be
unreduced until the final comparison. -/
namespace Friedland.Word.Plane
open Multiplication Sparse Numeric
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000
variable {a w : ℕ}

def join (w:ℕ) : (a:ℕ) → (Fin a → ℕ) → ℕ
  | 0,_ => 0
  | n+1,f => f 0 % B^w+B^w*join w n (fun i => f i.succ)

theorem digit_div (x k:ℕ) : digit x k=x/B^k%B:=by
  rw [digit,Nat.shiftRight_eq_div_pow,B,pow_mul]

theorem digit_join (f:Fin a→ℕ) (i:Fin a) (j:Fin w) :
    digit (join w a f) (i.val*w+j.val)=digit (f i) j.val:=by
  induction a with
  | zero => exact i.elim0
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      simp only [join,Fin.val_zero,zero_mul,zero_add,digit_div]
      rw [← Nat.mod_mul_right_div_self,← pow_succ]
      have hd:B^(j.val+1)∣B^w:=pow_dvd_pow _ j.isLt
      rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left hd _),
        Nat.add_zero,Nat.mod_mod, Nat.mod_mod_of_dvd _ hd,pow_succ,Nat.mod_mul_right_div_self]
    | succ i =>
      have hd : (join w (n+1) f)/B^w=join w n (fun i=> f i.succ):=by
        rw [join,Nat.add_mul_div_left _ _ (pow_pos base_pos _),
          Nat.div_eq_of_lt (Nat.mod_lt _ (pow_pos base_pos _)),Nat.zero_add]
      rw [Fin.val_succ,Nat.succ_mul,Nat.add_right_comm,add_comm _ w,
        digit_div,pow_add,← Nat.div_div_eq_div_mul,hd,← digit_div]
      exact ih _ _

def tensor (x:Fin a→ℕ) (y:Fin w→ℕ) : ℕ :=
  let t:=pack w (fun j => y j%1009)
  join w a (fun i => (x i%1009)*t)

theorem digit_tensor (x:Fin a→ℕ) (y:Fin w→ℕ) (i:Fin a) (j:Fin w) :
    digit (tensor x y) (i.val*w+j.val)=(x i%1009)*(y j%1009):=by
  have bd (t:Fin w) : y t%1009<B:=lt_trans (Nat.mod_lt _ (by decide:0<1009)) (by decide)
  simp only [tensor,digit_join]
  rw [digit_mul _ _ w _ _ j.isLt,digit_pack _ _ bd]
  intro k hk
  rw [show k=(⟨k,hk⟩:Fin w).val from rfl,digit_pack _ _ bd]
  exact lt_of_le_of_lt (Nat.mul_le_mul
    (Nat.le_of_lt_succ (Nat.mod_lt _ (by decide:0<1009)))
    (Nat.le_of_lt_succ (Nat.mod_lt _ (by decide:0<1009)))) (by decide)

#print axioms digit_tensor
end Friedland.Word.Plane

namespace Friedland.Word.Plane
open Multiplication Sparse Numeric
set_option maxHeartbeats 3000000
set_option maxRecDepth 7100
variable {a w:ℕ}

def compareLane (m r neg out:ℕ) : Bool :=
  let d:=r+neg
  d == out+1009*(((d-out)/1009) &&& lanes m 1023)

def Small (w x:ℕ) : Prop := ∀ j:Fin w,digit x j.val≤1023

theorem lane_small (w x:ℕ) : Small w (x &&& lanes w 1023):=by
  intro j
  rw [digit_and,repeated,digit_pack _ _ (by intro;decide)]
  exact Nat.and_le_right

theorem target_value (w x:ℕ) (j:Fin w) :
    digit (targetBits x 0 w) j.val=entry x j.val:=by
  rw [target_pack,digit_pack _ _ _ j,zero_add]
  intro i
  exact lt_trans (Nat.mod_lt _ (by decide:0<1009)) (by decide)

theorem target_small (w x:ℕ) : Small w (targetBits x 0 w):=by
  intro j
  rw [target_value]
  unfold entry
  exact le_trans (Nat.le_of_lt_succ (Nat.mod_lt _ (by decide:0<1009))) (by decide)

theorem zero_small (w:ℕ) : Small w 0:=by
  intro j
  rw [digit_zero_word]
  exact Nat.zero_le _

theorem compare_lane (x:Fin a→ℕ) (y:Fin w→ℕ) (neg out:ℕ)
    (hn:Small (a*w) neg) (ho:Small (a*w) out)
    (hc:compareLane (a*w) (tensor x y) neg out=true)
    (i:Fin a) (j:Fin w) :
    (x i:F)*(y j:F)+(digit neg (i.val*w+j.val):F)=(digit out (i.val*w+j.val):F) := by
  have ht (l:Fin (a*w)) : digit (tensor x y) l.val≤1008*1008:=by
    obtain ⟨⟨s,t⟩,rfl⟩:=(finProdFinEquiv : Fin a × Fin w ≃ Fin (a*w)).surjective l
    have he:(finProdFinEquiv (s,t)).val=s.val*w+t.val:=by simp [finProdFinEquiv,Nat.mul_comm,Nat.add_comm]
    rw [he,digit_tensor]
    exact Nat.mul_le_mul (Nat.le_of_lt_succ (Nat.mod_lt _ (by decide:0<1009)))
      (Nat.le_of_lt_succ (Nat.mod_lt _ (by decide:0<1009)))
  let u:=((tensor x y+neg-out)/1009) &&& lanes (a*w) 1023
  have hu:Small (a*w) u:=lane_small _ _
  have h:tensor x y+neg=out+1009*u:=eq_of_beq hc
  have hl:i.val*w+j.val<a*w:=by
    have hs:=Nat.mul_le_mul_right w i.isLt
    rw [Nat.succ_mul] at hs
    omega
  have h₁ (l:ℕ) (h₀:l<a*w) : digit (tensor x y) l + digit neg l<B :=
    lt_of_le_of_lt (Nat.add_le_add (ht ⟨l,h₀⟩) (hn ⟨l,h₀⟩)) (by decide)
  have h₂ (l:ℕ) (h₀:l<a*w) : digit out l + 1009*digit u l<B :=
    lt_of_le_of_lt (Nat.add_le_add (ho ⟨l,h₀⟩) (Nat.mul_le_mul_left _ (hu ⟨l,h₀⟩))) (by decide)
  have hx:=congrArg (fun z=>digit z (i.val*w+j.val)) h
  rw [digit_add _ _ _ h₁ _ hl,digit_tensor,digit_ax _ _ _ _ h₂ _ hl] at hx
  have hz:=congrArg (fun z:ℕ => (z:F)) hx
  simpa only [Nat.cast_add,Nat.cast_mul,ZMod.natCast_mod,ZMod.natCast_self,zero_mul,add_zero] using hz
#print axioms compare_lane
end Friedland.Word.Plane

namespace ResearchVerification.Friedland.SquareH2.PivotWitness.LocalData
open Matrix LiteralParameterGlue HeadCoreFiniteKernel
open _root_.Friedland.Word _root_.Friedland.Word.Plane _root_.Friedland.Word.Numeric
noncomputable section
set_option maxHeartbeats 2700000
set_option maxRecDepth 7000
variable {a h k u w:ℕ}

def axisX (A:Values a h k) : LE a h k → Fin a → ℕ
  | .inl (_,.inl i) => fun s => if i=s then 1 else 0
  | .inl (t,.inr _) => A.x (.inl t)
  | .inr (t,_) => A.x (.inr t)

def planeYZ (A:Values a h k) (v:LA h × LA h) : LE a h k → ℕ
  | .inl (t,.inl _) => A.y (.inl t) v.1 * A.z (.inl t) v.2
  | .inl (t,.inr (.inl j)) => if j=v.1 then A.z (.inl t) v.2 else 0
  | .inl (t,.inr (.inr j)) => if j=v.2 then A.y (.inl t) v.1 else 0
  | .inr (t,.inl j) => if Sum.inl j=v.1 then A.z (.inr t) v.2 else 0
  | .inr (t,.inr j) => if Sum.inl j=v.2 then A.y (.inr t) v.1 else 0

theorem get_split (A:Values a h k) (e:LE a h k) (s:Fin a) (v:LA h × LA h) :
    (get A (s,v) e:F)=(axisX A e s:F)*(planeYZ A v e:F):=by
  rcases e with ⟨t,i|j|j⟩|⟨t,j|j⟩ <;>
    simp only [axisX,planeYZ,get] <;> split <;> simp [ZMod.natCast_mod]

abbrev width (h:ℕ) := 2*(2+h)+h*2
def outer (h:ℕ) (j:Fin (width h)) : LA h × LA h :=
  match finSumFinEquiv.symm (show Fin (2*(2+h)+h*2) from j) with
  | .inl l => (.inl (finProdFinEquiv.symm l).1, laCode.symm (finProdFinEquiv.symm l).2)
  | .inr l => (.inr (finProdFinEquiv.symm l).1,.inl (finProdFinEquiv.symm l).2)

def inner (h:ℕ) (j:Fin (h*h)) : LA h × LA h :=
  (.inr (finProdFinEquiv.symm j).1,.inr (finProdFinEquiv.symm j).2)

def panel (A:Values a h k) (e:LE a h k) (axis:Fin w→LA h × LA h) :=
  tensor (axisX A e) (fun j => planeYZ A (axis j) e)

def table (A:Values a h k) (r:Fin u→LE a h k) (axis:Fin w→LA h × LA h) :
    Matrix (Fin u) (Fin (a*w)) F :=
  fun i l=> (get A ((finProdFinEquiv.symm l).1,axis (finProdFinEquiv.symm l).2) (r i):F)

theorem outer_table (A:Values a h k) (r:Fin u→LE a h k) :
    borderTable A r=table A r (outer h):=by
  ext i t
  obtain ⟨⟨x,⟨j,l⟩|⟨j,l⟩⟩,rfl⟩:=brCode.surjective t
  all_goals simp only [borderTable,table,Equiv.symm_apply_apply]
  · change (get A (x,.inl j,l) (r i):F) = (get A
      ((finProdFinEquiv.symm (finProdFinEquiv (x,(finSumFinEquiv (.inl
        (finProdFinEquiv (j,laCode l))) : Fin (width h))))).1,
        outer h (finProdFinEquiv.symm (finProdFinEquiv (x,(finSumFinEquiv (.inl
        (finProdFinEquiv (j,laCode l))) : Fin (width h))))).2) (r i):F)
    simp only [Equiv.symm_apply_apply,outer]
  · change (get A (x,.inr j,.inl l) (r i):F) = (get A
      ((finProdFinEquiv.symm (finProdFinEquiv (x,(finSumFinEquiv (.inr
        (finProdFinEquiv (j,l))) : Fin (width h))))).1,
        outer h (finProdFinEquiv.symm (finProdFinEquiv (x,(finSumFinEquiv (.inr
        (finProdFinEquiv (j,l))) : Fin (width h))))).2) (r i):F)
    simp only [Equiv.symm_apply_apply,outer]

theorem inner_table (A:Values a h k) (r:Fin u→LE a h k) :
    centerTable A r=table A r (inner h):=by
  ext i t
  obtain ⟨⟨x,j,l⟩,rfl⟩:=crCode.surjective t
  simp only [centerTable,table,Equiv.symm_apply_apply]
  change (get A (x,.inr j,.inr l) (r i):F) = (get A
    ((finProdFinEquiv.symm (finProdFinEquiv (x,finProdFinEquiv (j,l)))).1,
      inner h (finProdFinEquiv.symm (finProdFinEquiv (x,finProdFinEquiv (j,l)))).2) (r i):F)
  simp only [Equiv.symm_apply_apply,inner]

theorem panel_entry (A:Values a h k) (r:Fin u→LE a h k) (axis:Fin w→LA h × LA h)
    (i:Fin u) (l:Fin (a*w)) (neg out:ℕ)
    (hn:Small (a*w) neg) (ho:Small (a*w) out)
    (hc:compareLane (a*w) (panel A (r i) axis) neg out=true) :
    table A r axis i l + (digit neg l.val:F)=(digit out l.val:F):=by
  obtain ⟨⟨s,t⟩,rfl⟩:=(finProdFinEquiv : Fin a × Fin w ≃ Fin (a*w)).surjective l
  have he:(finProdFinEquiv (s,t)).val=s.val*w+t.val:=by simp [finProdFinEquiv,Nat.mul_comm,Nat.add_comm]
  simp only [table,Equiv.symm_apply_apply,he,get_split]
  exact compare_lane _ (fun j=>planeYZ A (axis j) (r i)) _ _ hn ho hc s t

#print axioms panel_entry
end
end ResearchVerification.Friedland.SquareH2.PivotWitness.LocalData

namespace ResearchVerification.Friedland.SquareH2.PivotWitness.LocalData
open Matrix LiteralParameterGlue HeadCoreFiniteKernel
open _root_.Friedland.Word _root_.Friedland.Word.Plane _root_.Friedland.Word.Numeric
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 7500
variable {a h k u w:ℕ}

def RowsAgree (A:Values a h k) (r:Fin u→LE a h k) (axis:Fin w→LA h × LA h)
    (neg out:Fin u→ℕ):Prop :=
  ∀ i,compareLane (a*w) (panel A (r i) axis) (neg i) (out i)=true

def thin (w:ℕ) (V:Array ℕ) (i:Fin u) := targetBits (V[i.val]?.getD 0) 0 w
def wide (w:ℕ) (V:Array ℕ) (i:Fin u) := atRow V w i.val

theorem from_wide (A:Values a h k) (r:Fin u→LE a h k) (axis:Fin w→LA h × LA h)
    (X:Array ℕ) (hc:RowsAgree A r axis (fun _=>0) (wide (a*w) X)) :
    Sparse.decode (a*w) (fun i:Fin u => X[i.val]?.getD 0) = table A r axis := by
  ext i j
  have h:=panel_entry A r axis i j 0 (wide (a*w) X i) (zero_small _) (lane_small _ _) (hc i)
  rw [digit_zero_word,Nat.cast_zero,add_zero] at h
  simpa only [Sparse.decode,Sparse.row,Sparse.mask,wide,atRow,repeated] using h.symm

theorem from_thin (A:Values a h k) (r:Fin u→LE a h k) (axis:Fin w→LA h × LA h)
    (X:Array ℕ) (hc:RowsAgree A r axis (fun _=>0) (thin (a*w) X)) :
    table A r axis=rectangle u (a*w) X:=by
  ext i j
  have h:=panel_entry A r axis i j 0 (thin (a*w) X i) (zero_small _) (target_small _ _) (hc i)
  simpa only [thin,digit_zero_word,Nat.cast_zero,add_zero,target_value,rectangle] using h

theorem from_negative (A:Values a h k) (r:Fin u→LE a h k) (axis:Fin w→LA h × LA h)
    (Y:Array ℕ) (hc:RowsAgree A r axis (thin (a*w) Y) (fun _=>0)) :
    table A r axis= -rectangle u (a*w) Y:=by
  ext i j
  have h:=panel_entry A r axis i j (thin (a*w) Y i) 0 (target_small _ _) (zero_small _) (hc i)
  rw [thin,target_value,digit_zero_word,Nat.cast_zero] at h
  exact eq_neg_of_add_eq_zero_left h

theorem from_shift (A:Values a h k) (r:Fin u→LE a h k) (axis:Fin w→LA h × LA h)
    (Y S:Array ℕ) (hc:RowsAgree A r axis (thin (a*w) Y) (thin (a*w) S)) :
    table A r axis-rectangle u (a*w) S= -rectangle u (a*w) Y:=by
  ext i j
  have h:=panel_entry A r axis i j (thin (a*w) Y i) (thin (a*w) S i)
    (target_small _ _) (target_small _ _) (hc i)
  simp only [thin,target_value] at h
  rw [Matrix.sub_apply,Matrix.neg_apply]
  change table A r axis i j - (entry _ _ : F) = -(entry _ _ : F)
  rw [← h]
  rw [← sub_sub,sub_self,zero_sub]

#print axioms from_wide
#print axioms from_thin
#print axioms from_negative
#print axioms from_shift
end
end ResearchVerification.Friedland.SquareH2.PivotWitness.LocalData

/-! The concrete template obligations use five scalar row identities.
This lemma passes from these identities, the inverse check and the two
Schur products to the original local tangent statement. -/
namespace ResearchVerification.Friedland.SquareH2.PivotWitness.LocalData
open Matrix LiteralParameterGlue HeadCoreFiniteKernel
open _root_.Friedland.Word _root_.Friedland.Word.Plane _root_.Friedland.Word.Numeric
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 8400
variable {a h k q n r:ℕ}
theorem panel_certificate (seed:ℕ) (hn:0<n) (hnq:n≤q) (hk:k≤a) (t:Fin n)
    (hb:2*k*h+n*a*(a+2*(h+2))<2^20) (hsize:nb a h≤262144)
    (p:Fin (nb a h)→LE a h k) (j:Fin r→LE a h k)
    (C:Values a h k) (he:C=gathered h seed t hk)
    (S A V H X X' Y Y':Array ℕ)
    (ha:RowsAgree C p (outer h) (fun _=>0) (thin (nb a h) A))
    (hx:RowsAgree C p (outer h) (fun _=>0) (wide (nb a h) X))
    (hx':RowsAgree C p (inner h) (fun _=>0) (wide (nc a h) X'))
    (hy:RowsAgree C j (outer h) (thin (nb a h) Y) (fun _=>0))
    (hy':RowsAgree C j (inner h) (thin (nc a h) Y') (thin (nc a h) S))
    (hv:check (nb a h) A V=true)
    (hu:productCheck r (nb a h) (nb a h) H X Y=true)
    (hw:productCheck r (nb a h) (nc a h) H X' Y'=true) :
    let D:=input a q h k n seed hn hk
    let M:=localMatrix D (rep hnq t)
    LocalProducts (border (b:=nb a h) (c:=nc a h) M) (center (b:=nb a h) (c:=nc a h) M)
      (fun i => leCode (p i)) (fun i => leCode (j i)) (rectangle r (nc a h) S) := by
  subst C
  refine computed_template seed hn hnq hk t hb hsize p j _ A V H X X' Y Y' ?_ ?_ ?_ ?_ ?_ hv hu hw
  · rw [outer_table]
    exact from_thin _ _ _ A ha
  · rw [outer_table]
    exact from_wide _ _ _ X hx
  · rw [inner_table]
    exact from_wide _ _ _ X' hx'
  · rw [outer_table]
    exact from_negative _ _ _ Y hy
  · rw [inner_table]
    exact from_shift _ _ _ Y' S hy'
#print axioms panel_certificate
end
end ResearchVerification.Friedland.SquareH2.PivotWitness.LocalData

namespace ResearchVerification.Friedland.SquareH2.PivotWitness.LocalData
open LiteralParameterGlue _root_.Friedland.Word.Numeric
variable {a h k u w:ℕ}
instance (A:Values a h k) (r:Fin u→LE a h k) (axis:Fin w→LA h × LA h)
    (neg out:Fin u→ℕ) : Decidable (RowsAgree A r axis neg out) := by
  unfold RowsAgree
  infer_instance

theorem values_equal (A C:Values a h k)
    (hx:∀ i j,A.x i j=C.x i j)
    (hy:∀ i j,A.y i j=C.y i j)
    (hz:∀ i j,A.z i j=C.z i j) : A=C:=by
  have h₁:A.x=C.x:=funext fun i => funext (hx i)
  have h₂:A.y=C.y:=funext fun i => funext (hy i)
  have h₃:A.z=C.z:=funext fun i => funext (hz i)
  cases A
  cases C
  simp_all

def readFactors (a h k:ℕ) (data:Array ℕ) : Values a h k :=
  let read:=fun (t:Fin a ⊕ Fin k) (j:ℕ) =>
    entry (data[Sum.elim Fin.val (fun i => a+i.val) t]?.getD 0) j
  { x:=fun t i =>read t i.val
    y:=fun t j=>read t (a+axisCode j)
    z:=fun t j=>read t (a+(h+2)+axisCode j) }
#print axioms values_equal
end ResearchVerification.Friedland.SquareH2.PivotWitness.LocalData

import TemplateEntries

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

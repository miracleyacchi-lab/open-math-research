import FAV24IncidenceGraphKernelV2_2039
import FAV24IncidenceVandermonde2039
import FAV24IncidenceBaselineBoxesV2_2039
open RectangularH3 Matrix
open scoped BigOperators
namespace RectangularH3.FA2039S
noncomputable section
variable {b M f d k:Nat}

def incMomentTarget (hm:M≤b) (mass:f+d+1=M) (dk:d+1≤k) (fk:k-d-1≤f) :
 Fin k↪Fin b where
 toFun j:=⟨if j.val=0 then 0 else if j.val≤d then f+j.val else j.val-d,by
   have hj:=j.isLt
   split
   · omega
   · split <;> omega⟩
 inj' := by
   intro x y h
   have he:=congrArg Fin.val h
   change (if x.val=0 then 0 else if x.val≤d then f+x.val else x.val-d)=
     (if y.val=0 then 0 else if y.val≤d then f+y.val else y.val-d) at he
   have hx:=x.isLt
   have hy:=y.isLt
   apply Fin.ext
   repeat' first | omega | split at he

theorem incMomentTarget_lt (hm:M≤b) (mass:f+d+1=M) (dk:d+1≤k) (fk:k-d-1≤f)
 (j:Fin k) : (incMomentTarget hm mass dk fk j).val<M := by
 have hj:=j.isLt
 change (if j.val=0 then 0 else if j.val≤d then f+j.val else j.val-d)<M
 split
 · omega
 · split <;> omega

theorem incMomentTarget_low (hm:M≤b) (mass:f+d+1=M) (dk:d+1≤k) (fk:k-d-1≤f)
 (j:Fin k) (h:(incMomentTarget hm mass dk fk j).val≤f) :
 (incMomentTarget hm mass dk fk j).val<k-d := by
 have hj:=j.isLt
 change (if j.val=0 then 0 else if j.val≤d then f+j.val else j.val-d)≤f at h
 change (if j.val=0 then 0 else if j.val≤d then f+j.val else j.val-d)<k-d
 by_cases h0:j.val=0
 · rw [if_pos h0]
   omega
 · rw [if_neg h0] at h ⊢
   by_cases h1:j.val≤d
   · rw [if_pos h1] at h ⊢
     omega
   · rw [if_neg h1] at h ⊢
     omega

theorem incMomentTarget_zero (hm:M≤b) (mass:f+d+1=M) (dk:d+1≤k) (fk:k-d-1≤f)
 (p:Fin k) (hp:p.val=0) : (incMomentTarget hm mass dk fk p).val=0 := by
 change (if p.val=0 then 0 else if p.val≤d then f+p.val else p.val-d)=0
 simp [hp]
theorem incMomentTarget_high (hm:M≤b) (mass:f+d+1=M) (dk:d+1≤k) (fk:k-d-1≤f)
 (p:Fin k) (hp:0<p.val) (hd:p.val≤d) :
 f<(incMomentTarget hm mass dk fk p).val := by
 change f<(if p.val=0 then 0 else if p.val≤d then f+p.val else p.val-d)
 rw [if_neg (Nat.ne_of_gt hp),if_pos hd]
 omega

def incMomentGraph {q:Nat} (hm:M≤b) (mass:f+d+1=M) (low:k-d≤b-M)
 (sel:Fin q↪Fin b) (hsel:∀u,(sel u).val≤f) : IncGraph b q where
 sel:=sel
 extra:= fun u=>if hu:(sel u).val<k-d then some ⟨M+(sel u).val,by omega⟩ else none
 extraOutside:=by
   classical
   intro i u hu
   split at hu
   · have hv: M+(sel i).val=u.val:=congrArg Fin.val (Option.some.inj hu)
     rintro ⟨j,hj⟩
     have hjv:=congrArg Fin.val hj
     have h:=hsel j
     omega
   · cases hu
 extraInjective:=by
   classical
   intro i j u hi hj
   split at hi
   · split at hj
     · have hx:=congrArg Fin.val (Option.some.inj hi)
       have hy:=congrArg Fin.val (Option.some.inj hj)
       change M+(sel i).val=u.val at hx
       change M+(sel j).val=u.val at hy
       exact sel.injective (Fin.ext (by omega))
     · cases hj
   · cases hi

def incMomentGraphExtra (hm:M≤b) (low:k-d≤b-M) (u:Fin b)
 (hu:u.val<k-d) : Fin b:=⟨M+u.val,by omega⟩

theorem incMomentGraphExtra_read {q:Nat} (hm:M≤b) (mass:f+d+1=M) (low:k-d≤b-M)
 (sel:Fin q↪Fin b) (hsel:∀u,(sel u).val≤f) (u:Fin q) (hu:(sel u).val<k-d) :
 (incMomentGraph hm mass low sel hsel).extra u=
   some (incMomentGraphExtra hm low (sel u) hu) := by
 simp [incMomentGraph,incMomentGraphExtra,hu]

def incMomentPivotVal {q:Nat} (hm:M≤b) (mass:f+d+1=M) (dk:d+1≤k) (fk:k-d-1≤f)
 (low:k-d≤b-M) (sel:Fin q↪Fin b) (hsel:∀u,(sel u).val≤f) (j:Fin k) : Fin b := by
 classical
 let E:=incMomentTarget hm mass dk fk
 exact if hj:E j∈Set.range sel then
     ⟨M+(E j).val,by
       obtain ⟨u,hu⟩:=hj
       have hh:(E j).val≤f:=by rw [←hu];exact hsel u
       have hL:=incMomentTarget_low hm mass dk fk j hh
       change (E j).val<k-d at hL
       omega⟩
   else E j

theorem incMomentPivotVal_inside {q:Nat} (hm:M≤b) (mass:f+d+1=M) (dk:d+1≤k) (fk:k-d-1≤f)
 (low:k-d≤b-M) (sel:Fin q↪Fin b) (hsel:∀u,(sel u).val≤f) (j:Fin k)
 (hj:incMomentTarget hm mass dk fk j∈Set.range sel) :
 (incMomentPivotVal hm mass dk fk low sel hsel j).val=M+(incMomentTarget hm mass dk fk j).val:=by
 classical
 unfold incMomentPivotVal
 dsimp only
 rw [dif_pos hj]

theorem incMomentPivotVal_outside {q:Nat} (hm:M≤b) (mass:f+d+1=M) (dk:d+1≤k) (fk:k-d-1≤f)
 (low:k-d≤b-M) (sel:Fin q↪Fin b) (hsel:∀u,(sel u).val≤f) (j:Fin k)
 (hj:incMomentTarget hm mass dk fk j∉Set.range sel) :
 incMomentPivotVal hm mass dk fk low sel hsel j=incMomentTarget hm mass dk fk j:=by
 classical
 unfold incMomentPivotVal
 dsimp only
 rw [dif_neg hj]

def incMomentGraphPivot {q:Nat} (hm:M≤b) (mass:f+d+1=M) (dk:d+1≤k) (fk:k-d-1≤f)
 (low:k-d≤b-M) (sel:Fin q↪Fin b) (hsel:∀u,(sel u).val≤f) :
 Fin k↪IncGraphFree (incMomentGraph hm mass low sel hsel) := by
 classical
 let E:=incMomentTarget hm mass dk fk
 let val:=incMomentPivotVal hm mass dk fk low sel hsel
 have hinside(j:Fin k)(h:E j∈Set.range sel):(val j).val=M+(E j).val:=
   incMomentPivotVal_inside hm mass dk fk low sel hsel j h
 have houtside(j:Fin k)(h:E j∉Set.range sel):val j=E j:=
   incMomentPivotVal_outside hm mass dk fk low sel hsel j h
 have free(j:Fin k):val j∉Set.range sel:=by
   by_cases h:E j∈Set.range sel
   · rintro ⟨u,hu⟩
     have heq:=congrArg Fin.val hu
     rw [hinside j h] at heq
     have hh:=hsel u
     omega
   · rw [houtside j h]
     exact h
 refine ⟨fun j=>⟨val j,free j⟩,?_⟩
 intro x y he
 have heq:=congrArg (fun z:IncGraphFree (incMomentGraph hm mass low sel hsel)=>z.val.val) he
 change (val x).val=(val y).val at heq
 apply E.injective
 apply Fin.ext
 have hx:=incMomentTarget_lt hm mass dk fk x
 have hy:=incMomentTarget_lt hm mass dk fk y
 change (E x).val<M at hx
 change (E y).val<M at hy
 by_cases h1:E x∈Set.range sel <;> by_cases h2:E y∈Set.range sel
 · rw [hinside x h1,hinside y h2] at heq;omega
 · rw [hinside x h1,houtside y h2] at heq;omega
 · rw [houtside x h1,hinside y h2] at heq;omega
 · simpa only [houtside x h1,houtside y h2] using heq

theorem incMomentGraphPivot_read {q:Nat} (hm:M≤b) (mass:f+d+1=M) (dk:d+1≤k) (fk:k-d-1≤f)
 (low:k-d≤b-M) (sel:Fin q↪Fin b) (hsel:∀u,(sel u).val≤f)
 (w:IncGraphFree (incMomentGraph hm mass low sel hsel)) (j:Fin k) :
 incGraphBasis (incMomentGraph hm mass low sel hsel) w (incMomentTarget hm mass dk fk j)=
 if w=incMomentGraphPivot hm mass dk fk low sel hsel j then 1 else 0 := by
 classical
 let E:=incMomentTarget hm mass dk fk
 let G:=incMomentGraph hm mass low sel hsel
 let J:=incMomentGraphPivot hm mass dk fk low sel hsel
 change incGraphBasis G w (E j)=if w=J j then 1 else 0
 have readVal:(J j).val=incMomentPivotVal hm mass dk fk low sel hsel j:=rfl
 by_cases hj:E j∈Set.range sel
 · obtain ⟨u,hu⟩:=hj
   have hL:(sel u).val<k-d:=by
     have hh:(E j).val≤f:=by rw [←hu];exact hsel u
     rw [hu];exact incMomentTarget_low hm mass dk fk j hh
   have hr:(J j).val=incMomentGraphExtra hm low (sel u) hL:=by
     apply Fin.ext
     have hmem:E j∈Set.range sel:=⟨u,hu⟩
     rw [readVal,incMomentPivotVal_inside hm mass dk fk low sel hsel j hmem]
     change M+(E j).val=M+(sel u).val
     rw [hu]
   rw [←hu]
   change incGraphBasis G w (G.sel u)=_
   rw [incGraphBasis_sel]
   change (if (incMomentGraph hm mass low sel hsel).extra u=some w.val then 1 else 0)=_
   rw [incMomentGraphExtra_read hm mass low sel hsel u hL,←hr]
   by_cases he:w=J j
   · simp [he]
   · have hn:(J j).val≠w.val:=fun h=>he (Subtype.ext h.symm)
     simp [he,hn]
 · have hr:(J j).val=E j:=by
     rw [readVal,incMomentPivotVal_outside hm mass dk fk low sel hsel j hj]
   rw [←hr,incGraphBasis_free]
   by_cases he:w=J j
   · simp [he]
   · have hn:(J j).val≠w.val:=fun h=>he (Subtype.ext h.symm)
     simp [he,hn]

#print axioms incMomentPivotVal_inside
#print axioms incMomentPivotVal_outside
#print axioms incMomentTarget
#print axioms incMomentGraph
#print axioms incMomentGraphPivot
#print axioms incMomentGraphPivot_read

def incMomentY {M b:Nat} (s:Fin M→ℂ) (h:Fin M) (u:Fin b) : ℂ :=
 if u.val<M then (s h)^u.val else 0

theorem incMomentY_axis {M b:Nat} (s:Fin M→ℂ) (hs:Function.Injective s)
 (u:Fin b) (hu:u.val<M) :
 ∃α:Fin M→ℂ,(fun x:Fin b=>∑h:Fin M,incMomentY (b:=b) s h x*α h)=Packet.axis u := by
 classical
 let u0:Fin M:=⟨u.val,hu⟩
 obtain ⟨α,hα⟩:=incPowerMatrix_solve s hs (Packet.axis u0)
 refine ⟨α,?_⟩
 funext x
 by_cases hx:x.val<M
 · let x0:Fin M:=⟨x.val,hx⟩
   have he:=hα x0
   simp only [incMomentY,if_pos hx]
   change (∑h:Fin M,(s h)^x.val*α h)=Packet.axis u x
   rw [show (∑h:Fin M,(s h)^x.val*α h)=Packet.axis u0 x0 from he]
   by_cases eq:x=u
   · subst x; simp [Packet.axis,x0,u0]
   · have hn:u0≠x0:=fun h=>eq (Fin.ext (congrArg Fin.val h).symm)
     simp [Packet.axis,hn,Ne.symm eq]
 · have hn:u≠x:=fun h=>hx (by simpa [←h] using hu)
   simp [incMomentY,hx,Packet.axis,hn]
#print axioms incMomentY_axis
end
end RectangularH3.FA2039S

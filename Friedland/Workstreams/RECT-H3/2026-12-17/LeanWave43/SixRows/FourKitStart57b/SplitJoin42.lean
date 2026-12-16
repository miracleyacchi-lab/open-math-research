import SplitLawMap42
import PairUnion33
import SplitPrices42

/-! Separate affine changes suffice. First identify the middle factors
of two prescriptions, then identify their third factors without moving
the middle ones. Iterate the operation to include all three targets. -/
namespace RectangularH3.Four.Bins.Shape.Opposite.Asym.Cascade.Split
noncomputable section
open scoped BigOperators
section
variable {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] {P Q : V → W → Prop}

structure Solid (P : V → W → Prop) : Prop where
  witness : ∃ v w,P v w
  mid : ∀ x y z w,P (line z x y) w →
    Contact.Generic (fun e : Unit → ℂ => P (line (e ()) x y) w)
  endp : ∀ v x y z,P v (line z x y) →
    Contact.Generic (fun e : Unit → ℂ => P v (line (e ()) x y))

theorem Solid.and (p : Solid P) (q : Solid Q) : Solid (fun v w => P v w ∧ Q v w) := by
  classical
  let _ : Infinite ℂ := Infinite.of_injective (fun d : ℕ => (d : ℂ)) Nat.cast_injective
  constructor
  · obtain ⟨x,s,hx⟩ := p.witness
    obtain ⟨y,t,hy⟩ := q.witness
    obtain ⟨z,hp,hq⟩ := ((p.mid x y 0 s (by simpa [line] using hx)).and
      (q.mid x y 1 t (by simpa [line] using hy))).nonempty
    obtain ⟨u,h,h'⟩ := ((p.endp (line (z ()) x y) s t 0 (by simpa [line] using hp)).and
      (q.endp (line (z ()) x y) s t 1 (by simpa [line] using hq))).nonempty
    exact ⟨_,_,h,h'⟩
  · intro x y z w h
    exact (p.mid x y z w h.1).and (q.mid x y z w h.2)
  intro v x y z h
  exact (p.endp v x y z h.1).and (q.endp v x y z h.2)
end

variable {h m r l b : ℕ}
variable (T : Fin r → ℂ) (D : Rate m) (S : Finset (Fin h)) (E : Rate h)
    (y : Team m b) (Y : Team r b) (B : Team h b)
    (z : Team m l) (W : Team r l) (Z : Team h l)

theorem middle_law (y' : Team m b) (Y' : Team r b) (B' : Team h b)
    (w : ℂ) (hw : Law T D S E (line w y y') (line w Y Y') (line w B B') z W Z) :
    Contact.Generic (fun e : Unit → ℂ =>
      Law T D S E (line (e ()) y y') (line (e ()) Y Y') (line (e ()) B B') z W Z) := by
  let M e := lawMap T D S E (line e y y') (line e Y Y') (line e B B') z W Z
  have ha (e v) : M e v=M 0 v+e • ((M 1-M 0) v) := by
    have h0 (x x' : Team m b) : line 0 x x'=x := by simp [line]
    unfold M
    rw [h0,show line 0 Y Y'=Y by simp [line],show line 0 B B'=B by simp [line],
      show line 1 y y'=y' by simp [line],show line 1 Y Y'=Y' by simp [line],
      show line 1 B B'=B' by simp [line]]
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
    · funext a
      rcases a with ⟨i,j⟩|i|i|⟨i,j⟩ <;>
        simp [lawMap,primary,coord_eval,row0_eval,row1_eval,line_app,read_line,sample_line] <;> ring
    · funext i
      simp [lawMap,row0_eval,row1_eval,line_app,sample_line]
    · funext a
      simp [lawMap,row0_eval,rd_apply,line_app,sample_line,read_line]
      ring
    simp [lawMap]
  have ht := Jet.along_any (M 0) (M 1) M w
    (fun v hv => (lawMap_eq _ _ _ _ _ _ _ _ _ _).mp hw v ((ha w v).trans hv)) ha
  exact ht.mono fun _ hv => (lawMap_eq _ _ _ _ _ _ _ _ _ _).mpr hv

theorem third_law (z' : Team m l) (W' : Team r l) (Z' : Team h l)
    (w : ℂ) (hw : Law T D S E y Y B (line w z z') (line w W W') (line w Z Z')) :
    Contact.Generic (fun e : Unit → ℂ =>
      Law T D S E y Y B (line (e ()) z z') (line (e ()) W W') (line (e ()) Z Z')) := by
  let M e := lawMap T D S E y Y B (line e z z') (line e W W') (line e Z Z')
  have ha (e v) : M e v=M 0 v+e • ((M 1-M 0) v) := by
    unfold M
    rw [show line 0 z z'=z by simp [line],show line 0 W W'=W by simp [line],
      show line 0 Z Z'=Z by simp [line],show line 1 z z'=z' by simp [line],
      show line 1 W W'=W' by simp [line],show line 1 Z Z'=Z' by simp [line]]
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
    · funext a
      rcases a with ⟨i,j⟩|i|i|⟨i,j⟩ <;>
        simp [lawMap,primary,coord_eval,row0_eval,row1_eval,line_app,third_line]
      ring
    · funext i
      simp [lawMap,row0_eval,row1_eval,line_app,third_line]
    · funext a
      simp [lawMap,row0_eval,line_app,third_line]
      ring
    funext a
    simp [lawMap,row0_eval,row1_eval,line_app,third_line]
  have ht := Jet.along_any (M 0) (M 1) M w
    (fun v hv => (lawMap_eq _ _ _ _ _ _ _ _ _ _).mp hw v ((ha w v).trans hv)) ha
  exact ht.mono fun _ hv => (lawMap_eq _ _ _ _ _ _ _ _ _ _).mpr hv

theorem shifted_line (α : Team h m) (p e : ℂ) (x x' : Team m l) (w w' : Team h l) :
    shifted S α (line e x x') (line e w w') p =
      line e (shifted S α x w p) (shifted S α x' w' p) := by
  funext i
  by_cases hi : i∈S
  · simp only [shifted,if_pos hi,line_app]
    change synth (line e x x') (α i) + p • (w i + e • (w' i-w i))=
      synth x (α i)+p • w i + e • ((synth x' (α i)+p • w' i)-(synth x (α i)+p • w i))
    rw [synth_line,LinearMap.sub_apply,smul_add p,smul_comm p e,smul_sub p]
    simp only [smul_sub,smul_add]
    abel
  simp only [shifted,if_neg hi,line_app]

#print axioms Solid.and
#print axioms middle_law
#print axioms third_law
#print axioms shifted_line
end
end RectangularH3.Four.Bins.Shape.Opposite.Asym.Cascade.Split

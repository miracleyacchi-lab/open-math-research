import FAV24SymbolicRates2039

namespace RectangularH3.FA2039S
open RectangularH3

namespace OwnerSystem2039
variable {a b r : ℕ} (D : OwnerSystem2039 a b r)
noncomputable section

def localVel (i : Fin a) (g : Fin (D.ng i)) (j : ℕ) (x : Fin a) : ℂ :=
  if x=D.localDir i g j then 1 else 0

theorem localVel_mark (i : Fin a) (g : Fin (D.ng i))
    (u : Fin ((D.partitions i).k g+(D.partitions i).q g)) (x : Fin a) :
    D.vel (D.groupMark i g u) x=D.localVel i g u.val x := by
  unfold vel localVel
  rw [D.direction_mark]

/-- Uniform original coefficient identity at one literal packet.
The source support is precisely a selected coordinate or a coordinate
outside the ENTIRE selection. This consumes the three actual rate
identities (main, earlier tail, terminal combination). Both sign and
support direction are retained for the full array, not just its rank. -/
theorem local_coefficient2039 (i : Fin a) (g : Fin (D.ng i))
    (N P : ℕ) (hN : (D.partitions i).k g<N) (hP : (D.partitions i).q g<P)
    (u j : Fin ((D.partitions i).k g+(D.partitions i).q g)) (w : Fin (D.d i))
    (hne : j≠u)
    (support : j=(D.partitions i).localPick g u w ∨ ∀w',j≠(D.partitions i).localPick g u w')
    (x : Fin a) :
    let k := (D.partitions i).k g
    let q := (D.partitions i).q g
    let s := ((D.partitions i).localPick g u w).val
    let A := min (localAlpha2039 N q k s) (localAlpha2039 N q k u.val)
    let B := min (localBeta2039 N P q k s) (localBeta2039 N P q k u.val)
    A+min (localBeta2039 N P q k j.val) (localBeta2039 N P q k u.val)≤
      B+min (localAlpha2039 N q k j.val) (localAlpha2039 N q k u.val) ∧
    normLead2039 (localAlpha2039 N q k j.val) (localAlpha2039 N q k u.val)
      (localBeta2039 N P q k j.val) (localBeta2039 N P q k u.val) A B
      (D.localVel i g j.val x) (D.localVel i g u.val x) =
        if x=D.localDest i g u w then
          if (D.partitions i).kind g u w then
            (if j.val<k then 1 else 0)
          else (if j=(D.partitions i).localPick g u w then -1 else 0)
        else 0 := by
  dsimp only
  let k := (D.partitions i).k g
  let q := (D.partitions i).q g
  have hn : j.val≠u.val := fun eq=>hne (Fin.ext eq)
  have Npos : 0<N := by omega
  have Ppos : 0<P := by omega
  by_cases main : u.val<k
  · let u0 : Fin k := ⟨u.val,main⟩
    have eq (v:Fin (D.d i)) :
        (D.partitions i).localPick g u v=mainPick2039 (q:=q) ((D.partitions i).fit g) u0 v := by
      unfold OwnerPacketPartition2039.localPick
      rw [dif_pos main]
    have support' : j=mainPick2039 (q:=q) ((D.partitions i).fit g) u0 w ∨
        ∀w',j≠mainPick2039 (q:=q) ((D.partitions i).fit g) u0 w' := by
      rcases support with hj|hj
      · exact .inl (hj.trans (eq w))
      · exact .inr (fun v hv=>hj v (hv.trans (eq v).symm))
    obtain ⟨ho,hr⟩ := uniform_main_local_lead2039 ((D.partitions i).fit g) N P hN hP
      u0 w (fun z=>D.localVel i g z x) j hn support'
    rw [eq w]
    constructor
    · exact ho
    · rw [hr]
      have kfalse : (D.partitions i).kind g u w=false := by
        unfold OwnerPacketPartition2039.kind
        apply decide_eq_false
        exact fun h=>not_le_of_gt main h.1
      rw [kfalse]
      have eqU : (Fin.castLEEmb (show k≤k+q by omega) u0 : Fin (k+q))=u := Fin.ext rfl
      have hd := D.localMainDest i g u0 w
      rw [eqU] at hd
      by_cases hj:j=mainPick2039 (q:=q) ((D.partitions i).fit g) u0 w
      · rw [hj]
        unfold localVel
        rw [hd]
        by_cases hx:x=D.localDest i g u w <;> simp [hx]
      · simp [hj]
  · let h : Fin q := ⟨u.val-k,by have :=u.isLt;omega⟩
    have hu : k+h.val=u.val := by dsimp [h];omega
    have huFin : (⟨k+h.val,by have :=h.isLt;omega⟩ : Fin (k+q))=u := Fin.ext hu
    have eq (v:Fin (D.d i)) :
        (D.partitions i).localPick g u v=tailPick2039 ((D.partitions i).fit g)
          ((D.partitions i).tailFit g) h v := by
      unfold OwnerPacketPartition2039.localPick
      rw [dif_neg main]
    have support' : j=tailPick2039 ((D.partitions i).fit g) ((D.partitions i).tailFit g) h w ∨
        ∀w',j≠tailPick2039 ((D.partitions i).fit g) ((D.partitions i).tailFit g) h w' := by
      rcases support with hj|hj
      · exact .inl (hj.trans (eq w))
      · exact .inr (fun v hv=>hj v (hv.trans (eq v).symm))
    have hne' : j.val≠k+h.val := by rw [hu];exact hn
    rw [eq w,←hu]
    by_cases early : w.val<h.val
    · obtain ⟨ho,hr⟩ := uniform_earlier_tail_local_lead2039 ((D.partitions i).fit g)
        ((D.partitions i).tailFit g) N P Npos Ppos h w early
        (fun z=>D.localVel i g z x) j hne' support'
      constructor
      · exact ho
      · rw [hr]
        have kfalse : (D.partitions i).kind g u w=false := by
          unfold OwnerPacketPartition2039.kind
          apply decide_eq_false
          exact fun h'=>not_le_of_gt early h'.2
        rw [kfalse]
        have hd := D.localEarlierTailDest i g h w early
        rw [huFin] at hd
        by_cases hj:j=tailPick2039 ((D.partitions i).fit g) ((D.partitions i).tailFit g) h w
        · rw [hj]
          unfold localVel
          rw [hd]
          by_cases hx:x=D.localDest i g u w <;> simp [hx]
        · simp [hj]
    · have late : h.val≤w.val := not_lt.mp early
      have support'' : j.val<k ∨
          ∀w',j≠tailPick2039 ((D.partitions i).fit g) ((D.partitions i).tailFit g) h w' := by
        rcases support' with h'|h'
        · left
          rw [h',tailPick_main2039 _ _ _ _ late]
          have hw:=w.isLt
          have hf: D.d i+1≤k := (D.partitions i).fit g
          omega
        · exact .inr h'
      obtain ⟨ho,hr⟩ := uniform_terminal_main_local_lead2039 ((D.partitions i).fit g)
        ((D.partitions i).tailFit g) N P Npos Ppos h w late
        (fun z=>D.localVel i g z x) j hne' support''
      constructor
      · exact ho
      · rw [hr]
        have ktrue : (D.partitions i).kind g u w=true := by
          unfold OwnerPacketPartition2039.kind
          apply decide_eq_true
          exact ⟨not_lt.mp main,late⟩
        rw [ktrue]
        have hd := D.localTerminalDest i g h w late
        rw [huFin] at hd
        unfold localVel
        rw [hd]
        by_cases hx:x=D.localDest i g u w <;> simp [hx]

end
end OwnerSystem2039
#print axioms OwnerSystem2039.local_coefficient2039
end RectangularH3.FA2039S

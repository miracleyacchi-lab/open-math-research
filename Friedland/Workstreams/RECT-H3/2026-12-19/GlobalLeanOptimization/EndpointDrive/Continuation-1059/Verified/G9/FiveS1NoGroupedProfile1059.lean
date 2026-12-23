import EarlyGroupedGate0411
namespace RectangularH3.Backwards107
open scoped BigOperators
open EarlyTransport46
theorem five_first_excess_POS1059 (b : ℕ) (hb : 6≤b) (N : Fin 5→ℕ)
 (hsum : ∑ i : Fin 5,N i=b+4)
 (hpair : ∀ i,N i+N (finRotate 5 i)≤b)
 (hrow : ∀ i,N i=b ∨ 0<N (finRotate 5 i)) :
 ∀ i,0<N i ∧ N i≤b-1 := by
 simp only [Fin.sum_univ_succ] at hsum
 change N 0+(N 1+(N 2+(N 3+N 4)))=b+4 at hsum
 have hp0 : N 0+N 1≤b := by simpa only [show finRotate 5 (0:Fin 5)=1 by decide] using hpair 0
 have hr0 : N 0=b∨0<N 1 := by simpa only [show finRotate 5 (0:Fin 5)=1 by decide] using hrow 0
 have hp1 : N 1+N 2≤b := by simpa only [show finRotate 5 (1:Fin 5)=2 by decide] using hpair 1
 have hr1 : N 1=b∨0<N 2 := by simpa only [show finRotate 5 (1:Fin 5)=2 by decide] using hrow 1
 have hp2 : N 2+N 3≤b := by simpa only [show finRotate 5 (2:Fin 5)=3 by decide] using hpair 2
 have hr2 : N 2=b∨0<N 3 := by simpa only [show finRotate 5 (2:Fin 5)=3 by decide] using hrow 2
 have hp3 : N 3+N 4≤b := by simpa only [show finRotate 5 (3:Fin 5)=4 by decide] using hpair 3
 have hr3 : N 3=b∨0<N 4 := by simpa only [show finRotate 5 (3:Fin 5)=4 by decide] using hrow 3
 have hp4 : N 4+N 0≤b := by simpa only [show finRotate 5 (4:Fin 5)=0 by decide] using hpair 4
 have hr4 : N 4=b∨0<N 0 := by simpa only [show finRotate 5 (4:Fin 5)=0 by decide] using hrow 4
 intro i
 fin_cases i
 · change 0<N 0 ∧ N 0≤b-1; omega
 · change 0<N 1 ∧ N 1≤b-1; omega
 · change 0<N 2 ∧ N 2≤b-1; omega
 · change 0<N 3 ∧ N 3≤b-1; omega
 · change 0<N 4 ∧ N 4≤b-1; omega

theorem five_first_excess_BIG1059 (b : ℕ) (hb : 6≤b) (N : Fin 5→ℕ)
 (hsum : ∑ i : Fin 5,N i=b+4)
 (hpos : ∀ i,0<N i)
 (hroute : ∀ i,∃ g : Fin 5, i≠g ∧ finRotate 5 i≠g ∧ N i+N (finRotate 5 i)+N g≥b+1) :
 ∃ big : Fin 5,3≤N big ∧ ∀ i : Fin 5,i≠big→N i≤2 := by
 simp only [Fin.sum_univ_succ] at hsum
 change N 0+(N 1+(N 2+(N 3+N 4)))=b+4 at hsum
 have ht0 : N 2+N 3≤3 ∨ N 2+N 4≤3 ∨ N 3+N 4≤3 := by
   obtain ⟨g,hn,hnext,hh⟩ := hroute 0
   rw [show finRotate 5 (0:Fin 5)=1 by decide] at hnext hh
   fin_cases g
   · exact (hn rfl).elim
   · exact (hnext rfl).elim
   · change N 0+N 1+N 2≥b+1 at hh
     omega
   · change N 0+N 1+N 3≥b+1 at hh
     omega
   · change N 0+N 1+N 4≥b+1 at hh
     omega
 have ht1 : N 3+N 4≤3 ∨ N 3+N 0≤3 ∨ N 4+N 0≤3 := by
   obtain ⟨g,hn,hnext,hh⟩ := hroute 1
   rw [show finRotate 5 (1:Fin 5)=2 by decide] at hnext hh
   fin_cases g
   · change N 1+N 2+N 0≥b+1 at hh
     omega
   · exact (hn rfl).elim
   · exact (hnext rfl).elim
   · change N 1+N 2+N 3≥b+1 at hh
     omega
   · change N 1+N 2+N 4≥b+1 at hh
     omega
 have ht2 : N 4+N 0≤3 ∨ N 4+N 1≤3 ∨ N 0+N 1≤3 := by
   obtain ⟨g,hn,hnext,hh⟩ := hroute 2
   rw [show finRotate 5 (2:Fin 5)=3 by decide] at hnext hh
   fin_cases g
   · change N 2+N 3+N 0≥b+1 at hh
     omega
   · change N 2+N 3+N 1≥b+1 at hh
     omega
   · exact (hn rfl).elim
   · exact (hnext rfl).elim
   · change N 2+N 3+N 4≥b+1 at hh
     omega
 have ht3 : N 0+N 1≤3 ∨ N 0+N 2≤3 ∨ N 1+N 2≤3 := by
   obtain ⟨g,hn,hnext,hh⟩ := hroute 3
   rw [show finRotate 5 (3:Fin 5)=4 by decide] at hnext hh
   fin_cases g
   · change N 3+N 4+N 0≥b+1 at hh
     omega
   · change N 3+N 4+N 1≥b+1 at hh
     omega
   · change N 3+N 4+N 2≥b+1 at hh
     omega
   · exact (hn rfl).elim
   · exact (hnext rfl).elim
 have ht4 : N 1+N 2≤3 ∨ N 1+N 3≤3 ∨ N 2+N 3≤3 := by
   obtain ⟨g,hn,hnext,hh⟩ := hroute 4
   rw [show finRotate 5 (4:Fin 5)=0 by decide] at hnext hh
   fin_cases g
   · exact (hnext rfl).elim
   · change N 4+N 0+N 1≥b+1 at hh
     omega
   · change N 4+N 0+N 2≥b+1 at hh
     omega
   · change N 4+N 0+N 3≥b+1 at hh
     omega
   · exact (hn rfl).elim
 have hpos0:=hpos 0
 have hpos1:=hpos 1
 have hpos2:=hpos 2
 have hpos3:=hpos 3
 have hpos4:=hpos 4
 have hBig : 3≤N 0 ∨ 3≤N 1 ∨ 3≤N 2 ∨ 3≤N 3 ∨ 3≤N 4 := by omega
 rcases hBig with h|h|h|h|h
 · refine ⟨0,h,?_⟩
   intro j hj
   fin_cases j
   · exact (hj rfl).elim
   · change N 1≤2
     omega
   · change N 2≤2
     omega
   · change N 3≤2
     omega
   · change N 4≤2
     omega
 · refine ⟨1,h,?_⟩
   intro j hj
   fin_cases j
   · change N 0≤2
     omega
   · exact (hj rfl).elim
   · change N 2≤2
     omega
   · change N 3≤2
     omega
   · change N 4≤2
     omega
 · refine ⟨2,h,?_⟩
   intro j hj
   fin_cases j
   · change N 0≤2
     omega
   · change N 1≤2
     omega
   · exact (hj rfl).elim
   · change N 3≤2
     omega
   · change N 4≤2
     omega
 · refine ⟨3,h,?_⟩
   intro j hj
   fin_cases j
   · change N 0≤2
     omega
   · change N 1≤2
     omega
   · change N 2≤2
     omega
   · exact (hj rfl).elim
   · change N 4≤2
     omega
 · refine ⟨4,h,?_⟩
   intro j hj
   fin_cases j
   · change N 0≤2
     omega
   · change N 1≤2
     omega
   · change N 2≤2
     omega
   · change N 3≤2
     omega
   · exact (hj rfl).elim

#print axioms five_first_excess_POS1059
#print axioms five_first_excess_BIG1059
end RectangularH3.Backwards107

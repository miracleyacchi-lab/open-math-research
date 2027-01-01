import U2Stage35
open RectangularH3 RectangularH3.PaperPencil RectangularH3.Reduction980 RectangularH3.SharedSpine
  RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
open Matrix MvPolynomial
namespace RectangularH3.U2Jan
set_option Elab.async false
set_option maxHeartbeats 6500000
set_option maxRecDepth 50000
variable {a b c r j e w p l d k : ℕ}

/-- Uncorrected (50) in the range in which two private blocks span.
    No restriction on w, or on the size of the intersections, is used. -/
theorem raw36 (hr:0<r) (rb:r≤a*b) (cr:c≤r) (ep:0<a*b-r)
    (ka:j+1≤a) (kb:j+1≤b)
    (sz:a*b-r≤2*((b-(j+1))+(a-(j+1))))
    (mark:Fin (j+1)↪Fin r)
    (bank:Paper721ActualWholeAliasedBank1753 a b r (Fin (r-c)) (Fin (j+1))
      (Fin (a-(j+1))) (Fin (b-(j+1))) mark)
    (bad:¬GridSpan a b c r) :
    ∃ w p:ℕ, w≤p ∧ p≤a*b-r ∧
      (1+r*w-c*p)+(j+1)*(a+b-2)*(p-w)≤p*(a*b-r-p)+(j+1)*w*(p-w) := by
  obtain ⟨nb⟩:=neighbors35 j
  have size:a*b-r≤2*Fintype.card (Fin (b-(j+1))⊕Fin (a-(j+1))):=by
    simpa only [Fintype.card_sum,Fintype.card_fin] using sz
  obtain ⟨_,_,w,p,_,_,_,_,wp,pe,_,_,_,cut⟩:=
    paper_original_expanded_B2_allq0323 hr rb cr ep bad (⇑mark) (physical35 nb size mark bank)
  refine ⟨w,p,wp,pe,?_⟩
  simp only [Arm33,Fintype.card_sum,Fintype.card_fin] at cut
  rw [show a+b-2=(b-(j+1)+(a-(j+1)))+(j+j) by omega]
  exact cut

theorem weight36 (cost:c*e≤r*l) (wp:w≤p) (pe:p≤e)
    (wide:k*e≤r) (room:e*e≤r*l)
    (cut:(1+r*w-c*p)+k*l*(p-w)≤p*(e-p)+k*w*(p-w)) : w<l := by
  by_contra! low
  let D:=1+r*w-c*p
  have z:k*(w-l)*(p-w)≤r*(w-l):=by
    rw [Nat.mul_right_comm]
    exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left _ (show p-w≤e by omega)).trans wide)
  have e0:0<e:=by
    by_contra! no
    rw [show e=0 by omega] at pe cut
    simp [show w=0 by omega,show p=0 by omega] at cut
  have q:e*D≥e+e*(r*(w-l))+p*(e-p)*e:=by
    have di:1+r*w≤D+c*p:=by dsimp [D];omega
    have fit:=Nat.mul_le_mul_left e di
    have old:=Nat.mul_le_mul_right p cost
    have left:=Nat.mul_le_mul_right (e-p) ((Nat.mul_le_mul_right e pe).trans room)
    have sq:=Nat.sub_add_cancel pe
    have wl:=Nat.sub_add_cancel low
    nlinarith only [fit,old,left,congrArg (fun z=>r*l*z) sq,congrArg (fun z=>r*e*z) wl]
  have shift:k*w*(p-w)=k*(w-l)*(p-w)+k*l*(p-w):=by
    rw [←Nat.add_mul,←Nat.mul_add,Nat.sub_add_cancel low]
  change D+_≤_ at cut
  rw [shift] at cut
  have no : D≤p*(e-p)+r*(w-l):=by omega
  nlinarith only [q,Nat.mul_le_mul_left e no,e0]

theorem cut36 (hr:0<r) (rb:r≤a*b) (cr:c≤r) (ep:0<a*b-r)
    (hj:0<j) (ka:j+1<a) (ab:a≤b) (kr:j+1≤r)
    (sz:a*b-r≤2*((b-(j+1))+(a-(j+1))))
    (fit:Bank29.Feasible a b (a*b-r) j)
    (cost:c*(a*b-r)≤r*L a b) (wide:(j+1)*(a*b-r)≤r) (room:(a*b-r)*(a*b-r)≤r*L a b)
    (bad:¬GridSpan a b c r) :
    ∃ w p:ℕ, w≤p ∧ p≤a*b-r ∧ w<L a b ∧
      (1+r*w-c*p)+(j+1)*(L a b-w)*(p-w)≤p*(a*b-r-p) := by
  let mark:=Fin.castLEEmb kr
  have bank:=Bank29.real89 hj ka ab rb fit mark (Fin (r-c))
  obtain ⟨w,p,wp,pe,h⟩:=raw36 hr rb cr ep ka.le (ka.le.trans ab) sz mark bank bad
  have wl:=weight36 cost wp pe wide room h
  refine ⟨w,p,wp,pe,wl,?_⟩
  have eq:(j+1)*(a+b-2)*(p-w)=(j+1)*(L a b-w)*(p-w)+(j+1)*w*(p-w):=by
    rw [←Nat.add_mul,←Nat.mul_add,Nat.sub_add_cancel wl.le]
    rfl
  rw [eq] at h
  omega
#print axioms raw36
#print axioms weight36
#print axioms cut36
end RectangularH3.U2Jan

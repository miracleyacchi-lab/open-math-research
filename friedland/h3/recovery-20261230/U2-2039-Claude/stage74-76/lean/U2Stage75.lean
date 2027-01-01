import U2Stage73
open RectangularH3 RectangularH3.PaperPencil RectangularH3.Reduction980 RectangularH3.SharedSpine
  RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
open Matrix MvPolynomial
namespace RectangularH3.U2Jan
set_option Elab.async false
set_option maxHeartbeats 6500000
set_option maxRecDepth 50000
variable {a b c r j e w p l d k t : ℕ}

theorem weight75 (cost:c*e≤r*l) (wp:w≤p) (pe:p≤e)
    (wide:k*(e-l)≤r) (room:e*e≤r*l)
    (cut:(1+r*w-c*p)+k*l*(p-w)≤p*(e-p)+k*w*(p-w)) : w<l := by
  by_contra! low
  let D:=1+r*w-c*p
  have z:k*(w-l)*(p-w)≤r*(w-l):=by
    rw [Nat.mul_right_comm]
    exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left _ (show p-w≤e-l by omega)).trans wide)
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

theorem cut75 (hr:0<r) (rb:r≤a*b) (cr:c≤r) (ep:0<a*b-r)
    (hj:0<j) (ka:j+1<a) (ab:a≤b) (kr:j+1+t≤r)
    (tr:t≤a-(j+1))
    (sz:a*b-r≤2*((b-(j+1))+(a-(j+1)-t)))
    (fit:Bank29.Feasible a b (a*b-r+t) j)
    (cost:c*(a*b-r)≤r*L a b) (wide:(j+1)*(a*b-r-L a b)≤r) (room:(a*b-r)*(a*b-r)≤r*L a b)
    (bad:¬GridSpan a b c r) :
    ∃ w p:ℕ, w≤p ∧ p≤a*b-r ∧ w<L a b ∧
      (1+r*w-c*p)+(j+1)*(L a b-w)*(p-w)≤p*(a*b-r-p) := by
  obtain ⟨nb⟩:=neighbors35 j
  let h:Fin (j+1):=⟨0,by omega⟩
  let k0:Fin (j+1):=⟨1,by omega⟩
  have ik:h≠k0:=fun H=>by have :=congrArg Fin.val H; exact Nat.zero_ne_one this
  let u:=Fin.castLEEmb tr
  let s:Fin (a-(j+1)-t)↪Fin (a-(j+1)):=
    ⟨fun z=>⟨t+z.val,by omega⟩,fun x y h=>Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))⟩
  let d:=Function.Embedding.sumMap (Function.Embedding.refl (Fin (b-(j+1)))) s
  have avoid:∀a z,d a≠.inr (u z):=by
    rintro (x|x) z he
    · contradiction
    have val:t+x.val=z.val:=congrArg Fin.val (Sum.inr.inj he)
    omega
  have size:a*b-r≤2*Fintype.card (Fin (b-(j+1))⊕Fin (a-(j+1))):=by
    simp only [Fintype.card_sum,Fintype.card_fin];omega
  have rest:a*b-r≤2*Fintype.card (Fin (b-(j+1))⊕Fin (a-(j+1)-t)):=by
    simpa only [Fintype.card_sum,Fintype.card_fin] using sz
  let lab:Labels40 (r-t) t r:=Fintype.equivOfCardEq (by simp only [Fintype.card_sum,Fintype.card_fin];omega)
  let l:Labels40 t (a*b-r) (a*b-(r-t)):=Fintype.equivOfCardEq (by simp only [Fintype.card_sum,Fintype.card_fin];omega)
  let mark:=Fin.castLEEmb (show j+1≤r-t by omega)
  rw [show a*b-r+t=a*b-(r-t) by omega] at fit
  have bank:=Bank29.real89 hj ka ab (show r-t≤a*b by omega) fit mark (Fin (r-c))
  obtain ⟨_,_,w,p,_,_,_,_,wp,pe,_,_,_,cut⟩:=
    paper_original_expanded_B2_allq0323 hr rb cr ep bad (⇑(mark44 lab mark))
      (physical45 nb size rest rb lab l ik u d avoid mark bank)
  simp only [Arm33,Fintype.card_sum,Fintype.card_fin] at cut
  rw [show b-(j+1)+(a-(j+1))+(j+j)=a+b-2 by omega] at cut
  have wl:=weight75 cost wp pe wide room cut
  refine ⟨w,p,wp,pe,wl,?_⟩
  have eq:(j+1)*(a+b-2)*(p-w)=(j+1)*(L a b-w)*(p-w)+(j+1)*w*(p-w):=by
    rw [←Nat.add_mul,←Nat.mul_add,Nat.sub_add_cancel wl.le]
    rfl
  rw [eq] at cut
  omega
/-- A finite test of the exact integer extrema in p. Unlike the shared
    bound on short widths, this uses all k(L-w) rows at every width. -/
def price75 (l e c r k:ℕ):Bool:=
  check54 (fun w=>decide (V24U2.twoTests e c r w (k*(l-w)))) l

theorem exact75 (st:Strict a b c) (hle:L a b≤deficit a b c) (hep:0<deficit a b c)
    (hj:0<j) (ka:j+1<a) (kr:j+1+t≤expected a b c)
    (tr:t≤a-(j+1))
    (sz:deficit a b c≤2*((b-(j+1))+(a-(j+1)-t)))
    (fit:Bank29.Feasible a b (deficit a b c+t) j)
    (wide:(j+1)*(deficit a b c-L a b)≤expected a b c)
    (room:deficit a b c*deficit a b c≤expected a b c*L a b)
    (price:price75 (L a b) (deficit a b c) c (expected a b c) (j+1)=true):
    GridSpan a b c (expected a b c):=by
  obtain ⟨vol,cost,_⟩:=Reduction980.volume (c:=c) st.first st.ordered₁ hep
  have ll:0<L a b:=by have:=st.first;unfold L;omega
  have cr:c≤expected a b c:=by
    apply Nat.le_of_mul_le_mul_right _ ll
    exact (Nat.mul_le_mul_left c hle).trans cost
  by_contra bad
  obtain ⟨w,p,wp,pe,wl,cut⟩:=cut75 (by omega) (by omega) cr hep hj ka st.ordered₁ kr tr sz fit cost wide room bad
  have hc:0<c:=by have:=st.ordered₂;omega
  have test:=of_decide_eq_true (read54 (f:=fun w=>decide (V24U2.twoTests (deficit a b c)
    c (expected a b c) w ((j+1)*(L a b-w)))) price wl)
  have we:w≤deficit a b c:=wl.le.trans hle
  exact (not_lt_of_ge cut) ((V24U2.exactTwo hc we).mp test p wp pe)
#print axioms weight75
#print axioms cut75
#print axioms exact75
end RectangularH3.U2Jan

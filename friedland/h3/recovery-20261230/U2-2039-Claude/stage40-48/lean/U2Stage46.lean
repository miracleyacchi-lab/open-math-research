import U2Stage45
open RectangularH3 RectangularH3.PaperPencil RectangularH3.Reduction980 RectangularH3.SharedSpine
  RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
open Matrix MvPolynomial
namespace RectangularH3.U2Jan
set_option Elab.async false
set_option maxHeartbeats 6500000
set_option maxRecDepth 50000
variable {a b c r j e w p l d k t : ℕ}

theorem cut46 (hr:0<r) (rb:r≤a*b) (cr:c≤r) (ep:0<a*b-r)
    (hj:0<j) (ka:j+1<a) (ab:a≤b) (kr:j+1+t≤r)
    (tr:t≤a-(j+1))
    (sz:a*b-r≤2*((b-(j+1))+(a-(j+1)-t)))
    (fit:Bank29.Feasible a b (a*b-r+t) j)
    (cost:c*(a*b-r)≤r*L a b) (wide:(j+1)*(a*b-r)≤r) (room:(a*b-r)*(a*b-r)≤r*L a b)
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
  have wl:=weight36 cost wp pe wide room cut
  refine ⟨w,p,wp,pe,wl,?_⟩
  have eq:(j+1)*(a+b-2)*(p-w)=(j+1)*(L a b-w)*(p-w)+(j+1)*w*(p-w):=by
    rw [←Nat.add_mul,←Nat.mul_add,Nat.sub_add_cancel wl.le]
    rfl
  rw [eq] at cut
  omega
#print axioms cut46
end RectangularH3.U2Jan

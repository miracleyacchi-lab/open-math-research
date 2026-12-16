import FoldArithmetic34
import ShearSharp34
namespace RectangularH3.ShortPencil.Steiner.Directed.Shear
open Four.Fold Four.Double
variable {n g h f m k a b c q r : ℕ}

theorem folded_tail (A : Four.Pack k (fun S : T n g h f => Core S))
    (B : ReserveAll n g h f m) (ha : a=rowsF n g h) (hb : b=Four.Double.cols n g h f)
    (hr : total n g h f k m≤r) (hc : 4≤c) (hc3 : c%3=1)
    (he : 3*r=c*q+1) (hq : 3*Four.Double.count n g h=4*q+1)
    (H : TripleData a b r q) : GridSpan a b c r := by
  classical
  obtain ⟨P,fP,mark,hP,F⟩ := H
  let : Fintype P := fP
  let u := (c-4)/3
  have hcv : c=3*u+4*1 := by unfold u;omega
  have hbudget : 3*(u*q+1*Four.Double.count n g h)=c*q+1 := by
    calc
      _ = 3*u*q+3*Four.Double.count n g h := by ring
      _ = _ := by rw [hq,hcv];ring
  have hm : u*Fintype.card P+1*Fintype.card (Four.Double.Owner n g h)≤r := by
    rw [hP,Four.Double.card_owner];omega
  have G := Hetero.join_mix hm mark (Four.Double.dir (n:=n) (g:=g) (h:=h)) F
    (realize A B ha hb hr)
  rw [hcv]
  simpa only [Fintype.card_fin,Nat.mul_comm u 3,Nat.mul_comm 1 4] using G

theorem folded_price {s t : ℕ} (ha : a=2*t+1 ∨ a=2*t+2)
    (hqa : a<q) (hqt : q+1=3*t) (hs : 3*(a*b)+s=3*r+q*L a b)
    (hc : 4≤c) (hc3 : c%3=1) (he : 3*r=c*q+1) (hb : 4*t-1≤b)
    (hco : (a=2*t+1 → 12*(t-2)+6*((t-2)%2)+54≤L a b+4*s) ∧
           (a=2*t+2 → 12*(t-3)+6*((t-3)%2)+33≤L a b+4*s))
    (H : TripleData a b r q) : GridSpan a b c r := by
  let U := 4*t-1
  let f := b-U
  have hU : 3*U=4*q+1 := by unfold U;omega
  have E : 3*(4*r+U*L a b)=3*(4*(a*b))+L a b+4*s := by
    calc
      _ = 4*(3*r)+(3*U)*L a b := by ring
      _ = 4*(3*r+q*L a b)+L a b := by rw [hU];ring
      _ = _ := by rw [←hs];ring
  rcases ha with ha|ha
  · let g := (t-2)/2
    let h := (t-2)%2
    have hA : a=rowsF 0 g h := by unfold rowsF pairs g h;omega
    have hN : Four.Double.count 0 g h=U := by unfold Four.Double.count Four.size pairs g h U;omega
    have hB : b=Four.Double.cols 0 g h f := by unfold Four.Double.cols f;rw [hN];unfold U;omega
    apply folded_tail core5 reserve5 hA hB _ hc hc3 he (by rwa [hN]) H
    have e := price5 g h f
    rw [←hA,←hB,hN] at e
    have e' := hco.1 ha
    unfold pairs g h at *
    omega
  let g := (t-3)/2
  let h := (t-3)%2
  have hA : a=rowsF 1 g h := by unfold rowsF pairs g h;omega
  have hN : Four.Double.count 1 g h=U := by unfold Four.Double.count Four.size pairs g h U;omega
  have hB : b=Four.Double.cols 1 g h f := by unfold Four.Double.cols f;rw [hN];unfold U;omega
  apply folded_tail core8 reserve8 hA hB _ hc hc3 he (by rwa [hN]) H
  have e := price8 g h f
  rw [←hA,←hB,hN] at e
  have e' := hco.2 ha
  unfold pairs g h at *
  omega

#print axioms folded_tail
#print axioms folded_price
end RectangularH3.ShortPencil.Steiner.Directed.Shear

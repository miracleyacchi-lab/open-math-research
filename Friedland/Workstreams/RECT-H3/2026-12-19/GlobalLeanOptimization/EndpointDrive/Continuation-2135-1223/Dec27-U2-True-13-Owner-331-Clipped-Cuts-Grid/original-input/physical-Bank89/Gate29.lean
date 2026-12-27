import NatEnds29
import Slack29
open RectangularH3 RectangularH3.PaperPencil RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
namespace RectangularH3.Bank29
set_option maxHeartbeats 2500000

def Test (a b c r k : ℕ) : Prop :=
  let E:=a*b-r
  let l:=L a b
  let W:=k-1+a-2
  3≤k ∧ k≤a ∧ c+E≤r ∧ E+(k+1)≤r ∧ E≤k*(l-k+1) ∧
  0<l ∧ l<E ∧ l<c ∧ E^2≤k*l*(E-l) ∧ E+l<k*l ∧
  (c*l-(c-l)*(k*l-E))^2≤4*(c-l)*(r*l-c*E+1)*(k*l-E-l) ∧ Ends E l c k W

instance (a b c r k : ℕ) : Decidable (Test a b c r k) := by
  unfold Test
  dsimp only
  infer_instance

theorem strong {E l c r k w p D : ℕ}
    (ll:0<l) (hi:l<E) (hl:l<c) (p1:E^2≤k*l*(E-l)) (bot:E+l<k*l)
    (p2:(c*l-(c-l)*(k*l-E))^2≤4*(c-l)*(r*l-c*E+1)*(k*l-E-l))
    (corner:(E+c)*l≤c*E) (rank:c*E≤r*l)
    (pos:0<w) (wl:w<l) (pw:w<p) (pe:p≤E)
    (raw:1+r*w≤D+c*p) (a49:D+(p-w)*(l-w)≤w*(E-p)) (a50:D+k*(l-w)*(p-w)≤p*(E-p)) :
    False := by
  have sA:(E:ℝ)^2≤(k:ℝ)*l*(↑(E-l:ℕ)):=by exact_mod_cast p1
  rw [Nat.cast_sub hi.le] at sA
  have a48:(1:ℝ)+r*w≤(D:ℝ)+c*p:=by exact_mod_cast raw
  apply Bank29.contradiction (p:=(p:ℝ)) (w:=(w:ℝ)) (D:=(D:ℝ)) (by exact_mod_cast hi)
    (by exact_mod_cast ll) (by exact_mod_cast hl) (by exact_mod_cast rank)
    sA (by exact_mod_cast corner) (by exact_mod_cast bot) _
    (by exact_mod_cast pos) (by exact_mod_cast wl) (by exact_mod_cast pw)
    (Nat.cast_nonneg _) a48
  · have h:(D:ℝ)+(↑(p-w:ℕ))*(↑(l-w:ℕ))≤w*(↑(E-p:ℕ)):=by exact_mod_cast a49
    simpa only [Nat.cast_sub pw.le,Nat.cast_sub wl.le,Nat.cast_sub pe] using h
  · have h:(D:ℝ)+k*(↑(l-w:ℕ))*(↑(p-w:ℕ))≤p*(↑(E-p:ℕ)):=by exact_mod_cast a50
    simpa only [Nat.cast_sub pw.le,Nat.cast_sub wl.le,Nat.cast_sub pe] using h

  · by_cases cut:c*l≤(c-l)*(k*l-E)
    · left
      have z:(c:ℝ)*l≤(↑(c-l:ℕ))*(↑(k*l-E:ℕ)):=by exact_mod_cast cut
      simpa only [Nat.cast_sub hl.le,Nat.cast_sub (show E≤k*l by omega),Nat.cast_mul] using z
    right
    have z:(↑(c*l-(c-l)*(k*l-E):ℕ):ℝ)^2≤
        4*↑(c-l:ℕ)*((↑(r*l-c*E:ℕ):ℝ)+1)*↑(k*l-E-l:ℕ):=by exact_mod_cast p2
    simpa only [Nat.cast_sub (not_le.mp cut).le,Nat.cast_sub rank,Nat.cast_sub hl.le,
      Nat.cast_sub (show l≤k*l-E by omega),Nat.cast_sub (show E≤k*l by omega),Nat.cast_mul] using z

/-- The marker bank is the only geometric hypothesis. It must work for the
same original configuration and for every nonzero polynomial. -/
theorem grid {a b c r k : ℕ} (hr:0<r) (rr:r≤a*b) (cr:c≤r) (ar:a≤r) (br:b≤r)
    (ab:a≤b) (budget:c*(a*b-r)≤r*L a b) (ok:Test a b c r k)
    (mark : Fin k ↪ Fin r)
    (offer:Paper721ActualWholeAliasedBank1753 a b r (Fin (r-c)) (Fin k) (Fin (a-k)) (Fin (b-k)) mark) :
    GridSpan a b c r := by
  cases k with
  | zero => exact (by have := ok.1; omega)
  | succ h =>
    let E:=a*b-r
    let l:=L a b
    let D:=fun w p:ℕ=>1+r*w-c*p
    obtain ⟨kp,ka,room,aroom,tf,ll,hi,edge,sA,bot,sB,ends⟩ := ok
    change 0<l at ll
    change l<E at hi
    change c+E≤r at room
    change E+(h+1+1)≤r at aroom
    have width:l≤E:=by omega
    have ep:0<E:=by omega
    have la:l+2=a+b:=by unfold l L;omega
    by_contra bad
    obtain ⟨mu,p0,w,p,mx,cap,peak,pc,wp,pe,fix,up,att,weak⟩:=
      paper_true_any_k_physical_record_gives_small_w_B2_at_original_peak
        (k:=h) hr rr cr ep (by omega) (by omega) bad mark offer
    change p≤E at pe
    have raw:1+r*w≤D w p+c*p:=by unfold D;omega
    by_cases mixed:h+(a-1)≤w
    · obtain ⟨wl,s49,s50⟩:=paper_any_k_same_expanded_original_profile_gives_both_strong_bounds
        (τ:=h+1) (h:=h) hr rr cr ar br (by omega) ka (by omega) (by omega)
        (by omega) ka (by omega) width tf (by omega) aroom bad mx pc wp pe fix cap peak
        up att (by omega) budget ep mixed mark offer
      have pg:w<p:=by
        apply paper_true_expanded_weak_50_forces_p_gt_w (k:=0) (n:=0) room wp
        simpa only [Nat.zero_mul,Nat.zero_add,Nat.add_zero] using
          (show D w p≤p*(E-p) from (Nat.le_add_right _ _).trans s50)
      exact strong ll hi edge sA bot sB ends.2.1 budget (by omega) wl pg pe raw s49 s50
    have wl:w<l:=by omega
    have wc:D w p+(h+1)*(l-w)*(p-w)≤p*(E-p)+(h+1)*h*(p-w):=weak wl.le
    have weak0:D w p+(h+1)*(l-h)*(p-w)≤p*(E-p)+(h+1)*w*(p-w):=
      (paper_true_private_count_exactly_coarse_B2_all_k (D w p) (h+1) l w (p-w) (p*(E-p)) (by omega) wl.le).mpr wc
    have pw:w<p:=paper_true_expanded_weak_50_forces_p_gt_w room wp weak0
    have wn:0<w:=by
      by_contra! z
      have w0 : w=0 := by omega
      have f : E≤(h+1)*(l-h) := by
        change E≤(h+1)*(l-(h+1)+1) at tf
        rwa [show l-(h+1)+1=l-h by omega] at tf
      rw [w0,Nat.sub_zero,Nat.mul_zero,Nat.zero_mul,Nat.add_zero] at weak0
      have le : (h+1)*(l-h)*p ≤ p*(E-p) := (Nat.le_add_left _ _).trans weak0
      rw [Nat.mul_comm p (E-p)] at le
      have := Nat.le_of_mul_le_mul_right le (show 0<p by omega)
      omega
    exact small (by omega) (by omega) (by omega) ends budget wn (by omega) wp pe raw wc

#print axioms grid
end RectangularH3.Bank29


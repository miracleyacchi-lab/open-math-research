import Grid981
import Scalar982
import All987
namespace RectangularH3.Reduction980
open Backwards107 Backwards107.YearEnd Upper.Ridge
set_option Elab.async false
set_option maxHeartbeats 32000000
set_option maxRecDepth 160000
variable {a b c r e j d q l : ℕ}

theorem manyFeasible (hj:5≤j) (hb:3*j*j+5*j≤2*b) (ha:j+2≤a) (ab:a≤b)
    (he:a+b-2<e) (hi:2*e≤3*(a+b-2)) : Bank29.Feasible a b e j := by
  have b0:=(countRoom hj hb).1
  let d:=(e+j)/b+1
  let x:=(e+j)%b
  let y:=b-(x+1)
  let u:=(d-1)*j+1
  have hd:2≤d:=Nat.succ_le_succ ((Nat.le_div_iff_mul_le (by omega : 0<b)).mpr (by omega))
  have dd:d≤4:=Nat.succ_le_of_lt ((Nat.div_lt_iff_lt_mul (by omega : 0<b)).mpr (by omega))
  have c0:(d-1)*b≤e+j:=by unfold d;rw [Nat.add_sub_cancel];exact Nat.div_mul_le_self _ _
  obtain ⟨ua,pay⟩:=countPay hj hb ha hd dd (by omega)
  have xy:x+y+1=b:=by
    have xm:x<b:=Nat.mod_lt _ (by omega)
    unfold y;omega
  have bound {z:ℕ} (lo:d-1≤z) :
      1+(j+1-z)*(d-1)≤a ∧ 1≤Bank29.P a j d z ∧
        a-u≤Bank29.U a j d z ∧ a-u≤Bank29.H a j d z := by
    have cap:1+(j+1-z)*(d-1)≤u:=by
      unfold u
      rw [mul_comm (j+1-z),add_comm]
      exact Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) le_rfl
    have strict:1+(j+1-z)*(d-1)<a:=by
      by_cases eq:u=a
      · have hm:0<j*j:=Nat.mul_pos (by omega) (by omega)
        change j*j+j*d*(a-(j+1))≤(b-1)*(a-u) at pay
        rw [eq,Nat.sub_self,Nat.mul_zero] at pay
        omega
      · change u≤a at ua;omega
    have ju:j+1≤u:=by
      unfold u
      have v:=Nat.mul_le_mul_right j (show 1≤d-1 by omega)
      omega
    unfold Bank29.H Bank29.P Bank29.U Bank29.V
    omega
  have add {f:ℕ→ℕ} {n:ℕ} (h:n≤f d) (w:n≤f (d-1)):
      (b-1)*n≤Bank29.after d x y f:=by
    rw [show b-1=x+y by omega,add_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ h) (Nat.mul_le_mul_left _ w)
  obtain ⟨h₁,p₁,u₁,v₁⟩:=bound (z:=d) (by omega)
  obtain ⟨h₂,p₂,u₂,v₂⟩:=bound le_rfl
  have unit:j*j≤(b-1)*1:=by have:= (countRoom hj hb).2;omega
  exact ⟨hd,by omega,h₁,fun _=>h₂,unit.trans (add p₁ p₂),
    (Nat.le_add_left _ _).trans (pay.trans (add u₁ u₂)),pay.trans (add v₁ v₂)⟩

theorem manyGrid (s:Strict a b c) (hj:5≤j) (hb:3*j*j+5*j≤2*b) (ha:j+2≤a)
    (he:L a b<deficit a b c) (hi:2*deficit a b c≤3*L a b)
    (g:L a b≤(j-2)*(deficit a b c-L a b)) (cap:(j+2)*(deficit a b c+1)≤a*b) :
    GridSpan a b c (expected a b c) := by
  have ab:=s.ordered₁
  let l:=L a b
  let e:=deficit a b c
  change l<e at he
  change 2*e≤3*l at hi
  have hl:l+2=a+b:=by unfold l L;omega
  obtain ⟨eq,cost,vol⟩:=volume (c:=c) s.first ab (by unfold e at *;omega)
  obtain ⟨hc,z,pay,room⟩:=priceMany hj (show 0<l by omega) he g cap vol cost eq
  have rate:=rateMany hj he.le g hi
  obtain ⟨low,t,u⟩:=lastMany hj hb hl hi hc rate
  have ll:6*l≤(j+1)*l:=Nat.mul_le_mul_right _ (by omega)
  have mass:e≤(j+1)*(l-(j+1)+1):=by
    have h:=Nat.mul_le_mul_right (l-(j+1)+1) (show 6≤j+1 by omega)
    omega
  have q:e^2≤(j+1)*l*(e-l):=by
    have v:=Nat.mul_le_mul_right ((e-l)*l) (show 3*j+1≤3*(j+1) by omega)
    nlinarith only [v,rate]
  have zero:c*l≤(c-l)*((j+1)*l-e):=by
    have v:=Nat.mul_le_mul_left (c-l) (show 2*l≤(j+1)*l-e by omega)
    apply le_trans _ v
    have w:=Nat.mul_le_mul_right l (show c≤2*(c-l) by omega)
    nlinarith only [w]
  apply Bank29.apply89 (j:=j) s
  refine ⟨by omega,by omega,manyFeasible hj hb ha ab he hi,Or.inl ?_⟩
  refine ⟨by omega,by omega,pay,room,mass,by omega,he,?_,q,?_,?_,?_⟩
  · change l<c;omega
  · change e+l<(j+1)*l;omega
  · change c*L a b≤(c-L a b)*((j+1)*L a b-(a*b-expected a b c)) at zero
    rw [Nat.sub_eq_zero_of_le zero];simp
  · exact ⟨low,z,t,Or.inl u⟩

#print axioms manyGrid
end RectangularH3.Reduction980
namespace RectangularH3.Reduction980
open Backwards107 Backwards107.YearEnd Upper.Ridge
set_option Elab.async false
set_option maxHeartbeats 22000000
set_option maxRecDepth 120000
variable {a b c l e j : ℕ}

/-- Take the smallest admissible j. Only there is the volume bound needed. -/
theorem leastVolume (hj:5≤j) (ha:j+8≤a) (hb:3*j*j+5*j≤2*b) (hl:l+2=a+b)
    (he:l<e) (hi:2*e≤3*l) (minimal:j=5 ∨ (j-3)*(e-l)<l) :
    (j+2)*(e+1)≤a*b := by
  have b0:=(countRoom hj hb).1
  by_cases h:j=5
  · subst j
    zify at *
    nlinarith only [hl,hi,show 13≤(a:ℤ) by omega,show 50≤(b:ℤ) by omega,
      mul_nonneg (show 0≤(a:ℤ)-13 by omega) (show 0≤(b:ℤ)-50 by omega)]
  have h6:6≤j:=by omega
  have c0:(j-3)*(e-l)<l:=minimal.resolve_left h
  have p: (j+5)*l≤a*b:=by
    zify at ha hb hl b0 hj h6 ⊢
    nlinarith only [hb,show (6:ℤ)≤j by omega,
      mul_nonneg (show 0≤(a:ℤ)-(j+8) by omega) (show 0≤(b:ℤ)-(j+5) by omega),
      mul_nonneg (show 0≤(j:ℤ)-6 by omega) (show 0≤(j:ℤ)+5 by omega),
      congrArg (fun t:ℤ=>(j+5)*t) hl]
  apply le_trans _ p
  have t:3*(e-l)<l := lt_of_le_of_lt (Nat.mul_le_mul_right _ (show 3≤j-3 by omega)) c0
  have w:j+2+5*(e-l)≤2*l:=by omega
  zify [show 3≤j by omega,he.le] at c0 t w ⊢
  have small: (j:ℤ)+2+5*(e-l)≤2*l:=w
  nlinarith only [small,c0]

theorem extendMany (s:Strict a b c) (hi:2*deficit a b c≤3*L a b) (hj:5≤j)
    (ha:j+8≤a) (hb:3*j*j+5*j≤2*b)
    (g:L a b≤(j-2)*(deficit a b c-L a b)) : GridSpan a b c (expected a b c) := by
  have hl:L a b+2=a+b:=by unfold L;omega
  have he:L a b<deficit a b c:=by
    by_contra! z
    rw [Nat.sub_eq_zero_of_le z,Nat.mul_zero] at g
    omega
  let P (i:ℕ) := 5 ≤ i ∧ L a b≤(i-2)*(deficit a b c-L a b)
  have witness:∃i,P i:=⟨j,hj,g⟩
  classical
  let k:=Nat.find witness
  have kle:k≤j:=Nat.find_min' witness ⟨hj,g⟩
  have sk:P k:=Nat.find_spec witness
  have prev:k=5 ∨ (k-3)*(deficit a b c-L a b)<L a b:=by
    by_cases t:k=5
    · exact Or.inl t
    right
    have minK:¬P (k-1):=Nat.find_min witness (by change k-1<k;have:=sk.1;omega)
    by_contra! z
    apply minK
    exact ⟨by have:=sk.1;omega,by rw [show k-1-2=k-3 by omega];exact z⟩
  have bk:3*k*k+5*k≤2*b:=(Nat.add_le_add
    (Nat.mul_le_mul (Nat.mul_le_mul_left 3 kle) kle) (Nat.mul_le_mul_left 5 kle)).trans hb
  exact manyGrid s sk.1 bk (by omega) he hi sk.2 (leastVolume sk.1 (by omega) bk hl he hi prev)

/-- Uniform result from the first admissible number of marked points. -/
theorem uniform (s:Strict a b c) (hj:5≤j) (ha:j+8≤a) (hb:3*j*j+5*j≤2*b)
    (g:L a b≤(j-2)*(deficit a b c-L a b)) (upper:deficit a b c<3*b) :
    GridSpan a b c (expected a b c) := by
  have b0:=(countRoom hj hb).1
  rcases le_total (2*deficit a b c) (3*L a b) with h|h
  · exact extendMany s h hj ha hb g
  · exact fiveGrid s (by omega) (by omega) h upper

theorem sixth (s:Strict a b c) (ha:13≤a) (hb:50≤b)
    (g:4*L a b≤3*deficit a b c) (upper:deficit a b c<3*b) :
    GridSpan a b c (expected a b c) :=
  uniform (j:=5) s (by omega) ha (by omega) (by omega) upper

#print axioms uniform
#print axioms sixth
end RectangularH3.Reduction980
namespace RectangularH3.Upper.Ridge.FC
open Move Link Backwards107 Backwards107.YearEnd CrossRange PaperPencil V24U2 Reduction980
set_option Elab.async false
set_option maxHeartbeats 28000000
set_option maxRecDepth 165000
set_option exponentiation.threshold 32000000
variable {a b c r l x y e j d u z : ℕ}
open FCCheck

theorem cuts985 (ha : 7≤a) (ab : a≤b) (edge : L a b+5≤c)
    (big : 2*L a b≤deficit a b c) (hj : 2≤j) (ka : j+1<a)
    (len : 2*(j+1)-3+j≤L a b)
    (room : deficit a b c+(j+2)≤expected a b c)
    (mark : Fin (j+1) ↪ Fin (expected a b c))
    (bank : Paper721ActualWholeAliasedBank1753 a b (expected a b c)
      (Fin (expected a b c-c)) (Fin (j+1)) (Fin (a-(j+1))) (Fin (b-(j+1))) mark)
    (pay : pay700 (L a b) (deficit a b c) c j)
    (small : screen705 (L a b) (deficit a b c) c (expected a b c) j) :
    GridSpan a b c (expected a b c) := by
  classical
  by_contra bad
  have ll : L a b+2=a+b := by unfold L;omega
  have lo : L a b<c := by omega
  have eq : expected a b c+deficit a b c=a*b := by unfold deficit at *;omega
  have price : c*deficit a b c≤expected a b c*L a b := by
    exact (volume (a:=a) (b:=b) (c:=c) (by omega) ab (by omega)).2.1
  have cr : c≤expected a b c := by
    apply Nat.le_of_mul_le_mul_right _ (show 0<L a b by omega)
    exact (Nat.mul_le_mul_left c (by omega : L a b≤deficit a b c)).trans price
  have hr : 0<expected a b c := by omega
  have rb : expected a b c≤a*b := by omega
  have E0 : 0<a*b-expected a b c := by omega
  have kb := ka.le.trans ab
  have base : a+b-2≤a*b-expected a b c := by unfold deficit at big;omega
  obtain ⟨mu,p0,w,p,mx,cap,peak,pc,wp,pe,fix,ub,att,_⟩ :=
    paper_true_any_k_physical_record_gives_small_w_B2_at_original_peak (k:=j) hr rb cr E0 ka.le kb bad mark bank
  obtain ⟨mass,hb,ha',hc,h98⟩:=pay
  have pe' : p≤deficit a b c:=pe
  have Eeq : deficit a b c=a*b-expected a b c:=rfl
  by_cases high : 2*j≤w
  · obtain ⟨wl,s49,s50⟩:=paper724_both_strong_49_50_on_the_genuine_expanded_plane_at_two_h1730
      (τ:=j+1) (h:=j) hr rb cr (by omega) (by omega) (by omega) ka.le kb le_rfl
      (by omega) ka.le kb base mass (by omega) room
      bad mx pc wp pe fix cap peak ub att (by omega) price E0 rfl (by omega) ab edge high mark bank
    have lim := restrict673 (k:=j+1) (t:=j+1) (D:=1+expected a b c*w-c*p)
      (by omega) big lo price wl.le wp pe' (by omega) le_rfl ha' (by simpa using hb)
      (by simpa using hc) h98 (by omega) (fun _=>s49) (s50.trans (Nat.le_add_right _ _))
    omega
  have short := (exactTwo (by omega : 0<c) (wp.trans pe')).mp (small w (by omega)) p wp pe'
  have best := cycle704 (h:=j) hr rb cr (by omega) ka.le kb bad mx pc wp pe fix cap peak ub att E0
    rfl (by omega) ab edge (by omega) len mark bank
  exact (not_lt_of_ge best) short

theorem plan985 (ha : 7≤a) (ab : a≤b) (edge : L a b+5≤c)
    (big : 2*L a b≤deficit a b c) (hj : 2≤j) (ka : j+1<a)
    (len : 2*(j+1)-3+j≤L a b)
    (room : deficit a b c+(j+2)≤expected a b c)
    (fit : ∃ q : Fin b→ℕ, (∑ i,q i)=deficit a b c+(j+1) ∧ (∀ i,0<q i) ∧ Plan a b j q)
    (pay : pay700 (L a b) (deficit a b c) c j)
    (small : screen705 (L a b) (deficit a b c) c (expected a b c) j) :
    GridSpan a b c (expected a b c) := by
  have ll : L a b+2=a+b := by unfold L;omega
  have rr : expected a b c≤a*b := by unfold deficit at big;omega
  let mark := Fin.castLEEmb (by omega : j+1≤expected a b c)
  obtain ⟨q,eq,pos,h⟩:=fit
  have provider : offer Paper721ActualWholeAliasedBank1753 := Bank29.offer91
  exact cuts985 ha ab edge big hj ka len room mark (provider (by omega) ka ab rr q eq pos h mark _) pay small

theorem charge985 (hl:0<l)
    (he:2*l≤e) (lo:x≤e) (hi:e≤y) (low:u≤c)
    (hk:2≤j) (width:10*j+15≤2*l) (fund:y≤(j+1)*(l-j))
    (pay:l*l≤(j*l-y)*(u-l)) (base:l*l≤(x-l)*(u-l))
    (rate:2*(y*y)≤(j+1)*(y-l)*(2*l-(2*j+3)))
    (top:(5*y-25*l)*(y*(2*j-1))+32*(x*l)*l≤32*(u*(x-l))*l)
    (cost:c*e≤r*l) : pay700 l e c j ∧ screen705 l e c r j := by
  have lp:0<l*l:=by exact Nat.mul_pos (by omega) (by omega)
  have xl:l<x:=by by_contra! t;rw [Nat.sub_eq_zero_of_le t,zero_mul] at base;omega
  have ul:l<u:=by by_contra! t;rw [Nat.sub_eq_zero_of_le t,mul_zero] at base;omega
  have jh:y<j*l:=by by_contra! t;rw [Nat.sub_eq_zero_of_le t,zero_mul] at pay;omega
  have paid:=rising (by omega : 0<l) (by omega : 2*l≤e) hi rate width
  have a:=Nat.mul_le_mul (Nat.sub_le_sub_right (Nat.mul_le_mul_left 5 hi) (25*l))
    (Nat.mul_le_mul_right (2*j-1) hi)
  have p:u*(x-l)+e*l≤c*(e-l)+x*l:=by
    have z:=Nat.mul_le_mul_right (x-l) low
    have z':=Nat.mul_le_mul_left (c-l) lo
    zify [show l≤c by omega,show l≤e by omega,show l≤x by omega] at z z' ⊢
    linarith
  have lim:=Nat.mul_le_mul_right l p
  refine ⟨⟨?_,by omega,?_,pay.trans (Nat.mul_le_mul (Nat.sub_le_sub_left hi _) (Nat.sub_le_sub_right low _)),
    base.trans (Nat.mul_le_mul (Nat.sub_le_sub_right lo _) (Nat.sub_le_sub_right low _))⟩,
    screen952 (by omega) (by omega) (by omega) cost hk width paid ?_⟩
  · rw [show l-(j+1)+1=l-j by omega]; exact hi.trans fund
  · nlinarith only [paid,Nat.zero_le ((j+1)*(e-l)*(2*j+3))]
  nlinarith only [a,lim,top]

theorem apply985 (st:Strict a b c) (ha:7≤a) (edge:L a b+5≤c) (big:2*L a b≤deficit a b c)
    (lo:x≤deficit a b c) (hi:deficit a b c≤y) (pay:bill a b x y j=true)
    (supply:feas a b x j=true ∨ fan a b x j=true) : GridSpan a b c (expected a b c) := by
  have ab:=st.ordered₁
  have ll:L a b+2=a+b:=by unfold L;omega
  obtain ⟨eq,cost,cap⟩:=volume (a:=a) (b:=b) (c:=c) st.first ab (by omega)
  have bound:a*b*L a b/(y+1)+1≤c+L a b := (Nat.div_lt_iff_lt_mul (by omega:0<y+1)).mpr
    (by rw [Nat.mul_comm (c+L a b)]; exact cap.trans_le (Nat.mul_le_mul_right (c+L a b) (Nat.succ_le_succ hi)))
  have u:a*b*L a b/(y+1)+1-L a b≤c:=by omega
  unfold bill at pay
  dsimp only at pay
  obtain ⟨hj,ka,fixed,width,room,fund,buy,base,rate,top⟩:=of_decide_eq_true pay
  obtain ⟨p,s⟩:=charge985 (by omega) big lo hi u hj width fund buy base rate top cost
  have rr:expected a b c≤a*b:=by omega
  have room':deficit a b c+(j+2)≤expected a b c:=by omega
  have len:2*(j+1)-3+j≤L a b:=by omega
  rcases supply with v|v
  · let mark:=Fin.castLEEmb (show j+1≤expected a b c by omega)
    have z:=monotoneFeas (by omega:0<b) lo hi fixed v
    exact cuts985 (by omega) ab (by omega) big hj ka len room' mark
      (Bank29.real89 (by omega) ka ab rr z mark _) p s
  exact plan985 (by omega) ab (by omega) big hj ka len room'
    (fund954 (by omega) hj ka lo hi fixed v) p s

def paid985 (a b c:ℕ) : Prop :=
  (7≤a ∧ L a b+5≤c ∧ 2*L a b≤deficit a b c ∧
    ∃ j x y, x≤deficit a b c ∧ deficit a b c≤y ∧ bill a b x y j=true ∧
      (feas a b x j=true ∨ fan a b x j=true)) ∨ Bank29.by89 a b c

theorem accept985 (s:Strict a b c) (h:paid985 a b c):GridSpan a b c (expected a b c):=by
  rcases h with ⟨ha,edge,big,j,x,y,lo,hi,buy,supply⟩|⟨j,ok⟩
  · exact apply985 s ha edge big lo hi buy supply
  · exact Bank29.apply89 s ok

#print axioms cuts985
#print axioms apply985
#print axioms accept985
end RectangularH3.Upper.Ridge.FC
namespace RectangularH3.Upper.Ridge.FC
open Move Link Backwards107 Backwards107.YearEnd CrossRange PaperPencil V24U2 Reduction980
set_option Elab.async false
set_option maxHeartbeats 55000000
set_option maxRecDepth 170000
variable {a b c r l e w p D B : ℕ}

/-- A charge of 9/2 per remaining dimension suffices on this interval. -/
theorem narrowInt {l e c w p D B : ℤ} (hl:0<l) (he:3*l≤2*e) (eh:e≤2*l) (hc:3*l≤c)
    (hw:0≤w) (hm:w≤l) (hp:w≤p) (d:0≤D) (h48:c*(e*w-l*p)<l*D)
    (bill:9*(l-w)≤2*B) (h50:D+B*(p-w)≤p*(e-p)) : False := by
  have a:0<e-l:=by omega
  have en:0≤e:=by omega
  have m:0≤l-w:=by omega
  have g:0≤p-w:=by omega
  have rate:2*(e*e)≤9*(e-l)*l:=by
    nlinarith only [mul_nonneg (show 0≤2*e-3*l by omega) (show 0≤3*l-e by omega)]
  have q:e*e*(l-w)≤B*(e-l)*l:=by
    linarith only [mul_le_mul_of_nonneg_right rate m,mul_le_mul_of_nonneg_right bill (mul_nonneg a.le hl.le)]
  have pay:=mul_nonneg (sub_nonneg.mpr q) g
  have upper:=mul_le_mul_of_nonneg_left h50 (mul_nonneg a.le hl.le)
  by_cases left:e*w-l*p<0
  · have pos:=mul_pos (show 0<e*(l-w)+(e-l)*p by
      by_cases h:p=0
      · subst p;linarith only [left,mul_nonneg en hw]
      exact add_pos_of_nonneg_of_pos (mul_nonneg en m) (mul_pos a (by omega)))
      (neg_pos.mpr left)
    linarith only [upper,pay,pos,mul_nonneg (mul_nonneg a.le hl.le) d]
  have z:=le_of_not_gt left
  have fee:0≤c*(e-l)-e*l:=by
    linarith only [mul_nonneg (show 0≤c-3*l by omega) a.le,mul_le_mul_of_nonneg_right he hl.le]
  have high:=mul_le_mul_of_nonneg_left upper hl.le
  have low:=mul_lt_mul_of_pos_left h48 (mul_pos a hl)
  have lin:=mul_nonneg (add_nonneg (mul_nonneg fee hl.le)
    (mul_nonneg (mul_nonneg (sub_nonneg.mpr eh) en) hw)) z
  linarith only [high,low,mul_nonneg hl.le pay,lin,mul_nonneg a.le (sq_nonneg (e*w-l*p))]

theorem narrowNat (hl:43≤l) (he:3*l≤2*e) (eh:e<2*l) (hc:3*l≤c) (price:c*e≤r*l)
    (hm:w≤l) (hp:w≤p) (top:p≤e) (h48:1+r*w≤D+c*p)
    (bill:9*(l-w)≤2*B) (h50:D+B*(p-w)≤p*(e-p)) : False := by
  have cost:=Nat.mul_le_mul_right w price
  have orig:=Nat.mul_le_mul_left l h48
  zify [hm,hp,top] at bill h50
  zify at hl he eh hc hm hp cost orig
  apply narrowInt (by omega : 0<(l:ℤ)) he (by omega) hc (Int.natCast_nonneg w) hm hp
    (Int.natCast_nonneg D) _ bill h50
  linarith only [orig,cost,hl]

theorem narrowBank (ha:25≤a) (ab:a≤b) (he:3*(a+b-2)≤2*e) (eh:e<2*(a+b-2)) :
    Bank29.Feasible a b e 4 := by
  let d:=(e+4)/b+1
  let x:=(e+4)%b
  let y:=b-(x+1)
  have hd:2≤d:=Nat.succ_le_succ ((Nat.le_div_iff_mul_le (by omega : 0<b)).mpr (by omega))
  have dd:d≤4:=Nat.succ_le_of_lt ((Nat.div_lt_iff_lt_mul (by omega : 0<b)).mpr (by omega))
  have xy:x+y+1=b:=by
    have xm:x<b:=Nat.mod_lt _ (by omega)
    unfold y;omega
  have val {q:ℕ} (lo:d-1≤q) :
      1+(4+1-q)*(d-1)≤a ∧ 1≤Bank29.P a 4 d q ∧
        a-7≤Bank29.U a 4 d q ∧ a-7≤Bank29.H a 4 d q := by
    have t:1+(4+1-q)*(d-1)≤7:=by
      generalize d=d' at hd dd lo ⊢
      interval_cases d' <;> omega
    unfold Bank29.H Bank29.P Bank29.U Bank29.V
    omega
  obtain ⟨h₁,p₁,u₁,v₁⟩:=val (q:=d) (by omega)
  obtain ⟨h₂,p₂,u₂,v₂⟩:=val le_rfl
  have add {f:ℕ→ℕ} {n:ℕ} (g:n≤f d) (j:n≤f (d-1)):
      (b-1)*n≤Bank29.after d x y f:=by
    rw [show b-1=x+y by omega,add_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ g) (Nat.mul_le_mul_left _ j)
  have cap:4*4+4*d*(a-(4+1))≤(b-1)*(a-7):=by
    have t:=Nat.mul_le_mul_right (a-7) (show 24≤b-1 by omega)
    have v:=Nat.mul_le_mul_right (a-(4+1)) (show 4*d≤16 by omega)
    omega
  exact ⟨hd,by omega,h₁,fun _=>h₂,le_trans (by omega : 4*4≤(b-1)*1) (add p₁ p₂),
    le_trans (by omega : 4*d*(a-(4+1))≤(b-1)*(a-7)) (add u₁ u₂),cap.trans (add v₁ v₂)⟩

theorem halfGrid (st:Strict a b c) (ha:25≤a) (edge:L a b+5≤c)
    (he:3*L a b≤2*deficit a b c) (eh:deficit a b c<2*L a b) :
    GridSpan a b c (expected a b c) := by
  classical
  have ab:=st.ordered₁
  have ll:L a b+2=a+b:=by unfold L;omega
  have hl:43≤L a b:=by omega
  have e0:0<deficit a b c:=by omega
  obtain ⟨eq,price,vol⟩:=volume st.first ab e0
  have vol' : 4*(deficit a b c+1)≤a*b:=by
    have u:=Nat.mul_le_mul_right b ha
    omega
  obtain ⟨hc,_,_,room0⟩:=fiveCost (by omega:12≤a) ab ll he vol' eq price vol
  have se:Bank29.Feasible a b (deficit a b c) 4:=narrowBank ha ab he eh
  have hr:0<expected a b c:=by omega
  have rb:expected a b c≤a*b:=by omega
  have cr:c≤expected a b c:=by
    apply Nat.le_of_mul_le_mul_right _ (show 0<L a b by omega)
    exact (Nat.mul_le_mul_left c (by omega : L a b≤deficit a b c)).trans price
  let j:ℕ:=4
  have ka:j+1<a:=by unfold j;omega
  have kb: j+1≤b:=ka.le.trans ab
  have room:deficit a b c+(j+2)≤expected a b c:=room0
  have mass:a*b-expected a b c≤(j+1)*(a+b-2-(j+1)+1):=by
    unfold deficit L at eh
    unfold j;omega
  let mark:=Fin.castLEEmb (show j+1≤expected a b c by omega)
  have bank:=Bank29.real89 (j:=j) (by unfold j;omega) ka ab rb se mark (Fin (expected a b c-c))
  have E0:0<a*b-expected a b c:=e0
  have base:a+b-2≤a*b-expected a b c:=by unfold deficit L at he;omega
  by_contra bad
  obtain ⟨mu,p0,w,p,mx,cap,peak,pc,wp,pe,fix,ub,att,_⟩ :=
    paper_true_any_k_physical_record_gives_small_w_B2_at_original_peak (k:=j) hr rb cr E0 ka.le kb bad mark bank
  have pe':p≤deficit a b c:=pe
  let D:=1+expected a b c*w-c*p
  have right:1+expected a b c*w≤D+c*p:=by unfold D;omega
  by_cases high : 2*j≤w
  · obtain ⟨wl,_,s50⟩:=paper724_both_strong_49_50_on_the_genuine_expanded_plane_at_two_h1730
      (τ:=j+1) (h:=j) hr rb cr (by omega) (by omega) (by omega) ka.le kb le_rfl
      (by omega) ka.le kb base mass (by omega) room
      bad mx pc wp pe fix cap peak ub att (by omega) price E0 rfl (by omega) ab edge high mark bank
    exact narrowNat (B:=(j+1)*(L a b-w)) hl he eh hc price wl.le wp pe' right (by unfold j;omega) s50
  have len:2*(j+1)-3+j≤a+b-2:=by unfold j;omega
  have best:=cycle704 (h:=j) hr rb cr (by omega) ka.le kb bad mx pc wp pe fix cap peak ub att E0
    rfl (by omega) ab edge (by omega) len mark bank
  have q:9*(L a b-w)≤2*charge705 (L a b) j w:=by
    unfold j at high
    unfold charge705 j
    interval_cases w <;> omega
  exact narrowNat hl he eh hc price (by unfold j at high;omega) wp pe' right q best

#print axioms halfGrid
end RectangularH3.Upper.Ridge.FC
namespace RectangularH3.Reduction980
open Backwards107 Backwards107.YearEnd Upper.Ridge
set_option Elab.async false
set_option maxHeartbeats 24000000
set_option maxRecDepth 140000

def small (P : Scope) : Scope := fun a b c =>
  P a b c ∧ (12 ≤ a → 44 ≤ b → 2 * deficit a b c < 3 * L a b)

theorem second (P : Scope) : RootPortSecond198 P ↔ RootPortSecond198 (small P) := by
  constructor
  · intro g a b c st p
    exact g st ⟨p.1.1,p.2⟩
  intro g a b c st p lim
  by_cases hx : 12 ≤ a → 44 ≤ b → 2 * deficit a b c < 3 * L a b
  · exact g st ⟨⟨p.1,hx⟩,p.2⟩ lim
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ hh
  have strict : deficit a b c < 3*b := by
    by_contra! z
    apply hh
    right; left
    rw [le_antisymm lim z]
    simp
  have ha : 12≤a := by by_contra! f;exact hx (by omega)
  have hb : 44≤b := by by_contra! f;exact hx (by omega)
  exact fiveGrid st ha hb (le_of_not_gt fun w=>hx (fun _ _=>w)) strict

def tailBox (P : Scope) : Scope := fun a b r =>
  P a b r ∧ (12 ≤ a → 44 ≤ b → (16 ≤ a ∨ 4*(a*b-r+1) ≤ a*b) → 3*L a b < a*b-r)

theorem box (P:Scope) : Box193 P ↔ Box193 (tailBox P) := by
  constructor
  · intro g a b r p
    exact g a b r p.1
  intro g a b r p bound
  by_cases hx : 12 ≤ a → 44 ≤ b → (16 ≤ a ∨ 4*(a*b-r+1) ≤ a*b) → 3*L a b < a*b-r
  · exact g a b r ⟨p,hx⟩ bound
  intro _ _ _ _ _
  obtain ⟨ha,ab,hr,rb,interval,_,_,he⟩:=bound
  obtain ⟨st,eq⟩:=direct_rank_top_window0711 ha ab hr rb interval
  let c:=smallRankHigh0225 a b r
  have er:expected a b c=r:=eq
  have de:deficit a b c=a*b-r:=by unfold deficit; rw [er]
  have h12:12≤a:=by by_contra! f;exact hx (by omega)
  have h44:44≤b:=by by_contra! f;exact hx (by omega)
  have side:16≤a ∨ 4*(a*b-r+1)≤a*b:=by by_contra! f;exact hx (by omega)
  have cap:deficit a b c ≤ 3*L a b:=by rw [de];by_contra! f;exact hx (fun _ _ _=>f)
  have lo:3*L a b≤2*deficit a b c:=by unfold L;omega
  change GridSpan a b c r
  rw [←er]
  rcases side with h|h
  · exact highGrid st h h44 lo cap
  · exact wideGrid st h12 h44 lo (by omega) cap

def remaining : Prop :=
  RootPortSecond198 (small (Charge101.unmet Unified93.second)) ∧
  Box193 (tailBox Unified109.finiteA) ∧
  Box193 (tailBox (Charge101.unmetBox Unified93.fb))

theorem reduced : Unified269.three979 ↔ remaining :=
  and_congr (second _) (and_congr (box _) (box _))

#print axioms reduced
end RectangularH3.Reduction980
namespace RectangularH3.Reduction980
open Backwards107 Backwards107.YearEnd Upper.Ridge
set_option Elab.async false
set_option maxHeartbeats 32000000
set_option maxRecDepth 160000

def bounds986 (a b c : ℕ) : Prop :=
  ∀ j:ℕ, 5≤j → j+8≤a → 3*j*j+5*j≤2*b → (j-2)*(deficit a b c-L a b)<L a b

def thin (P:Scope) : Scope := fun a b c =>
  small P a b c ∧ bounds986 a b c ∧ ¬FC.paid985 a b c

def restBox (P:Scope) : Scope := fun a b r =>
  tailBox P a b r ∧ ¬FC.paid985 a b (smallRankHigh0225 a b r)

theorem thinSecond (P:Scope) : RootPortSecond198 P ↔ RootPortSecond198 (thin P) := by
  refine (second P).trans ?_
  constructor
  · intro g a b c st p
    exact g st ⟨p.1.1,p.2⟩
  intro g a b c st p lim
  by_cases hx : bounds986 a b c ∧ ¬FC.paid985 a b c
  · exact g st ⟨⟨p.1,hx⟩,p.2⟩ lim
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ hh
  have strict : deficit a b c < 3*b := by
    by_contra! z
    apply hh
    right;left
    rw [le_antisymm lim z]
    simp
  by_contra bad
  apply hx
  refine ⟨?_,fun u=>bad (FC.accept985 st u)⟩
  intro j hj ha hb
  by_contra! z
  exact bad (uniform st hj ha hb z strict)

theorem trimBox (P:Scope) : Box193 P ↔ Box193 (restBox P) := by
  refine (box P).trans ?_
  constructor
  · intro g a b r p
    exact g a b r p.1
  intro g a b r p window
  by_cases h:FC.paid985 a b (smallRankHigh0225 a b r)
  · intro _ _ _ _ _
    obtain ⟨ha,ab,hr,rb,interval,_⟩:=window
    obtain ⟨st,eq⟩:=direct_rank_top_window0711 ha ab hr rb interval
    have t:=FC.accept985 st h
    rw [eq] at t
    exact t
  exact g a b r ⟨p,h⟩ window

def finalThree : Prop :=
  RootPortSecond198 (thin (Charge101.unmet Unified93.second)) ∧
  Box193 (restBox Unified109.finiteA) ∧
  Box193 (restBox (Charge101.unmetBox Unified93.fb))

theorem after986 : Unified269.three979 ↔ finalThree :=
  and_congr (thinSecond _) (and_congr (trimBox _) (trimBox _))

theorem residual986 : Unified269.residual ↔ finalThree :=
  Unified269.residual979.trans after986

theorem checkA : GridSpan 13 18 77 (expected 13 18 77) := by
  exact FC.apply985 (j:=4) (x:=64) (y:=64) ⟨by decide,by decide,by decide,by decide⟩
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
theorem checkB : GridSpan 47 187 352 (expected 47 187 352) := by
  exact FC.apply985 (j:=17) (x:=3491) (y:=3491) ⟨by decide,by decide,by decide,by decide⟩
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

#check residual986
#print axioms after986
#print axioms residual986
#print axioms checkA
#print axioms checkB
end RectangularH3.Reduction980
namespace RectangularH3.Reduction980
open Backwards107 Backwards107.YearEnd Upper.Ridge
set_option Elab.async false
set_option maxHeartbeats 24000000
set_option maxRecDepth 150000
variable {a b c:ℕ}

theorem allIntervals (st:Strict a b c) (v:Certificate987.range a b)
    (edge:L a b+5≤c) (high:3*b<deficit a b c) (big:2*L a b≤deficit a b c)
    (bound:1000*deficit a b c≤a*b*Certificate987.rate a b) :
    GridSpan a b c (expected a b c) := by
  have u:Certificate987.first a b≤deficit a b c:=max_le high big
  have w:deficit a b c≤Certificate987.last a b:=
    (Nat.le_div_iff_mul_le (by decide:0<1000)).mpr (by rw [mul_comm];exact bound)
  obtain ⟨j,x,y,hx,hy,buy,fit⟩:=Certificate987.uniform v u w
  exact FC.apply985 st (le_trans (by decide : 7≤13) v.1) edge big hx hy buy fit

theorem boundedFB (st:Strict a b c) (ha:25≤a) (aa:a≤47) (width:b<4*a)
    (edge:L a b+5≤c) (high:3*b<deficit a b c)
    (bound:1000*deficit a b c≤a*b*Certificate987.rate a b) :
    GridSpan a b c (expected a b c) := by
  have ab:=st.ordered₁
  by_cases big:2*L a b≤deficit a b c
  · exact allIntervals st ⟨by omega,aa,ab,by omega,fun _=>width⟩ edge high big bound
  · exact FC.halfGrid st ha edge (by unfold L;omega) (by omega)

def beyond (P:Scope) : Scope := fun a b r =>
  restBox P a b r ∧ (Certificate987.range a b → 25≤a ∨ 2*L a b≤a*b-r →
      a*b*Certificate987.rate a b<1000*(a*b-r))

theorem box988 (P:Scope) : Box193 P ↔ Box193 (beyond P) := by
  refine (trimBox P).trans ?_
  constructor
  · intro g a b r p
    exact g a b r p.1
  intro g a b r p window
  by_cases ht:Certificate987.range a b → 25≤a ∨ 2*L a b≤a*b-r →
      a*b*Certificate987.rate a b<1000*(a*b-r)
  · exact g a b r ⟨p,ht⟩ window
  intro _ _ _ _ _
  obtain ⟨ha,ab,hr,rb,interval,_,edge,he⟩:=window
  obtain ⟨st,eq⟩:=direct_rank_top_window0711 ha ab hr rb interval
  let c:=smallRankHigh0225 a b r
  have er:expected a b c=r:=eq
  have de:deficit a b c=a*b-r:=by unfold deficit;rw [er]
  change GridSpan a b c r
  rw [←er]
  by_contra bad
  apply ht
  intro grid side
  by_contra! bound
  rw [←de] at bound he
  apply bad
  rcases side with h|h
  · exact boundedFB st h grid.2.1 (grid.2.2.2.2 h) edge he bound
  · rw [←de] at h
    exact allIntervals st grid edge he h bound

def open988 : Prop :=
  RootPortSecond198 (thin (Charge101.unmet Unified93.second)) ∧
  Box193 (beyond Unified109.finiteA) ∧ Box193 (beyond (Charge101.unmetBox Unified93.fb))

theorem reduce988 : Unified269.three979 ↔ open988 :=
  and_congr (thinSecond _) (and_congr (box988 _) (box988 _))

theorem exact988 (h:H3Exact ↔ Unified269.residual):H3Exact ↔ open988 :=
  (Unified269.exact979 h).trans reduce988

#check boundedFB
#check reduce988
#print axioms allIntervals
#print axioms boundedFB
#print axioms reduce988
#print axioms exact988
end RectangularH3.Reduction980

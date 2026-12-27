import ThirdCells
open RectangularH3 RectangularH3.Backwards107 RectangularH3.PaperPencil
open RectangularH3.Backwards107.YearEnd
namespace RectangularH3.V24Third
set_option maxHeartbeats 4500000

/- Adapted from WUpperOriginal, WUpperStrong, WPhysical and WEvery.
   The original physical matrices now use Upper.allTests. -/
open RectangularH3.PaperPencil
/-- Original small weight 3w≤4a, true quadratic width but NO cap on a, j, k, or independent loss estimates. -/
theorem coarse {a b l c E r w p D:ℕ}
    (lo:25≤a) (quad:threshold (a^2)≤b) (len:l+2=a+b) (gt:3*b<E)
    (upper:2*l≤c+5) (cap:(3*l-5)*E≤a*b*l) (rank:c*E≤r*l)
    (wp:0<w) (wl:w<l) (pw:w<p) (pe:p≤E) (raw48:1+r*w≤D+c*p):
    let j:=⌈(E:ℚ)/l+5/((l:ℚ)-5)⌉₊;let k:=j+2
    3≤j → 3*j≤a+2 → 3*w≤4*a → D+k*(l-w)*(p-w)≤p*(E-p)+k*(k-1)*(p-w) → False:=by
  let Q:ℚ:=(E:ℚ)/l;let C:ℚ:=(c:ℚ)/l;let x:ℚ:=(w:ℚ)/l;let y:ℚ:=(p:ℚ)/E
  let j:=⌈Q+5/((l:ℚ)-5)⌉₊;let k:=j+2
  change 3≤j → 3*j≤a+2 → 3*w≤4*a → _ → False
  intro jmin boundJ small raw50
  have sq2:25*a≤a^2:=by
    rw [Nat.pow_two];exact Nat.mul_le_mul_right a (by omega)
  have sq : a^2≤3*b := by unfold threshold at quad;omega
  have wid:16*a≤b:=by
    unfold threshold at quad;rw [Nat.pow_two,Nat.sqrt_eq] at quad;omega
  have jb:3*j≤a+2:=boundJ
  have kmin:5≤k:=by dsimp [k];omega
  have kmax:k<a:=by dsimp [k];omega
  have ep:0<E:=by omega
  have lk:0<l:=by omega
  have hl:0<(l:ℚ):=by exact_mod_cast lk
  have he:0<(E:ℚ):=by exact_mod_cast ep
  have eq:Q*(l:ℚ)=E:=div_mul_cancel₀ _ hl.ne'
  have denom:3*b≤3*l-5:=by omega
  have scaled:(3*b)*E≤a*b*l:=(Nat.mul_le_mul_right E denom).trans cap
  have bm:b*(3*E)≤b*(a*l):=by simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using scaled
  have top:3*E≤a*l:=Nat.le_of_mul_le_mul_left bm (by omega)
  have bot:5*l≤2*E:=by omega
  have qlo:5/2≤Q:=by
    apply (le_div_iff₀ hl).mpr;have h:(5:ℚ)*l≤2*E:=by exact_mod_cast bot
    linarith
  have qhi:3*Q≤(a:ℚ):=by
    change 3*((E:ℚ)/l)≤a;rw [←mul_div_assoc];apply (div_le_iff₀ hl).mpr
    exact_mod_cast top
  have wQ:(a:ℚ)^2≤3*l:=by exact_mod_cast (show a^2≤3*l by omega)
  have wL:16*(a:ℚ)≤l:=by exact_mod_cast (show 16*a≤l by omega)
  have hinc:Q≤(j:ℚ):=by
    have z:Q+5/((l:ℚ)-5)≤(j:ℚ):=Nat.le_ceil _
    have ll:(5:ℚ)≤l:=by exact_mod_cast (show (5:ℕ)≤l by omega)
    have ld:0≤(l:ℚ)-5:=sub_nonneg.mpr ll
    linarith only [z,div_nonneg (by norm_num:0≤(5:ℚ)) ld]
  have inc:Q+2≤(k:ℚ):=by change Q+2≤((j+2:ℕ):ℚ);push_cast;linarith only [hinc]
  have cc:(2:ℚ)*l-5≤C*l:=by
    rw [show C*(l:ℚ)=c from div_mul_cancel₀ _ hl.ne']
    have o:(2:ℚ)*l≤(c:ℚ)+5:=by exact_mod_cast upper
    linarith
  let K:=Q^2/(Q-1)
  have kk:K*(Q-1)=Q^2:=div_mul_cancel₀ _ (by linarith only [qlo])
  have xp:0<x:=div_pos (by exact_mod_cast wp) hl
  have xl:x<1:=(div_lt_one hl).mpr (by exact_mod_cast wl)
  have yl:y≤1:=(div_le_one he).mpr (by exact_mod_cast pe)
  have wx:(w:ℚ)=(l:ℚ)*x:=by dsimp [x];field_simp
  have py:(p:ℚ)=Q*l*y:=by rw [eq];dsimp [y];field_simp
  obtain ⟨h48,h50⟩:=wide_u6_from_true_rank_48_and_shared50_1207 lk ep (by omega:0<k)
    wl.le pw.le pe rank raw48 raw50
  apply costs (by exact_mod_cast lo) wQ wL qlo qhi inc
    (by exact_mod_cast (show 3*k≤a+8 by unfold k;omega)) kk cc (by exact_mod_cast (show 3*w≤4*a by exact small)) wx py xp xl yl
    (by exact_mod_cast pw) (Nat.cast_nonneg D) h48 h50

open RectangularH3.PaperPencil
/-- True original (49)/(50), actual 51 at the original j, any a on the genuine quadratic-width region. -/
theorem strong {a b l c E r w p D:ℕ}
    (lo:25≤a) (quad:threshold (a^2)≤b) (len:l+2=a+b) (gt:3*b<E)
    (upper:2*l≤c+5) (_cap:(3*l-5)*E≤a*b*l) (rank:c*E≤r*l)
    (wp:0<w) (wl:w<l) (pw:w<p) (pe:p≤E) (raw48:1+r*w≤D+c*p)
    (raw49:D+(p-w)*(l-w)≤w*(E-p)):
    let j:=⌈(E:ℚ)/l+5/((l:ℚ)-5)⌉₊;let k:=j+2
    3*j≤a+2 → D+k*(l-w)*(p-w)≤p*(E-p) → False:=by
  let j:=⌈(E:ℚ)/l+5/((l:ℚ)-5)⌉₊;let k:=j+2
  change 3*j≤a+2 → D+k*(l-w)*(p-w)≤p*(E-p) → False
  intro jb raw50
  have sq2:25*a≤a^2:=by
    rw [Nat.pow_two];exact Nat.mul_le_mul_right a (by omega)
  have sq : a^2≤3*b := by unfold threshold at quad;omega
  have wid:16*a≤b:=by
    unfold threshold at quad;rw [Nat.pow_two,Nat.sqrt_eq] at quad;omega
  have sizes:=sizes lo quad len gt upper jb
  change (E:ℚ)<((j:ℚ)+2)*(l-((j:ℚ)+2)+1) ∧
    (E:ℚ)^2≤((j:ℚ)+2)*l*(E-l) ∧ (l:ℚ)^2≤(((j:ℚ)+2-1)*l-E)*(c-l) at sizes
  have sA: (((E:ℚ)^2:ℚ):ℝ)≤((((j:ℚ)+2)*l*(E-l):ℚ):ℝ):=(Rat.cast_le (K:=ℝ)).mpr sizes.2.1
  have sB: (((l:ℚ)^2:ℚ):ℝ)≤(((((j:ℚ)+2-1)*l-E)*(c-l):ℚ):ℝ):=(Rat.cast_le (K:=ℝ)).mpr sizes.2.2
  push_cast at sA sB
  have ks:(k:ℝ)=(j:ℝ)+2:=by dsimp [k];push_cast;ring
  have a48:(1:ℝ)+(r:ℝ)*w≤(D:ℝ)+c*p:=by exact_mod_cast raw48
  apply paper_727_contradiction_from_51 E l c r p w D k (by exact_mod_cast (show 25≤l by omega))
    (by exact_mod_cast (show 9*l≤4*E by omega)) (by exact_mod_cast upper)
    (by rw [ks];exact sA) (by rw [ks];exact sB) (by exact_mod_cast rank)
    (by exact_mod_cast wp) (by exact_mod_cast wl) (by exact_mod_cast pw) (by exact_mod_cast pe) (Nat.cast_nonneg _)
    (by linarith only [a48])
  · have h:(D:ℝ)+((p-w:ℕ):ℝ)*((l-w:ℕ):ℝ)≤(w:ℝ)*((E-p:ℕ):ℝ):=by exact_mod_cast raw49
    simpa only [Nat.cast_sub pw.le,Nat.cast_sub wl.le,Nat.cast_sub pe] using h
  · have h:(D:ℝ)+(k:ℝ)*((l-w:ℕ):ℝ)*((p-w:ℕ):ℝ)≤(p:ℝ)*((E-p:ℕ):ℝ):=by exact_mod_cast raw50
    simpa only [Nat.cast_sub pw.le,Nat.cast_sub wl.le,Nat.cast_sub pe] using h

open RectangularH3.PaperPencil
open Matrix LinearMap Module MvPolynomial RectangularH3.SharedSpine
noncomputable section
/-- Fixed physical all-q original record feeds mixed ranks at the same peak for all a≥25 with a²≤3b. -/
theorem mixed
    (a b c:ℕ)(lo:25≤a)(quad:threshold (a^2)≤b)(edge:2*(a+b-2)≤c+5)
    (crit:c≤(a-1)*(b-1))(high:3*b<deficit a b c):
    let r:=expected a b c;let L:=a+b-2;let E:=deficit a b c
    let j:=⌈(E:ℚ)/L+5/((L:ℚ)-5)⌉₊;let k:=j+2
    ¬GridSpan a b c r→∀(mark:Fin k↪Fin r),
    (∀q:MvPolynomial (HighRealRows2227 (Fin k) (Fin (a-k)) (Fin (b-k))×Fin (a*b-r)) ℂ,q≠0→
      ∃(dy:Fin k→Fin (b-k)→Fin b→ℂ)(dx:Fin (a-k)→Fin a→ℂ)(v:HighS2135 a b r (Fin (r-c))→ℂ)
        (N:Matrix (Fin a×Fin b) (Fin (a*b-r)) ℂ),
      (highRadial2135 (paperRawX1716 v) (paperRawY1716 v)).rank=r ∧ Function.Injective N.mulVec ∧
      range N.mulVecLin=ker (highRadial2135 (paperRawX1716 v) (paperRawY1716 v)).mulVecLin ∧
      eval (fun t=>((high_real_alias_poly2227 mark dy dx).map (eval v)*N) t.1 t.2) q≠0)→
    ∃(mu p0 w p:ℕ)(mx:Fin (r+1)→ℕ),
       (∀u:PaperRawPairVars1716 a b r (Fin (r-c))→ℂ,((paperRawKernelPoly1716 a b r (Fin (r-c))).map (eval u)).rank≤mu) ∧
       HighTruePWPeak2227 (a:=a) (b:=b) (r:=r) (Fin (r-c)) mu p0 w ∧ p0≤c ∧ w≤p ∧ p≤E ∧
       p=E+r*w+r-mx 0 ∧
       (∀u F,paperRawPairLayer1716 mu u F→∀(t:Fin (r+1))(s:Fin t.val↪Fin r),
         ((paperRawSubsetPolyP60 a b r t.val (Fin (r-c)) s).map (eval (Sum.elim u F))).rank≤mx t) ∧
       (∃u F,paperRawPairLayer1716 mu u F ∧ ∀(t:Fin (r+1))(s:Fin t.val↪Fin r),
         ((paperRawSubsetPolyP60 a b r t.val (Fin (r-c)) s).map (eval (Sum.elim u F))).rank=mx t) ∧
       4*a<3*w ∧ (k-1)+(a-1)≤w :=by
  classical
  intro r l E j k bad mark offer
  have len:l+2=a+b:=by dsimp only [l];omega
  have sq2:25*a≤a^2:=by
    rw [Nat.pow_two];exact Nat.mul_le_mul_right a (by omega)
  have sq : a^2≤3*b := by unfold threshold at quad;omega
  have wid:16*a≤b:=by
    unfold threshold at quad;rw [Nat.pow_two,Nat.sqrt_eq] at quad;omega

  have edge':2*l≤c+5:=edge
  have lc:a+b-2≤c:=by omega
  obtain ⟨cr,ab,_⟩:=paper_third_rank_range_p60 (a:=a) (b:=b) (c:=c) (by omega) (by omega) lc crit
  change c≤r at cr;change r≤a*b at ab
  have hr:0<r:=by omega
  have hu:(3*l-5)*E≤a*b*l:=wide812_true_upper_ceil_input1103 lo (by omega) edge
  have rank:c*E≤r*l:=(paper_expected_two_rank_bounds_p60 (a:=a) (b:=b) (c:=c) (by omega) (by omega) lc ab).1
  have room:c+E≤r:=wide_up_to_twelve_and_extended_original_upper_room1526
    (by omega:4≤a) (by omega:a≤b) (by change 15≤a+b-2;omega) (by omega) edge high
  obtain ⟨jmin,jb,_⟩:=Upper.balanced lo (by omega) quad edge high
  change 3≤j at jmin;change 3*j≤a+2 at jb
  have k5:5≤k:=by dsimp only [k];omega
  have ka:k<a:=by dsimp only [k];omega
  have er:0<a*b-r:=by change 3*b<a*b-r at high;omega
  have kb:k≤b:=by omega
  obtain ⟨mu,p0,w,p,mx,cap,pk,pc,wp,pe,idim,ub,att,coarse⟩:=
    paper_true_any_k_physical_record_gives_small_w_B2_at_original_peak (k:=j+1) hr ab cr er
      ka.le kb bad mark offer
  refine ⟨mu,p0,w,p,mx,cap,pk,pc,wp,pe,idim,ub,att,?_⟩
  suffices big:4*a<3*w by exact ⟨big,by omega⟩
  by_contra! sw
  have wl:w<l:=by omega
  let D:=1+r*w-c*p
  have actual:D+k*(l-w)*(p-w)≤p*(E-p)+k*(k-1)*(p-w):=by
    rw [show k-1=j+1 by omega]
    exact coarse wl.le
  have weak:D+k*(l-(k-1))*(p-w)≤p*(E-p)+k*w*(p-w):=
    (paper_true_private_count_exactly_coarse_B2_all_k D k l w (p-w) (p*(E-p)) (by omega) wl.le).mpr actual
  have pw:w<p:=paper_true_expanded_weak_50_forces_p_gt_w room wp weak
  have wn:w≠0:=by
    intro wz
    have sizes:=sizes lo quad len high edge' jb
    change (E:ℚ)<((j:ℚ)+2)*(l-((j:ℚ)+2)+1) ∧ _ at sizes
    have eq:((l-(k-1):ℕ):ℚ)=(l:ℚ)-(j+2)+1:=by
      rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega:1≤k)]
      simp only [k,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one];ring
    have szq:(E:ℚ)<(k:ℚ)*((l-(k-1):ℕ):ℚ):=by
      rw [eq];simpa only [k,Nat.cast_add,Nat.cast_ofNat] using sizes.1
    have sz:E<k*(l-(k-1)):=by exact_mod_cast szq
    have zeroWeak:D+k*(l-(k-1))*p≤p*(E-p):=by
      simpa only [wz,Nat.sub_zero,Nat.mul_zero,Nat.zero_mul,Nat.add_zero] using weak
    have rawLE:k*(l-(k-1))*p≤p*E:=
      (Nat.le_add_left _ _).trans (zeroWeak.trans (Nat.mul_le_mul_left p (Nat.sub_le E p)))
    rw [Nat.mul_comm p E] at rawLE
    exact (Nat.not_le_of_lt sz) (Nat.le_of_mul_le_mul_right rawLE (by omega:0<p))
  have raw:1+r*w≤D+c*p:=by dsimp only [D];omega
  exact RectangularH3.V24Third.coarse lo quad len high edge' hu rank
    (by omega) wl pw pe raw jmin jb sw actual
end

open RectangularH3.PaperPencil
open Matrix LinearMap Module MvPolynomial RectangularH3.SharedSpine
noncomputable section
/-- Arbitrary unbounded axis, actual original co-moving profile and actual same-mark physical all-q supply. -/
theorem record
    (a b c:ℕ)(lo:25≤a)(quad:threshold (a^2)≤b)(edge:2*(a+b-2)≤c+5)
    (crit:c≤(a-1)*(b-1))(high:3*b<deficit a b c):
    let r:=expected a b c;let L:=a+b-2;let E:=deficit a b c
    let j:=⌈(E:ℚ)/L+5/((L:ℚ)-5)⌉₊;let k:=j+2
    ∀(mark:Fin k↪Fin r),
    (∀q:MvPolynomial (HighRealRows2227 (Fin k) (Fin (a-k)) (Fin (b-k))×Fin (a*b-r)) ℂ,q≠0→
      ∃(dy:Fin k→Fin (b-k)→Fin b→ℂ)(dx:Fin (a-k)→Fin a→ℂ)(v:HighS2135 a b r (Fin (r-c))→ℂ)
        (N:Matrix (Fin a×Fin b) (Fin (a*b-r)) ℂ),
      (highRadial2135 (paperRawX1716 v) (paperRawY1716 v)).rank=r ∧ Function.Injective N.mulVec ∧
      range N.mulVecLin=ker (highRadial2135 (paperRawX1716 v) (paperRawY1716 v)).mulVecLin ∧
      eval (fun t=>((high_real_alias_poly2227 mark dy dx).map (eval v)*N) t.1 t.2) q≠0)→
    GridSpan a b c r:=by
  classical
  intro r L E j k mark offer
  by_contra bad
  change 2*L≤c+5 at edge;change 3*b<E at high
  have la:L+2=a+b:=by dsimp only [L];omega
  have sq2:25*a≤a^2:=by
    rw [Nat.pow_two];exact Nat.mul_le_mul_right a (by omega)
  have sq : a^2≤3*b := by unfold threshold at quad;omega
  have wid:16*a≤b:=by
    unfold threshold at quad;rw [Nat.pow_two,Nat.sqrt_eq] at quad;omega

  have lc:L≤c:=by omega
  obtain ⟨cr,ab,_⟩:=paper_third_rank_range_p60 (a:=a) (b:=b) (c:=c) (by omega) (by omega) lc crit
  change r≤a*b at ab;change c≤r at cr
  have hu:(3*L-5)*E≤a*b*L:=wide812_true_upper_ceil_input1103 lo (by omega) edge
  have budget:c*E≤r*L:=(paper_expected_two_rank_bounds_p60 (a:=a) (b:=b) (c:=c) (by omega) (by omega) lc ab).1
  have room:c+E≤r:=wide_up_to_twelve_and_extended_original_upper_room1526
    (by omega:4≤a) (by omega:a≤b) (by change 15≤a+b-2;omega) (by omega) edge high
  let h:=j+1
  have kh:k=h+1:=rfl
  obtain ⟨jmin,jb,_⟩:=Upper.balanced lo (by omega) quad edge high
  change 3≤j at jmin;change 3*j≤a+2 at jb
  have k5:5≤k:=by dsimp only [k];omega
  have ka:k<a:=by dsimp only [k];omega
  have hr:0<r:=by omega
  have E0:0<E:=by omega
  obtain ⟨mu,p0,w,p,mx,cap,peak,pc,wp,pe,fix,ub,att,big,mixed⟩:=
    mixed a b c lo quad edge crit high bad mark offer
  have wpos:0<w:=by omega
  have mixed':h+(a-1)≤w:=by omega
  have sizes:=sizes lo quad la high edge jb
  change (E:ℚ)<((j:ℚ)+2)*(L-((j:ℚ)+2)+1) ∧ _ at sizes
  have eq:((L-k+1:ℕ):ℚ)=(L:ℚ)-(j+2)+1:=by
    rw [Nat.cast_add,Nat.cast_sub (by omega),Nat.cast_one]
    simp only [k,Nat.cast_add,Nat.cast_ofNat]
  have sm:(E:ℚ)<(k:ℚ)*((L-k+1:ℕ):ℚ):=by
    rw [eq];simpa only [k,Nat.cast_add,Nat.cast_ofNat] using sizes.1
  have mass:E≤k*(a+b-2-k+1):=by
    change E≤k*(L-k+1);exact_mod_cast sm.le
  let D:=1+r*w-c*p
  obtain ⟨wL,s49,s50⟩:=paper_any_k_same_expanded_original_profile_gives_both_strong_bounds
    (τ:=k) (h:=h) hr ab cr (by omega) (by omega) (by omega) ka.le (by omega) kh.le
    (by omega) (by omega) (by omega) (by omega:L≤E) mass (by omega) ((show E+(k+1)≤r by omega))
    bad mx pc wp pe fix cap peak ub att (by omega:E≤r) budget E0 mixed' mark offer
  have pg:w<p:=by
    apply paper_true_expanded_weak_50_forces_p_gt_w (k:=0) (n:=0) room wp
    simpa only [Nat.zero_mul,Nat.zero_add,Nat.add_zero] using (show D≤p*(E-p) from (Nat.le_add_right _ _).trans s50)
  have bd:1+r*w≤D+c*p:=by dsimp only [D];omega
  exact strong lo quad la high edge hu budget
    wpos wL pg pe bd s49 jb s50
/-- Each original strict U4 upper format in this entire quadratic-width band already has
GridSpan. In particular this does not assume a single real/intermediate witness. -/
theorem upperAux
    {a b c:ℕ} (ha:25≤a) (quad:threshold (a^2)≤b) (edge:2*L a b≤c+5)
    (crit:c≤(a-1)*(b-1)) (ex:3*b<deficit a b c):GridSpan a b c (expected a b c):=by
  unfold threshold at quad
  cases b with
  | zero =>
    have pos:0<a^2:=pow_pos (by omega) 2
    omega
  | succ B =>
    obtain ⟨⟨mark⟩,H⟩:=Upper.allTests
       ha quad edge ex (Fin (expected a (B+1) c-c))
    exact record a (B+1) c ha quad edge crit ex mark (H mark)
end


theorem upper {a b c:ℕ} (ha:25≤a) (quad:a^2≤3*b) (wide:16*a≤b) (edge:2*L a b≤c+5)
    (crit:c≤(a-1)*(b-1)) (ex:3*b<deficit a b c) : GridSpan a b c (expected a b c) := by
  have grow : 25*a≤a^2 := by rw [Nat.pow_two];exact Nat.mul_le_mul_right a ha
  rw [Nat.pow_two] at quad
  exact upperAux ha (by unfold threshold;rw [Nat.pow_two,Nat.sqrt_eq];omega) edge crit ex
theorem upper48 {a b c:ℕ} (ha:25≤a) (cap:a≤48) (wide:16*a≤b) (edge:2*L a b≤c+5)
    (crit:c≤(a-1)*(b-1)) (ex:3*b<deficit a b c) : GridSpan a b c (expected a b c) :=
  upper ha (by nlinarith [Nat.mul_le_mul_right a cap]) wide edge crit ex
#print axioms upper
#print axioms upper48
end RectangularH3.V24Third

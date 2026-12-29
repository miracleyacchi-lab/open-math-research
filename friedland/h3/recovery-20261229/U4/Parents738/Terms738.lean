import Flow738

/- V24Cell4.lean, Proof43 -/
section
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
open RectangularH3.EarlyTransport46 RectangularH3.PaperPencil
namespace RectangularH3.V24Central
set_option maxHeartbeats 1800000


def Width4 (a b c : ℕ) : Prop := 4*a≤b ∧ (7*(c-L a b)+22≤b ∨ c-L a b≤12)

lemma width16 {a b c : ℕ} (ha : 25≤a) (hw : 16*a≤b) (hi : c≤L a b+27) :
    Width4 a b c := by unfold Width4;omega

lemma cell4 {a b c t m r D d : ℕ} (ha : 25≤a) (bw : 4*a≤b)
    (hc : a+b-2+t=c) (hm : 2*m=b+D) (hd : D≤13)
    (mt : r < (m+1)*a) (tl : 5≤t) (du : 2*D≤t)
    (dl : D≤d) (dp : 2*d≤t+2) (di : d≤D+2) (top : 4*r<a*(2*b+t)+4) :
    r-b-d≤(b-(m+1))*(c-b-d) := by
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm m] at mt
  let K := b-(m+1)
  have eq : K+D+1=m := by unfold K;omega
  have id : K*a + a*D + a = a*m := by
    rw [←eq]
    ring
  have el : a≤c-b-d := by omega
  change r-b-d≤K*(c-b-d)
  by_cases little : D≤2
  · have := Nat.mul_le_mul_left a little
    have := Nat.mul_le_mul_left K el
    omega
  by_cases edge : t=6
  · have e : D=3 := by omega
    have p : r≤a*m := by
      rw [show 2*b+t=4*m by omega] at top
      nlinarith only [top]
    have := Nat.mul_le_mul_left K el
    rw [e] at id
    omega
  by_cases sm : D≤4
  · have v := Nat.mul_le_mul_left K (show a+1≤c-b-d by omega)
    have := Nat.mul_le_mul_left a sm
    rw [Nat.mul_add,Nat.mul_one] at v
    omega
  have l : 2*a≤K+8 := by omega
  have w := Nat.mul_le_mul_left K (show a+(D-3)≤c-b-d by omega)
  rw [Nat.mul_add,Nat.mul_sub] at w
  have low : K*D≥K*3 := Nat.mul_le_mul_left _ (by omega)
  have pa : 2*a*(D-3)≤(K+8)*(D-3) := Nat.mul_le_mul_right _ l
  rw [Nat.add_mul, Nat.mul_sub (2*a),Nat.mul_sub K, Nat.mul_sub 8] at pa
  rw [Nat.mul_assoc 2 a D,Nat.mul_assoc 2 a 3] at pa
  have cost : a*D ≥ a*4+7*D-24 := by
    have hh := Nat.mul_le_mul_right (D-4) ha
    rw [Nat.mul_sub,Nat.mul_sub] at hh
    omega
  omega
#print axioms cell4
end RectangularH3.V24Central

end

/- V24Data4.lean, Proof43 -/
section
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
open RectangularH3.EarlyTransport46 RectangularH3.PaperPencil
namespace RectangularH3.V24Central
open scoped BigOperators
set_option maxHeartbeats 3500000
noncomputable section
theorem baseData4 {a b c : ℕ} (ha : 25≤a) (bw : 4*a≤b)
    (lo : L a b+5≤c) (cap : c≤L a b+27) :
    Data738 a b c (expected a b c) (expected a b c*(L a b+c)-a*b*c) := by
  let t := c-L a b
  let r := expected a b c
  let m := r/a
  let D := 2*m-b
  let sig := r*(a+b-2+c)-a*b*c
  let l := a
  let n := (m-3)/16
  let S := b/6
  have hb : 100≤b := by omega
  have hc : a+b-2+t=c := by unfold t L at *;omega
  have tl : 5≤t := by unfold t;omega
  have tu : t≤27 := by unfold t;omega
  have hr : expected a b c = r := rfl
  have hs : sig = r*(a+b-2+c)-a*b*c := rfl
  have hm : r/a=m := rfl
  have ap : 0<a := by omega
  let W := a+b-2+c
  have wp : 0<W := by unfold W;omega
  have wt : W+t=2*c := by unfold W;omega
  obtain ⟨bot,top⟩ := native_rank_slack_738 a b c (by omega) (by omega)
  rw [hr] at bot top
  change a*b*c≤r*W at bot
  change r*W<a*b*c+W at top
  have many : 2*W≤b*t+2 := by
    have v := Nat.mul_le_mul_right (t-5) (show 2≤b by omega)
    rw [Nat.mul_sub 2,Nat.mul_sub b] at v
    have := Nat.mul_le_mul_left b tl
    unfold W
    omega
  have de : b+2 ≤ 2*r/a := by
    rw [Nat.le_div_iff_mul_le ap]
    have z : (b+2)*a<2*r+1 := by
      apply Nat.lt_of_mul_lt_mul_right (a:=W)
      nlinarith only [bot,Nat.mul_le_mul_left a many,congrArg (fun z:ℕ=>a*b*z) wt,
        show 2*a<W by unfold W;omega]
    omega
  have upper : 4*r < a*(2*b+t)+4 := by
    have h : a*(2*b+t)*W = 4*(a*b*c)+a*t*(2*a+t-4) := by
      have w : W=2*b+(2*a+t-4) := by unfold W;omega
      nlinarith only [congrArg (fun z:ℕ=>a*b*z) wt,congrArg (fun z:ℕ=>a*t*z) w]
    apply Nat.lt_of_mul_lt_mul_right (a:=W)
    nlinarith only [h,top,Nat.zero_le (a*t*(2*a+t-4))]
  have u : 2*(2*r/a)≤2*b+t := by
    by_contra! h
    have v := Nat.mul_le_mul_left a (show 2*b+t+1≤2*(2*r/a) by omega)
    nlinarith only [v,upper,ha,Nat.div_mul_le_self (2*r) a]
  have v := Nat.div_add_mod r a
  have vr := Nat.mod_lt r ap
  have dm : 2*m ≤ 2*r/a ∧ 2*r/a ≤ 2*m+1 := by
    unfold m
    constructor
    · rw [Nat.le_div_iff_mul_le ap]
      nlinarith only [Nat.div_mul_le_self r a]
    · apply Nat.le_of_lt_succ
      rw [Nat.div_lt_iff_lt_mul ap]
      nlinarith only [v,vr]
  have hd : 2*m=b+D := by unfold D;omega
  have pos : 1≤D := by omega
  have du : 2*D≤t := by omega
  have up : 2*r/a+3≤b+t := by omega
  have hS : sig/a+1≤S := by
    have h : sig<W := by unfold sig; change r*W-a*b*c<W;omega
    have e := Nat.mul_le_mul_left (sig/a) ha
    have := Nat.div_mul_le_self sig a
    unfold S W at *
    omega
  have n3 : 3≤n := by unfold n;omega
  have nl : m+1≤n*l := by
    have u := Nat.mul_le_mul_left n ha
    unfold l n at *
    omega
  have plen : n*(D+3)+3≤m := by
    have u := Nat.mul_le_mul_left n (show D+3≤16 by omega)
    unfold n at *
    omega
  have ml : m*a ≤ r := Nat.div_mul_le_self r a
  have mh : r < (m+1)*a := (Nat.div_lt_iff_lt_mul (by omega : 0<a)).mp (Nat.lt_succ_self _)
  have cash : 4*(m+1)+15*(a+30)+S+b+D+2≤r := by
    have u := Nat.mul_le_mul_left m ha
    unfold S
    omega
  have loD : D<14 := by omega
  let _ : NeZero a := ⟨by omega⟩
  have pa : 0<a := by omega
  let M := balancedOwner100 a r
  let d := thirdDegree100 a b r
  let N := finRotate a
  let sg := balancedOwner100 a sig
  have mb (i : Fin a) : m ≤ M i ∧ M i ≤ m+1 := hm ▸ balanced_owner_bounds100 (R:=r) pa i
  have sb (i : Fin a) : sg i ≤ S := (balanced_owner_bounds100 (R:=sig) pa i).2.trans hS
  have dd (i : Fin a) : D ≤ d i ∧ d i ≤ D+2 := by
    change D ≤ M i + M (N i) - b ∧ M i + M (N i) - b ≤ D+2
    have := mb i
    have := mb (N i)
    omega
  have deg (i : Fin a) : d i+2≤t := by
    have h := (balanced_owner_pair_bounds100 (R:=r) pa i).2
    unfold d thirdDegree100
    omega
  have ce (i : Fin a) : r-b-d i ≤ (b-M (N i))*(c-b-d i) := by
    have dp : 2*d i ≤ t+2 := by
      have h := (balanced_owner_pair_bounds100 (R:=r) pa i).2
      unfold d thirdDegree100
      omega
    have z := cell4 ha bw hc hd (by omega) mh tl du (dd i).1 dp (dd i).2 upper
    exact z.trans (Nat.mul_le_mul_right _ (Nat.sub_le_sub_left (mb (N i)).2 _))
  obtain ⟨base,bd,_,fl⟩ := fluxExact (A:=2*b+t+a) (by omega) (show 0<b by omega) hc hr hs
    (by omega) (by omega) (sharpA13Copy (by omega)) (by omega) (by omega)
  have flow (i : Fin a) : base i+nativeZtoTwoU6 a b c r sig i =
      base (N.symm i)+nativeSupplyU6 a b r i := by
    have paid := ce (N i)
    have f : M i*d i+base (N.symm i)+(r-b-d (N i)) =
        (b-M (N (N i)))*(c-b-d (N i))+base i+sg (N (N i)) := fl i
    change base i+((b-M (N (N i)))*(c-b-d (N i))-(r-b-d (N i))+sg (N (N i))) = base (N.symm i)+M i*d i
    omega

  have two (i : Fin a) : 2≤d i := by
    have := (balanced_owner_pair_bounds100 (R:=r) pa i).1
    unfold d thirdDegree100
    omega
  refine ⟨hs,pos,loD,fun i => ⟨two i, (dd i).2.trans (by omega), mb i⟩, ⟨base,bd,flow⟩, ?_⟩
  intro i g
  have mi := mb i
  have di := dd i
  have dg := dd (N.symm g)
  have el := deg (N.symm g)
  have s := sb g
  have lowN : n ≤ (M i - 3)/(d i+1) := by
    rw [Nat.le_div_iff_mul_le (by omega)]
    have := Nat.mul_le_mul_left n (show d i+1 ≤ D+3 by omega)
    omega
  have ck := ce (N.symm g)
  rw [N.apply_symm_apply] at ck
  have nn := nl.trans (Nat.mul_le_mul lowN (show l≤c-b-d (N.symm g) by omega))
  refine ⟨⟨n3.trans lowN,mi.2.trans nn⟩,?_,ck,?_⟩
  · change a≤c-b-d (N.symm g) ∧ c-b-d (N.symm g)≤a+30
    omega
  · change 4*(m+1)+15*(a+30)+sg g ≤ r-b-d (N.symm g)
    omega
theorem data4 {a b c : ℕ} (ha : 25≤a) (wide : Width4 a b c)
    (lo : L a b+5≤c) (cap : c≤L a b+27) :
    Data738 a b c (expected a b c) (expected a b c*(L a b+c)-a*b*c) :=
  baseData4 ha wide.1 lo cap
#print axioms baseData4
#print axioms data4

end
end RectangularH3.V24Central

end

/- V24Build4.lean, Proof43 -/
section
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
open RectangularH3.EarlyTransport46 RectangularH3.PaperPencil
namespace RectangularH3.V24Central
open scoped BigOperators
set_option maxHeartbeats 3500000
noncomputable section
theorem flow4 {a b c : ℕ} (ha : 25≤a) (wide : Width4 a b c)
    (lo : L a b+5≤c) (cap : c≤L a b+27) : fourAt a b c := by
  let r := expected a b c
  let m := r/a
  let N := finRotate a
  obtain ⟨_,pos,_,pts,⟨F,bd,h⟩,_⟩ := data4 ha wide lo cap
  change 1≤2*m-b at pos
  have unit (i : Fin a) : 2*m ≤ nativeSupplyU6 a b (expected a b c) i :=
    Nat.mul_comm 2 m ▸ Nat.mul_le_mul (pts i).2.2.1 (pts i).1
  refine four_of_balance N _ _ F h ?_
  intro i
  have bw := wide.1
  exact (bd i).trans (by have := unit i;have := unit (N.symm i);have := unit (N.symm (N.symm i));omega)

theorem packets4 {a b c : ℕ} (ha : 25≤a) (wide : Width4 a b c)
    (lo : L a b+5≤c) (cap : c≤L a b+27) : Packet738 a b c := by
  let r := expected a b c
  let m := r/a
  let M := balancedOwner100 a r
  let d := thirdDegree100 a b r
  let N := finRotate a
  let sig:=r*(L a b+c)-a*b*c
  obtain ⟨_,pm,_,pts,_,_⟩ := data4 ha wide lo cap
  change 1≤2*m-b at pm
  obtain ⟨A,B,C,D,rows,cols⟩ := flow4 ha wide lo cap
  let V : Fin a→Fin 4→ℕ := fun i j=>if j=0 then A i else if j=1 then B i else if j=2 then C i else D i
  have eq (i) : ∑ j,V i j=nativeSupplyU6 a b r i := by
    rw [Fin.sum_univ_four]
    exact rows i
  have bw := wide.1
  have rate := wide.2
  refine ⟨V,?_,eq,?_,?_⟩
  · intro i
    let t:=c-L a b
    have tl : 5≤t := by unfold t;omega
    have tu : t≤27 := by unfold t;omega
    have hc : a+b-2+t=c := by unfold t L at *;omega
    have up : 2*(2*r/a)≤2*b+t := by
      have e : a*(2*b+t)*(a+b-2+c)=4*(a*b*c)+a*t*(2*a+t-4) := by
        have l : a+b-2+c=2*b+(2*a+t-4) := by omega
        have p : 2*c=a+b-2+c+t := by omega
        nlinarith only [congrArg (fun z:ℕ=>a*b*z) p,congrArg (fun z:ℕ=>a*t*z) l]
      have top := (native_rank_slack_738 a b c (by omega) (by omega)).2
      have z : 4*r<a*(2*b+t)+4 := by
        apply Nat.lt_of_mul_lt_mul_right (a:=a+b-2+c)
        unfold r
        nlinarith only [top,e,Nat.zero_le (a*t*(2*a+t-4))]
      by_contra! h
      have v := Nat.mul_le_mul_left a (show 2*b+t+1≤2*(2*r/a) by omega)
      nlinarith only [v,z,ha,Nat.div_mul_le_self (2*r) a]
    have di : 2*d i≤t+2 := by
      have := (balanced_owner_pair_bounds100 (R:=r) (show 0<a by omega) i).2
      unfold d thirdDegree100
      omega
    change 7*t+22≤b ∨ t≤12 at rate
    have dm : b+d i≤2*m+2 := by
      have a1 : M i≤m+1 := (pts i).2.2.2
      have a2 : M (N i)≤m+1 := (pts _).2.2.2
      have e : d i=M i+M (N i)-b := rfl
      omega
    let u:=M i-3*(2*d i+1)
    have bound : d i≤15 := (pts i).2.1
    have count : m≤M i := (pts i).2.2.1
    have ub : d i+1≤u := by unfold u;omega
    have sz : 3*(2*d i+1)+u=M i := by unfold u;omega
    have mass : ∑ j,V i j=d i*(3*(2*d i+1)+u) := by
      rw [eq,sz,Nat.mul_comm]
      rfl
    have w := anyBundles (d i) 3 (by decide : Fintype.card (Fin 4)=3+1) u (V i) (.inr ub) mass
    rw [sz] at w
    exact w
  · intro i
    exact cols i
  intro i g
  let t:=c-L a b
  have tl : 5≤t := by unfold t;omega
  have tu : t≤27 := by unfold t;omega
  have hc : a+b-2+t=c := by unfold t L at *;omega
  have up : 2*(2*r/a)≤2*b+t := by
    have e : a*(2*b+t)*(a+b-2+c)=4*(a*b*c)+a*t*(2*a+t-4) := by
      have l : a+b-2+c=2*b+(2*a+t-4) := by omega
      have p : 2*c=a+b-2+c+t := by omega
      nlinarith only [congrArg (fun z:ℕ=>a*b*z) p,congrArg (fun z:ℕ=>a*t*z) l]
    have top := (native_rank_slack_738 a b c (by omega) (by omega)).2
    have z : 4*r<a*(2*b+t)+4 := by
      apply Nat.lt_of_mul_lt_mul_right (a:=a+b-2+c)
      unfold r
      nlinarith only [top,e,Nat.zero_le (a*t*(2*a+t-4))]
    by_contra! h
    have v := Nat.mul_le_mul_left a (show 2*b+t+1≤2*(2*r/a) by omega)
    nlinarith only [v,z,ha,Nat.div_mul_le_self (2*r) a]
  have dp : d (N.symm g)≤15 := (pts _).2.1
  have di : 2*d i≤t+2 := by
    have := (balanced_owner_pair_bounds100 (R:=r) (show 0<a by omega) i).2
    unfold d thirdDegree100
    omega
  change 2*d i+1≤c-b-d (N.symm g)
  omega
theorem seats4 {a b c : ℕ} (ha : 25≤a) (wide : Width4 a b c)
    (lo : L a b+5≤c) (cap : c≤L a b+27) : OriginalSeats a b c := by
  let r:=expected a b c
  let m:=r/a
  let sig:=r*(L a b+c)-a*b*c
  let N:=finRotate a
  let P:=N.symm
  let M:=balancedOwner100 a r
  let d:=thirdDegree100 a b r
  obtain ⟨_,h,_,pts,_,data⟩ := data4 ha wide lo cap
  change 1≤2*m-b at h
  have sizes (q : Fin a) : m≤M q ∧ M q≤m+1 := (pts q).2.2
  intro i
  let g:=N (N i)
  let e:=c-b-d (P g)
  let k:=b-M g
  let cells:=r-b-d (P g)
  let sg:=balancedOwner100 a sig g
  have a0 := sizes g
  have b0 := sizes (N i)
  refine ⟨show k≤M (N i) by unfold k;omega,?_⟩
  intro n p arms seat lim count amount
  have ds := data i g
  change _ ∧ (a≤e ∧ e≤a+30) ∧ cells≤k*e ∧ 4*(m+1)+15*(a+30)+sg≤cells at ds
  have hpg : P g=N i := N.symm_apply_apply _
  have exactZ : (∑ j,∑ l,arms j l)=k*e-cells+sg := by
    rw [amount]
    unfold e cells
    rw [hpg]
    rfl
  have bound : (∑ j,p j)≤4*(m+1) := by
    change (∑ j,p j)≤M i+M (P i)+M (P (P i))+M (P (P (P i))) at count
    have := sizes i
    have := sizes (P i)
    have := sizes (P (P i))
    have := sizes (P (P (P i)))
    omega
  refine ⟨show k*e≤cells+(∑ j,∑ l,arms j l) by omega,place735 (k:=k) (e:=e) p arms seat lim ?_⟩
  omega
theorem plan4 {a b c : ℕ} (ha : 25≤a) (wide : Width4 a b c)
    (lo : L a b+5≤c) (cap : c≤L a b+27) : FourPlan a b c := by
  let r := expected a b c
  let sig:=r*(L a b+c)-a*b*c
  let M:=balancedOwner100 a r
  let d:=thirdDegree100 a b r
  let N:=finRotate a
  let P:=N.symm
  obtain ⟨V,plans,_,cols,len⟩ := packets4 ha wide lo cap
  have h (i : Fin a) := readPieces (plans i)
  choose ps count eq using h
  have receipts := seats4 ha wide lo cap
  have pts := (data4 ha wide lo cap).2.2.2.1
  refine ⟨ps,fun i=>⟨count i,fun k=>(eq i k).1⟩,?_⟩
  intro i
  let g:=N (N i)
  let e:=c-b-d (P g)
  let k:=b-M g
  let cells:=r-b-d (P g)
  let rows:=incoming ps i
  let u:=M i+M (P i)+M (P (P i))+M (P (P (P i)))
  let z:=nativeZtoTwoU6 a b c r sig i
  have mass : (rows.map MarkRow.total).sum=z := by
    unfold rows incoming
    simp only [List.map_append, List.sum_append]
    rw [(eq i 0).2,(eq (P i) 1).2,(eq (P (P i)) 2).2,(eq (P (P (P i))) 3).2]
    exact cols i
  have reserve : (rows.map MarkRow.size).sum=u := by
    unfold rows incoming
    simp only [List.map_append, List.sum_append]
    rw [(eq i 0).1,(eq (P i) 1).1,(eq (P (P i)) 2).1,(eq (P (P (P i))) 3).1]
  have hrow (j : Fin a) (t : Fin 4) (row : MarkRow)
      (mem : row∈(ps j).map (Piece.row t)) :
      row.size≤e ∧ ∀ l,row.arms l≤15 := by
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp mem
    have hx := usedMarks x t
    exact ⟨hx.2.1.trans (len j g),fun l=>(hx.2.2 l).trans (pts j).2.1⟩
  have good (row) (mem : row∈rows) : row.size≤e ∧ ∀ j,row.arms j≤15 := by
    unfold rows incoming at mem
    simp only [List.mem_append] at mem
    rcases mem with ((h|h)|h)|h
    · exact hrow i 0 row h
    · exact hrow (P i) 1 row h
    · exact hrow (P (P i)) 2 row h
    · exact hrow (P (P (P i))) 3 row h
  have hcap (j:Fin rows.length) := good (rows.get j) (List.get_mem _ _)
  have cost := (receipts i).2 rows.length (fun j=>(rows.get j).size) (fun j=>(rows.get j).arms)
    (fun j=>(hcap j).1) (fun j=>(hcap j).2)
    ((pullList MarkRow.size rows).le.trans reserve.le) ((pullList MarkRow.total rows).trans mass)
  have q : k*e≤cells+(rows.map MarkRow.total).sum :=
    cost.1.trans (Nat.add_le_add_left (pullList MarkRow.total rows).le _)
  exact ⟨(receipts i).1,mass,q,cost.2⟩
theorem frame4 {a b c : ℕ} (ha : 25≤a) (wide : Width4 a b c)
    (lo : L a b+5≤c) (cap : c≤L a b+27) : Nonempty (Frame738 a b c) := by
  obtain ⟨ps,count,place⟩ := plan4 ha wide lo cap
  have capd := (data4 ha wide lo cap).2.2.2.1
  have n := exactLabels ps (by omega : 0<a) (r:=expected a b c) (fun i=>(count i).2 0)
  let e := Fintype.equivOfCardEq (n.trans (Fintype.card_fin _).symm)
  exact ⟨⟨ps,count,e,fun i=>⟨(capd i).1,Nat.lt_succ_of_le (capd i).2.1⟩,
    directions (by omega),place⟩⟩

#print axioms frame4

end
end RectangularH3.V24Central

end

/- V24Owners.lean, Proof43 -/
section
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
open RectangularH3.EarlyTransport46 RectangularH3.PaperPencil RectangularH3.Packet
namespace RectangularH3.V24Central.Frame738
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2500000
variable {a b c : ℕ}
abbrev mass (a b c : ℕ) := balancedOwner100 a (expected a b c)
abbrev prior {a : ℕ} := (finRotate a).symm
abbrev protectedCount (a b c : ℕ) (g : Fin a) :=
  mass a b c g + mass a b c (prior g)
abbrev depth (a b c : ℕ) (g : Fin a) := c-protectedCount a b c g
abbrev height (a b c : ℕ) (g : Fin a) := b-mass a b c g
abbrev owner (F : Frame738 a b c) (j : Fin (expected a b c)) := (F.grp j).1
abbrev LocalPoints (F : Frame738 a b c) (i : Fin a) :=
  (h : Fin (F.ps i).length) × Fin (((F.ps i).get h).main+((F.ps i).get h).tail)

def embedLocal (F : Frame738 a b c) (i : Fin a) :
    F.LocalPoints i ↪ Fin (expected a b c) where
  toFun p := F.e ⟨⟨i,p.1⟩,p.2⟩
  inj' := by
    rintro ⟨h,x⟩ ⟨k,y⟩ e
    have z:=F.e.injective e
    obtain ⟨v,w⟩:=Sigma.mk.inj_iff.mp z
    have u : h=k := eq_of_heq (Sigma.mk.inj_iff.mp v).2
    subst k
    have eq : x=y := eq_of_heq w
    subst y
    rfl

theorem local_owner (F : Frame738 a b c) (i : Fin a) (p : F.LocalPoints i) :
    F.owner (F.embedLocal i p)=i := by
  change (F.e.symm (F.e ⟨⟨i,p.1⟩,p.2⟩)).1.1 = i
  rw [Equiv.symm_apply_apply]

theorem local_count (F : Frame738 a b c) (i : Fin a) :
    Fintype.card (F.LocalPoints i)=mass a b c i := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [show mass a b c i = _ from ((F.count i).2 0).symm,List.map_map,←pullList]
  exact Finset.sum_congr rfl (fun j _=>Piece.count ((F.ps i).get j) 0)

def localFin (F : Frame738 a b c) (i : Fin a) : F.LocalPoints i ≃ Fin (mass a b c i) :=
  Fintype.equivOfCardEq ((F.local_count i).trans (Fintype.card_fin _).symm)

def ownerMark (F : Frame738 a b c) (i : Fin a) :
    Fin (mass a b c i) ↪ Fin (expected a b c) :=
  (F.localFin i).symm.toEmbedding.trans (F.embedLocal i)

theorem mark_owner (F : Frame738 a b c) (i : Fin a) (p : Fin (mass a b c i)) :
    F.owner (F.ownerMark i p)=i := F.local_owner i ((F.localFin i).symm p)

theorem local_to_mark (F : Frame738 a b c) (i : Fin a) (p : F.LocalPoints i) :
    F.ownerMark i (F.localFin i p) = F.embedLocal i p := by
  change F.embedLocal i ((F.localFin i).symm (F.localFin i p))=_
  rw [Equiv.symm_apply_apply]

theorem in_owner (F : Frame738 a b c) (i : Fin a) (x : Fin (expected a b c)) :
    x∈Set.range (F.ownerMark i) ↔ F.owner x=i := by
  constructor
  · rintro ⟨j,rfl⟩; exact F.mark_owner _ _
  intro e
  subst i
  exact ⟨F.localFin _ ⟨(F.grp x).2,(F.point x).2⟩,
    (F.local_to_mark _ _).trans (F.e.apply_symm_apply x)⟩

theorem full_owner (F : Frame738 a b c) (i : Fin a) :
    Fintype.card {x : Fin (expected a b c) // F.owner x=i}=mass a b c i := by
  exact Fintype.card_congr (Equiv.subtypeEquivRight (fun x=>(F.in_owner i x).symm)) |>.trans
    ((Fintype.card_range (F.ownerMark i)).trans (Fintype.card_fin _))

theorem mark_ne (F : Frame738 a b c) {i j : Fin a} (h : i≠j)
    (p : Fin (mass a b c i)) (q : Fin (mass a b c j)) :
    F.ownerMark i p ≠ F.ownerMark j q :=
  fun e=>h ((F.mark_owner i p).symm.trans ((congrArg F.owner e).trans (F.mark_owner j q)))

/-- g-2 through g-5, in the order of the four incoming lists. -/
def donor {a : ℕ} (g : Fin a) (j : Fin 4) : Fin a :=
  let i:=prior (prior g)
  if j=0 then i else if j=1 then prior i else if j=2 then prior (prior i)
  else prior (prior (prior i))

lemma donor_returns (g : Fin a) (j : Fin 4) : sendTo (donor g j) j=g := by
  fin_cases j <;> simp [donor,sendTo,prior,-finRotate_apply,-finRotate_symm_apply]

theorem donor_inj (F : Frame738 a b c) (g : Fin a) : Function.Injective (donor g) := by
  intro i j e
  apply (F.away (donor g i)).1
  exact (donor_returns g i).trans (by rw [e,donor_returns])

theorem donor_out (F : Frame738 a b c) (g : Fin a) (j : Fin 4) :
    donor g j≠g ∧ donor g j≠prior g := by
  have h:=(F.away (donor g j)).2 j
  rw [donor_returns] at h
  refine ⟨Ne.symm h.1,?_⟩
  intro e
  exact h.2 (by rw [e];exact ((finRotate a).apply_symm_apply g).symm)

lemma pair_ne (F : Frame738 a b c) (g : Fin a) : g ≠ prior g := by
  intro h
  have k : prior (prior g)=g := by rw [←h,←h]
  exact (F.donor_out g 0).1 k

abbrev Both (a b c : ℕ) (g : Fin a) :=
  Fin (mass a b c g) ⊕ Fin (mass a b c (prior g))

def bothMarks (F : Frame738 a b c) (g : Fin a) : Both a b c g ↪ Fin (expected a b c) where
  toFun := Sum.elim (F.ownerMark g) (F.ownerMark (prior g))
  inj' := by
    rintro (i|i) (j|j) h
    · exact congrArg Sum.inl ((F.ownerMark _).injective h)
    · exact (F.mark_ne (F.pair_ne g) i j h).elim
    · exact (F.mark_ne (Ne.symm (F.pair_ne g)) i j h).elim
    · exact congrArg Sum.inr ((F.ownerMark _).injective h)

def fixedMarks (F : Frame738 a b c) (g : Fin a) :
    Fin (protectedCount a b c g) ↪ Fin (expected a b c) :=
  finSumFinEquiv.symm.toEmbedding.trans (F.bothMarks g)

theorem both_iff (F : Frame738 a b c) (g : Fin a) (x : Fin (expected a b c)) :
    x∈Set.range (F.bothMarks g) ↔ F.owner x=g ∨ F.owner x=prior g := by
  constructor
  · rintro ⟨i|j,rfl⟩
    · exact Or.inl (F.mark_owner _ _)
    exact Or.inr (F.mark_owner _ _)
  rintro (h|h)
  · obtain ⟨j,hj⟩ := (F.in_owner g x).mpr h
    exact ⟨Sum.inl j,hj⟩
  obtain ⟨j,hj⟩ := (F.in_owner (prior g) x).mpr h
  exact ⟨Sum.inr j,hj⟩

abbrev Outside (F : Frame738 a b c) (g : Fin a) :=
  {j : Fin (expected a b c) // j∉Set.range (F.bothMarks g)}

theorem sizeEq (F : Frame738 a b c) (g : Fin a) :
    protectedCount a b c g=b+Order a b c (prior g) := by
  have deg : Order a b c (prior g)=mass a b c (prior g)+mass a b c g-b := by
    unfold Order thirdDegree100 prior mass
    rw [Equiv.apply_symm_apply]
  have pos:=(F.price (prior g)).1
  unfold protectedCount
  omega

theorem outer_count (F : Frame738 a b c) (g : Fin a) :
    Fintype.card (F.Outside g)=expected a b c-b-Order a b c (prior g) := by
  rw [Fintype.card_subtype_compl (fun x=>x∈Set.range (F.bothMarks g))]
  simp only [Fintype.card_range,Fintype.card_sum,Fintype.card_fin]
  have eq := F.sizeEq g
  unfold protectedCount at eq
  omega
#print axioms ownerMark
#print axioms bothMarks
#print axioms donor_out
#print axioms full_owner
#print axioms outer_count
end
end RectangularH3.V24Central.Frame738

end

/- V24Outside.lean, Proof43 -/
section
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
open RectangularH3.EarlyTransport46 RectangularH3.PaperPencil RectangularH3.Packet
namespace RectangularH3.V24Central.Frame738
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2500000
variable {a b c : ℕ}
abbrev Batch (F : Frame738 a b c) (g : Fin a) :=
  (j:Fin 4) × Fin (F.ps (donor g j)).length
abbrev batches (F : Frame738 a b c) (g : Fin a) := Fintype.card (F.Batch g)
def idx (F : Frame738 a b c) (g : Fin a) : Fin (F.batches g) ≃ F.Batch g :=
  (Fintype.equivFin (F.Batch g)).symm
def reserveGrp (F : Frame738 a b c) (g : Fin a) (t : Fin (F.batches g)) : Groups F.ps :=
  ⟨donor g (F.idx g t).1,(F.idx g t).2⟩

theorem reserveGrp_inj (F : Frame738 a b c) (g : Fin a) :
    Function.Injective (F.reserveGrp g) := by
  have core : Function.Injective (fun z:F.Batch g=>(⟨donor g z.1,z.2⟩:Groups F.ps)) := by
    rintro ⟨i,x⟩ ⟨j,y⟩ h
    have e : i=j := F.donor_inj g (Sigma.mk.inj_iff.mp h).1
    subst j
    have h' : x=y := eq_of_heq (Sigma.mk.inj_iff.mp h).2
    subst y
    rfl
  exact core.comp (F.idx g).injective

def actual (F : Frame738 a b c) (g : Fin a) (t : Fin (F.batches g)) :=
  (part (F.reserveGrp g t)).row (F.idx g t).1
abbrev len (F : Frame738 a b c) (g : Fin a) (t : Fin (F.batches g)) :=
  (F.actual g t).size
abbrev arms (F : Frame738 a b c) (g : Fin a) (t : Fin (F.batches g)) :=
  (F.actual g t).arms
abbrev Reserved (F : Frame738 a b c) (g : Fin a) :=
  (t:Fin (F.batches g)) × Fin (F.len g t)

def pinLabel (F : Frame738 a b c) (g : Fin a) (z : F.Reserved g) : Labels F.ps :=
  ⟨F.reserveGrp g z.1,Fin.cast (Piece.count (part (F.reserveGrp g z.1)) (F.idx g z.1).1).symm z.2⟩

theorem pinLabel_inj (F : Frame738 a b c) (g : Fin a) : Function.Injective (F.pinLabel g) := by
  rintro ⟨i,x⟩ ⟨j,y⟩ h
  have e : i=j := F.reserveGrp_inj g (Sigma.mk.inj_iff.mp h).1
  subst j
  have e' : (F.pinLabel g ⟨i,x⟩).2=(F.pinLabel g ⟨i,y⟩).2 :=
    eq_of_heq (Sigma.mk.inj_iff.mp h).2
  have eq:=congrArg Fin.val e'
  have : x=y := Fin.ext eq
  subst y
  rfl

theorem pin_owner (F : Frame738 a b c) (g : Fin a) (z : F.Reserved g) :
    F.owner (F.e (F.pinLabel g z))=donor g (F.idx g z.1).1 := by
  change (F.e.symm (F.e _)).1.1=_
  rw [Equiv.symm_apply_apply]
  rfl

/-- The injection uses the actual physical labels in the frame. -/
def pin (F : Frame738 a b c) (g : Fin a) : F.Reserved g ↪ F.Outside g where
  toFun z := ⟨F.e (F.pinLabel g z),by
    rw [F.both_iff,F.pin_owner]
    exact not_or.mpr (F.donor_out _ _)⟩
  inj' := fun _ _ h=>F.pinLabel_inj g (F.e.injective (congrArg Subtype.val h))

theorem transfer_sum (F : Frame738 a b c) (g : Fin a) (f : MarkRow → ℕ) :
    (∑ t,f (F.actual g t))=((incoming F.ps (prior (prior g))).map f).sum := by
  let h (z : F.Batch g) := f (((F.ps (donor g z.1)).get z.2).row z.1)
  rw [Fintype.sum_equiv (F.idx g) (fun t=>f (F.actual g t)) h (fun _=>rfl), Fintype.sum_sigma,Fin.sum_univ_four]
  unfold incoming
  simp only [h,List.map_append,List.sum_append,List.map_map,←pullList]
  rfl

theorem reserve_count (F : Frame738 a b c) (g : Fin a) :
    Fintype.card (F.Reserved g)=∑ j,mass a b c (donor g j) := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [show (∑ t,F.len g t)=_ from F.transfer_sum g MarkRow.size,Fin.sum_univ_four]
  unfold incoming
  simp only [List.map_append,List.sum_append,fun i k=>(F.count i).2 k]
  rfl

theorem mass_bound (ha : 25≤a) (wide : Width4 a b c) (lo : L a b+5≤c) (cap : c≤L a b+27)
    (i : Fin a) : mass a b c i≤b := by
  obtain ⟨_,_,v,pts,_,_⟩:=data4 ha wide lo cap
  have bw := wide.1
  have hi : mass a b c i ≤ expected a b c/a + 1 := (pts i).2.2.2
  change 2*(expected a b c/a)-b<14 at v
  omega

theorem depth_eq (F : Frame738 a b c) (g : Fin a) :
    depth a b c g=c-b-Order a b c (prior g) := by
  unfold depth
  rw [F.sizeEq, Nat.sub_sub]

theorem depth_lower (F : Frame738 a b c) (ha : 25≤a) (wide : Width4 a b c)
    (lo : L a b+5≤c) (cap : c≤L a b+27) (g : Fin a) : a≤depth a b c g := by
  rw [F.depth_eq]
  exact ((data4 ha wide lo cap).2.2.2.2.2 g g).2.1.1

theorem protected_fit (F : Frame738 a b c) (ha : 25≤a) (wide : Width4 a b c)
    (lo : L a b+5≤c) (cap : c≤L a b+27) (g : Fin a) : protectedCount a b c g≤c := by
  have h:=F.depth_lower ha wide lo cap g
  unfold depth at h
  omega

theorem fits (F : Frame738 a b c) (ha : 25≤a) (wide : Width4 a b c)
    (lo : L a b+5≤c) (cap : c≤L a b+27) (g : Fin a) (t : Fin (F.batches g)) :
    F.len g t ≤depth a b c g ∧ ∀ j, F.arms g t j≤15 := by
  obtain ⟨_,_,_,_,bound⟩:=packets4 ha wide lo cap
  have h:=usedMarks (part (F.reserveGrp g t)) (F.idx g t).1
  refine ⟨h.2.1.trans ?_,fun j=>(h.2.2 j).trans (Nat.le_of_lt_succ (F.price _).2)⟩
  rw [F.depth_eq]
  exact bound _ g

theorem payments (F : Frame738 a b c) (g : Fin a) :
    height a b c g≤mass a b c (prior g) ∧
    (∑ t,∑ j,F.arms g t j)=nativeZtoTwoU6 a b c (expected a b c)
      (expected a b c*(L a b+c)-a*b*c) (prior (prior g)) ∧
    height a b c g * depth a b c g ≤ Fintype.card (F.Outside g)+(∑ t,∑ j,F.arms g t j) := by
  rw [show (∑ t,∑ j,F.arms g t j)=_ from F.transfer_sum g MarkRow.total,
      F.outer_count,F.depth_eq]
  have z:=F.place (prior (prior g))
  simp only [prior,Equiv.apply_symm_apply] at z
  exact ⟨z.1,z.2.1,z.2.2.1⟩
#print axioms pin
#print axioms reserve_count
#print axioms protected_fit
#print axioms fits
#print axioms payments
end
end RectangularH3.V24Central.Frame738

end

/- V24PhysicalZ.lean, Proof43 -/
section
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
open RectangularH3.EarlyTransport46 RectangularH3.PaperPencil RectangularH3.Packet
namespace RectangularH3.V24Central.Frame738
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2500000
variable {a b c : ℕ}
abbrev excess (a b c : ℕ) :=
  balancedOwner100 a (expected a b c*(L a b+c)-a*b*c)
abbrev orders (F : Frame738 a b c) (g : Fin a) :=
  ∑ t,∑ j,F.arms g t j

theorem exactPayment (F : Frame738 a b c) (g : Fin a) :
    F.orders g=height a b c g*depth a b c g-Fintype.card (F.Outside g)+excess a b c g := by
  unfold orders
  rw [(F.payments g).2.1,F.depth_eq,F.outer_count]
  unfold nativeZtoTwoU6 prior
  simp only [Equiv.apply_symm_apply]

theorem budget (F : Frame738 a b c) (ha : 25≤a) (wide : Width4 a b c)
    (lo : L a b+5≤c) (cap : c≤L a b+27) (g : Fin a) :
    Fintype.card (F.Outside g)≤height a b c g*depth a b c g ∧
    Fintype.card (F.Reserved g)+F.orders g+(depth a b c g-1)*15≤
      height a b c g*depth a b c g := by
  obtain ⟨_,_,_,pts,_,data⟩:=data4 ha wide lo cap
  let m:=expected a b c/a
  have bound : Fintype.card (F.Reserved g)≤4*(m+1) := by
    rw [F.reserve_count]
    calc
      _ ≤ ∑ _ : Fin 4, (m+1) := Finset.sum_le_sum fun j _=>(pts (donor g j)).2.2.2
      _ = _ := by simp
  rw [F.exactPayment,F.depth_eq,F.outer_count]
  have h:=data g g
  let ell:=c-b-Order a b c (prior g)
  let cells:=expected a b c-b-Order a b c (prior g)
  change _ ∧ (a≤ell ∧ ell≤a+30) ∧ cells≤height a b c g*ell ∧
    4*(m+1)+15*(a+30)+excess a b c g≤cells at h
  unfold ell cells at h
  exact ⟨h.2.2.1,by omega⟩

abbrev SeatMap (F : Frame738 a b c) (g : Fin a) :=
  (i:Fin (F.batches g)) → Fin (F.len g i) ↪ Fin (depth a b c g)
abbrev load (F : Frame738 a b c) (g : Fin a) (sl : F.SeatMap g) (s : Fin (depth a b c g)) :=
  ∑ i,∑ j, if sl i j=s then 1+F.arms g i j else 0
abbrev Fillers (F : Frame738 a b c) (g : Fin a) (sl : F.SeatMap g) :=
  (s : Fin (depth a b c g)) × Fin (height a b c g-F.load g sl s)
abbrev Free (F : Frame738 a b c) (g : Fin a) :=
  {z : F.Outside g // z∉Set.range (F.pin g)}

theorem filler_count (F : Frame738 a b c) (ha : 25≤a) (wide : Width4 a b c)
    (lo : L a b+5≤c) (cap : c≤L a b+27) (g : Fin a) (sl : F.SeatMap g)
    (room : ∀ s,F.load g sl s≤height a b c g) :
    Fintype.card (F.Free g)=Fintype.card (F.Fillers g sl)+excess a b c g := by
  have count : (∑ s,F.load g sl s)=Fintype.card (F.Reserved g)+F.orders g := by
    let pi : Fin (F.batches g)→Equiv.Perm (Fin (depth a b c g)) := fun _=>Equiv.refl _
    calc
      _ = ∑ s,∑ i, packetMarkWeight1225 (sl i) (F.arms g i) s := by
        exact Finset.sum_congr rfl fun s _=>
          (original_inverse_packet_slots_really_count_those_marks_only1225
            (F.len g) sl (F.arms g) pi s).1.symm
      _ = _ := by
        rw [Finset.sum_comm]
        exact original_reserved_packet_total_counts_real_marks_and_transfer_arms1225
          (F.len g) sl (F.arms g)
  have fill : Fintype.card (F.Fillers g sl)+(∑ s,F.load g sl s)=
      height a b c g*depth a b c g := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin,←Finset.sum_add_distrib]
    rw [Finset.sum_congr rfl (fun s _=>Nat.sub_add_cancel (room s))]
    simp [Nat.mul_comm]
  rw [Fintype.card_subtype_compl (fun z=>z∈Set.range (F.pin g)),Fintype.card_range]
  have := (F.budget ha wide lo cap g).1
  have := F.exactPayment g
  omega

def PhysicalZ (F : Frame738 a b c) (g : Fin a) : Prop :=
  let e:=depth a b c g
  ∃ (Q : Matrix (Fin c) (Fin e) ℂ) (sl : F.SeatMap g),
    (∀ s,F.load g sl s≤height a b c g) ∧
    ∃ (fill : F.Fillers g sl ↪ F.Free g) (Z : Matrix (Fin (expected a b c)) (Fin c) ℂ),
      Function.Surjective (labels Z (F.fixedMarks g)).mulVec ∧
      QuotientSplit (labels Z (F.fixedMarks g)) Q ∧
      (∀ j : F.Reserved g, Matrix.vecMul (Z (F.pin g j).1) Q =
        (1:Matrix (Fin e) (Fin e) ℂ) (sl j.1 j.2)) ∧
      (∀ j, Matrix.vecMul (Z (fill j).1.1) Q = (1:Matrix (Fin e) (Fin e) ℂ) j.1)

theorem physicalZ (F : Frame738 a b c) (ha : 25≤a) (wide : Width4 a b c)
    (lo : L a b+5≤c) (cap : c≤L a b+27) (g : Fin a) : F.PhysicalZ g := by
  let k:=height a b c g
  let e:=depth a b c g
  let pos : F.SeatMap g := fun i=>Fin.castLEEmb (F.fits ha wide lo cap g i).1
  let w:=fun i=>packetMarkWeight1225 (pos i) (F.arms g i)
  have mass:=original_reserved_packet_total_counts_real_marks_and_transfer_arms1225 (F.len g) pos (F.arms g)
  have weight (i : Fin (F.batches g)) (u : Fin e) : w i u≤16 :=
    original_reserved_packet_weight_bound_from_its_own_arms1225 (pos i) (F.arms g i)
      (fun j=>by have := (F.fits ha wide lo cap g i).2 j;omega) u
  have cost : (∑ i,∑ j,w i j)+(e-1)*15≤k*e := by
    unfold w
    rw [mass]
    exact (F.budget ha wide lo cap g).2
  have plan:=original_packet_placement_pays_every_row735 w (d:=15)
    (fun i u v=>by have := weight i u;omega) cost
  obtain ⟨Z0,Q,_,_,split,keep⟩:=
    original_receiver_third_quotient_survives_all_outside_placements1225
      (F.fixedMarks g) (F.protected_fit ha wide lo cap g) 0
  let outside : F.Outside g ↪ Fin (expected a b c):=Function.Embedding.subtype _
  obtain ⟨pi,room,fill,Z,hp,hf,hk⟩:=
    physical_receiver_from_same_permutation_and_original_split1225 (F.pin g) outside
      (fun j=>j.1) (fun j=>pos j.1 j.2) w mass plan (F.payments g).2.2 Q split.lifted Z0
  let sl : F.SeatMap g := fun i=>(pos i).trans (pi i).symm.toEmbedding
  have eq : (fun s=>∑ i,w i (pi i s))=F.load g sl := by
    funext s
    exact (original_inverse_packet_slots_really_count_those_marks_only1225
      (F.len g) pos (F.arms g) pi s).1
  have fixed := keep Z (fun j=>hk (F.fixedMarks g j)
    (fun u h=>(F.pin g u).2 ⟨finSumFinEquiv.symm j,h.symm⟩)
    (fun u h=>(fill u).1.2 ⟨finSumFinEquiv.symm j,h.symm⟩))
  let extra (v:Fin e→ℕ) : Prop :=
    (∀ s,v s≤k) ∧
    ∃ f:((s:Fin e) × Fin (k-v s)) ↪ F.Free g,
      ∀ j,Matrix.vecMul (Z (f j).1.1) Q=(1:Matrix (Fin e) (Fin e) ℂ) j.1
  have h : extra (fun s=>∑ i,w i (pi i s)):=⟨room,fill,hf⟩
  rw [eq] at h
  obtain ⟨hroom,fil,hfil⟩:=h
  exact ⟨Q,sl,hroom,fil,Z,fixed.1,fixed.2,hp,hfil⟩
#print axioms exactPayment
#print axioms budget
#print axioms filler_count
#print axioms physicalZ
end
end RectangularH3.V24Central.Frame738

end

/- V24Auth.lean, Proof43 -/
section
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
open RectangularH3.EarlyTransport46 RectangularH3.PaperPencil RectangularH3.Packet
namespace RectangularH3.V24Central.Frame738
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2500000
variable {a b c : ℕ}
abbrev nxt {a : ℕ} := finRotate a
abbrev Eval (a b c : ℕ) (i : Fin a) :=
  ActualPacketEval1225 (mass a b c i) (height a b c (nxt i))

def Reads (F : Frame738 a b c) (i : Fin a) (h : Fin (F.ps i).length)
    (v : Fin (mass a b c i)) (p : ℕ) : Prop :=
  F.grp (F.ownerMark i v)=⟨i,h⟩ ∧ (F.point (F.ownerMark i v)).2.val=p

def SplitWitness (F : Frame738 a b c) (g i : Fin a)
    (mark : Fin (Order a b c i+1) ⊕ Fin (Order a b c i) ↪ Fin (mass a b c i))
    (side : Fin (Order a b c i) ⊕ Fin (Order a b c i) → Bool) : Prop :=
  ∃ (h : Fin (F.ps i).length) (u v : Fin 4) (ne : u≠v)
    (s : Fin (Order a b c i) ⊕ Fin (Order a b c i) → Bool),
    (F.ps i).get h=.split u v ne s ∧
    (∀ j,F.Reads i h (mark j) (actualSplitEvalEquiv1225 _ j).val) ∧
    ((g=sendTo i u ∧ side=s) ∨ (g=sendTo i v ∧ side=(fun j=> !(s j))))

inductive Genuine (F : Frame738 a b c) (g i : Fin a) :
    (n:ℕ) → Eval a b c i n → Prop
  | extra (v : Fin (mass a b c i)) : Genuine F g i 1 (.extra v)
  | whole {p : ℕ} (lb : Order a b c i+1≤p) (ub : p≤2*Order a b c i+1)
      (mark : Fin p ↪ Fin (mass a b c i)) (v : Fin p)
      (h : Fin (F.ps i).length) (u : Fin 4)
      (hp : (F.ps i).get h=.full p lb ub u)
      (read : ∀ j,F.Reads i h (mark j) j.val)
      (dest : g=sendTo i u) : Genuine F g i _ (.whole lb mark v)
  | main (mark : Fin (Order a b c i+1) ⊕ Fin (Order a b c i) ↪ Fin (mass a b c i))
      (side : Fin (Order a b c i) ⊕ Fin (Order a b c i) → Bool)
      (v : Fin (Order a b c i+1)) (hp : F.SplitWitness g i mark side) :
      Genuine F g i _ (.main side (Function.Embedding.inl.trans mark) v)
  | term (eq : height a b c (nxt i)+Order a b c i=mass a b c i)
      (mark : Fin (Order a b c i+1) ⊕ Fin (Order a b c i) ↪ Fin (mass a b c i))
      (side : Fin (Order a b c i) ⊕ Fin (Order a b c i) → Bool)
      (v : Fin (Order a b c i)) (hp : F.SplitWitness g i mark side) :
      Genuine F g i _ (.term eq side mark v)

def Auth (F : Frame738 a b c) (g : Fin a)
    (R : OriginalNamedReceiverBlock1225 (expected a b c) b) : Prop :=
  ∃ (i : Fin a) (n : ℕ) (ev : Eval a b c i n)
    (B : RealOriginalBlockRecipe1225 (mass a b c i) (height a b c (nxt i)) n),
    F.Genuine g i n ev ∧ recipeReadsItsActualLabels1225 ev B ∧
    R=⟨mass a b c i,mass a b c (nxt i),n,F.ownerMark i,F.ownerMark (nxt i),
      F.ownerMark i (actualEvaluationAnchor1225 ev),B⟩

abbrev Bank (F : Frame738 a b c) (g : Fin a) :=
  originalAuthenticF121Bank1225 (b:=b) (c:=c) (F.ownerMark g) (F.fixedMarks g) (F.Auth g)
#print axioms Auth
end
end RectangularH3.V24Central.Frame738

end

/- V24OrdinaryChart.lean, Proof43 -/
section
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
open RectangularH3.EarlyTransport46 RectangularH3.PaperPencil RectangularH3.Packet
namespace RectangularH3.V24Central.Frame738
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2500000
variable {a b c : ℕ}
open Filter
open scoped Topology

theorem mainOrdinal (F : Frame738 a b c) (i : Fin (expected a b c))
    (h : F.isTail i = false) : F.ordinal i ≤ (part (F.grp i)).main := by
  simp only [ordinal,h,Bool.false_eq_true,if_false]
  simp only [isTail,decide_eq_false_iff_not] at h
  omega

theorem tailOrdinal (F : Frame738 a b c) (i : Fin (expected a b c))
    (h : F.isTail i = true) : 0 < F.ordinal i ∧ F.ordinal i ≤ (part (F.grp i)).tail := by
  simp only [ordinal,h,if_true]
  simp only [isTail,decide_eq_true_eq] at h
  have e := (F.point i).2.isLt
  change (F.point i).2.val < (part (F.grp i)).main + (part (F.grp i)).tail at e
  omega

theorem labelInjective (F : Frame738 a b c) (i j : Fin (expected a b c))
    (e : F.grp i = F.grp j) (h : F.isTail i = F.isTail j)
    (w : F.ordinal i = F.ordinal j) : i=j := by
  have v : (F.point i).2.val = (F.point j).2.val := by
    cases k : F.isTail j with
    | false => simpa only [ordinal,h,k,Bool.false_eq_true,if_false,Nat.add_right_cancel_iff] using w
    | true =>
      have u := h.trans k
      simp only [ordinal,h,k,if_true] at w
      simp only [isTail,decide_eq_true_eq] at u k
      have m := congrArg (fun g : Groups F.ps=>(part g).main) e
      change (part (F.grp i)).main=(part (F.grp j)).main at m
      omega
  apply F.e.symm.injective
  have hh {m n : ℕ} (p : m=n) (x : Fin m) (y : Fin n) (w : x.val=y.val) : HEq x y := by
    subst n; exact heq_of_eq (Fin.ext w)
  have p := congrArg (fun g : Groups F.ps=>(part g).main+(part g).tail) e
  exact Sigma.ext e (hh p (F.point i).2 (F.point j).2 v)

theorem center_inj (F : Frame738 a b c) (i j : Fin (expected a b c))
    (h : F.center i = F.center j) : F.grp i = F.grp j := by
  apply (Fintype.equivFin (Groups F.ps)).injective
  exact Fin.ext (Nat.cast_injective (R:=ℂ) h)

theorem chartLocalSlopes (F : Frame738 a b c) :
    ∀ᶠ (ρ : ℂ) (τ : ℂ) in 𝓝[≠] (0:ℂ), ∀ i j,
      i = j ∨ F.grp i ≠ F.grp j ∨ F.slopes ρ τ i ≠ F.slopes ρ τ j :=
  true_actual_packet_chart_local_slopes_dec25 F.grp (fun g=>(part g).main)
    (fun g=>(part g).tail) F.isTail F.ordinal 16 (by decide)
    F.mainOrdinal F.tailOrdinal F.labelInjective

theorem chartSlopes (F : Frame738 a b c) :
    ∀ᶠ (ρ : ℂ) (τ : ℂ) in 𝓝[≠] (0:ℂ), ∀ i j,
      i = j ∨ F.center i ≠ F.center j ∨ F.slopes ρ τ i ≠ F.slopes ρ τ j := by
  filter_upwards [F.chartLocalSlopes] with ρ h
  filter_upwards [h] with τ k
  intro i j
  exact (k i j).imp id (Or.imp (mt (F.center_inj i j)) id)

variable (F : Frame738 a b c) (t : Raw (expected a b c) b c → ℂ)

theorem ordinaryFront : tangentRows F.X (rawY t) (rawZ t) ≤ F.space t :=
  original_mixed_packet_ordinary_front_dec25 F.X (rawY t) (rawZ t) F.Xnext F.slopes
    F.velocity F.center

theorem commonMem (i : Fin (expected a b c)) (u : Coords a) :
    box u (rawY t i) (rawZ t i) ∈ F.space t :=
  F.ordinaryFront t (first_mem F.X _ _ i u)

theorem ownMiddleMem (i : Fin (expected a b c)) (v : Coords b) :
    box (F.X i) v (rawZ t i) ∈ F.space t :=
  F.ordinaryFront t (middle_mem F.X _ _ i v)

theorem ownLastMem (i : Fin (expected a b c)) (w : Coords c) :
    box (F.X i) (rawY t i) w ∈ F.space t :=
  F.ordinaryFront t (last_mem F.X _ _ i w)

theorem fullPivotMem (i j : Fin (expected a b c)) (h : (F.grp j).1 = (F.grp i).1) :
    box (F.Xnext i) (rawY t j) (rawZ t i) ∈ F.space t := by
  apply original_mixed_packet_full_pivot_dec25 F.X (rawY t) (rawZ t) F.Xnext
    F.slopes F.velocity F.center i j (congrArg axis h) (congrArg (axis ∘ finRotate a) h)
  filter_upwards [F.chartSlopes] with ρ H
  filter_upwards [H] with τ K
  exact K j i

#print axioms commonMem
#print axioms ownMiddleMem
#print axioms ownLastMem
#print axioms fullPivotMem
end
end RectangularH3.V24Central.Frame738

end

/- V24ProtectedFibres.lean, Proof43 -/
section
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
open RectangularH3.EarlyTransport46 RectangularH3.PaperPencil RectangularH3.Packet
namespace RectangularH3.V24Central.Frame738
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2500000
variable {a b c : ℕ}
open Filter
open scoped Topology
variable (F : Frame738 a b c) (t : Raw (expected a b c) b c → ℂ)

theorem ownAxis (g : Fin a) (x : Fin (mass a b c g)) :
    F.X (F.ownerMark g x) = axis g :=
  congrArg axis (F.mark_owner g x)

theorem nextAxis (g : Fin a) (x : Fin (mass a b c g)) :
    F.Xnext (F.ownerMark g x) = axis (finRotate a g) :=
  congrArg (axis ∘ finRotate a) (F.mark_owner g x)

theorem ownerFibre (g : Fin a) (x : Fin (mass a b c g)) (w : Coords c) :
    box (axis g) (rawY t (F.ownerMark g x)) w ∈ F.space t := by
  simpa only [F.ownAxis] using F.ownLastMem t (F.ownerMark g x) w

theorem predHereInj (g : Fin a) :
    Function.Injective (Sum.elim (F.ownerMark (prior g)) (F.ownerMark g)) := by
  let perm:=Equiv.sumComm (Fin (mass a b c (prior g))) (Fin (mass a b c g))
  have eq : Sum.elim (F.ownerMark (prior g)) (F.ownerMark g) =
      (F.bothMarks g) ∘ perm := by funext x; cases x <;> rfl
  rw [eq]
  exact (F.bothMarks g).injective.comp perm.injective

theorem twoOwnerSpan (h : Spark (Matrix.of (rawY t))) (g : Fin a) (v : Coords b) :
    ∃ w u, v = Matrix.vecMul w (labels (rawY t) (F.ownerMark (prior g))) +
      Matrix.vecMul u (labels (rawY t) (F.ownerMark g)) := by
  have e := F.sizeEq g
  unfold protectedCount at e
  exact original_two_owner_middle_span_from_raw_spark_dec25 (rawY t) h
    (F.ownerMark (prior g)) (F.ownerMark g) (F.predHereInj g) (by omega) v

theorem predFibre (h : Spark (Matrix.of (rawY t))) (g : Fin a)
    (i : Fin (expected a b c)) (hi : F.owner i = prior g) (v : Coords b) :
    box (axis g) v (rawZ t i) ∈ F.space t := by
  have xx : F.X i = axis (prior g) := congrArg axis hi
  have xy : F.Xnext i = axis g := congrArg axis
    ((congrArg (finRotate a) hi).trans ((finRotate a).apply_symm_apply g))
  apply original_full_pivot_third_fibre_from_two_actual_owners_dec25
    F.X (rawY t) (rawZ t) F.Xnext F.slopes F.velocity F.center i (F.ownerMark (prior g))
      (F.ownerMark g) g xy (fun l => (F.ownAxis _ l).trans xx.symm)
      (fun l => (F.nextAxis _ l).trans ((congrArg axis ((finRotate a).apply_symm_apply g)).trans xy.symm))
      (F.ownAxis g) _ (F.twoOwnerSpan t h g) v
  filter_upwards [F.chartSlopes] with ρ H
  filter_upwards [H] with τ K
  exact fun l => K _ i

theorem protectedFibre (h : Spark (Matrix.of (rawY t))) (g : Fin a)
    (i : Fin (protectedCount a b c g)) (v : Coords b) :
    box (axis g) v (rawZ t (F.fixedMarks g i)) ∈ F.space t := by
  have mem : F.fixedMarks g i ∈ Set.range (F.bothMarks g) := ⟨finSumFinEquiv.symm i, rfl⟩
  rcases (F.both_iff g _).mp mem with e|e
  · have ex : F.X (F.fixedMarks g i) = axis g := congrArg axis e
    simpa only [ex] using F.ownMiddleMem t (F.fixedMarks g i) v
  exact F.predFibre t h g _ e v
#print axioms twoOwnerSpan
#print axioms predFibre
#print axioms protectedFibre
end
end RectangularH3.V24Central.Frame738

end

/- V24Bank.lean, Proof43 -/
section
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
open RectangularH3.EarlyTransport46 RectangularH3.PaperPencil RectangularH3.Packet
namespace RectangularH3.V24Central.Frame738
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2500000
variable {a b c : ℕ}
open Matrix MvPolynomial
local instance bankLabel {m s b c : ℕ} {J : Type} [Fintype J] :
    Fintype (ActualCompleteRowLabel1225 m s b c J) := by
  unfold ActualCompleteRowLabel1225; infer_instance
local instance blockRow {r b : ℕ} {I : Type} [Fintype I] {D : I → OriginalNamedReceiverBlock1225 r b} :
    Fintype (OriginalBlockRows1225 D) := by
  unfold OriginalBlockRows1225; infer_instance
variable (F : Frame738 a b c)
abbrev Chart738 (a b c : ℕ) := Raw (expected a b c) b c
abbrev LocalPoly (a b c : ℕ) := MvPolynomial (Chart738 a b c) ℂ

/-- Every arm uses the same polynomial condition on the common raw chart.
It also certifies the chosen projected kernels for all possible transfers. -/
theorem commonOpen :
    ∃ P : LocalPoly a b c, P ≠ 0 ∧ ∀ t : Chart738 a b c → ℂ, eval t P ≠ 0 →
      sameRawOriginalKernelDataAt1225 t ∧
      ∀ g : Fin a,
        (∀ i w, box (axis g) (rawY t (F.ownerMark g i)) w ∈ F.space t) ∧
        (∀ i v, box (axis g) v (rawZ t (F.fixedMarks g i)) ∈ F.space t) := by
  obtain ⟨P,hP,pay⟩ := one_original_nonzero_guard_pays_every_named_terminal_kernel_on_every_donor1225
    (expected a b c) b c
  exact ⟨P,hP,fun t ht => ⟨pay t ht,fun g =>
    ⟨F.ownerFibre t g,F.protectedFibre t (pay t ht).1 g⟩⟩⟩

/-- The sum-label reader and the raw projection use exactly the same rows. -/
theorem receiverMem {J : Type} [Fintype J] (g : Fin a)
    (R : Matrix J (Fin b × Fin c) (LocalPoly a b c))
    (t : Chart738 a b c → ℂ) (h : Spark (Matrix.of (rawY t)))
    (transfer : ∀ j, originalComponentEmbed735 g ((R.map (eval t)) j) ∈ F.space t)
    (i : Fin (Fintype.card (ActualCompleteRowLabel1225
      (mass a b c g) (protectedCount a b c g) b c J))) :
    originalComponentEmbed735 g (((tinyFinNamedWholeOriginalRawReceiver1225
      (F.ownerMark g) (F.fixedMarks g) R).map (eval t)) i) ∈ F.space t := by
  have eq := funext (tiny_fin_named_raw_row_reads_the_actual_sum_label1225
    (F.ownerMark g) (F.fixedMarks g) R t i)
  rw [eq]
  have ax : (Pi.single g (1:ℂ) : Coords a) = axis g := by
    funext v; simp [axis,Pi.single_apply,eq_comm]
  generalize (Fintype.equivFin _).symm i = j
  rcases j with ⟨x,k⟩|⟨k,x⟩|j
  · have q : originalCompleteReceiverRows1225 (labels (rawY t) (F.ownerMark g))
        (labels (rawZ t) (F.fixedMarks g)) (R.map (eval t)) (.inl (x,k)) =
        fun u => rawY t (F.ownerMark g x) u.1 * axis k u.2 := by
      funext u
      simp [originalCompleteReceiverRows1225,labels,axis,mul_ite]
    rw [q,original_component_box735,ax]
    exact F.ownerFibre t g x (axis k)
  · have q : originalCompleteReceiverRows1225 (labels (rawY t) (F.ownerMark g))
        (labels (rawZ t) (F.fixedMarks g)) (R.map (eval t)) (.inr (.inl (k,x))) =
        fun u => axis k u.1 * rawZ t (F.fixedMarks g x) u.2 := by
      funext u
      simp [originalCompleteReceiverRows1225,labels,axis,ite_mul]
      rfl
    rw [q,original_component_box735,ax]
    exact F.protectedFibre t h g x (axis k)
  exact transfer j
#print axioms commonOpen
#print axioms receiverMem

def Admissible (auth : Fin a → OriginalNamedReceiverBlock1225 (expected a b c) b → Prop) : Prop :=
  ∀ t : Chart738 a b c → ℂ, sameRawOriginalKernelDataAt1225 t →
    ∀ g D, auth g D → ∀ v : trueBlockRawPivotParams1225 (b:=b) (s:=D.s) D.B,
      trueBlockRawPivotsActuallyDisjoint1225 (b:=b) (s:=D.s) D.B v → ∀ j : Fin D.n,
        originalComponentEmbed735 g (((trueBlockRawPolynomial1225 (b:=b) (c:=c)
          D.donor D.next D.anchor D.B v).map (eval t)) j) ∈ F.space t

def Banks (auth : Fin a → OriginalNamedReceiverBlock1225 (expected a b c) b → Prop) : Prop :=
  ∀ g, originalAuthenticF121Bank1225 (b:=b) (c:=c) (F.ownerMark g) (F.fixedMarks g) (auth g)

theorem rowsOfBanks {auth : Fin a → OriginalNamedReceiverBlock1225 (expected a b c) b → Prop}
    (bank : F.Banks auth) (read : F.Admissible auth) : F.LocalRows := by
  choose I ins D authD uv good sample ran using bank
  let _ : ∀ g, Fintype (I g) := ins
  let J := fun g => OriginalBlockRows1225 (D g)
  let R := fun g => polynomialOfAllNamedActualBlocks1225 (c:=c) (D g) (uv g)
  let n := fun g => Fintype.card (ActualCompleteRowLabel1225
    (mass a b c g) (protectedCount a b c g) b c (J g))
  let M := fun g => tinyFinNamedWholeOriginalRawReceiver1225 (F.ownerMark g) (F.fixedMarks g) (R g)
  obtain ⟨P,hP,pay⟩ := F.commonOpen
  refine ⟨n,1,M,(fun _ => P),fun _ => hP,fun g => ⟨sample g,ran g⟩,?_⟩
  intro t h g i
  have raw := (pay t (h 0)).1
  apply F.receiverMem g (R g) t raw.1 _ i
  intro j
  exact read t raw g (D g j.1) (authD g j.1) (uv g j.1) (good g j.1) j.2

theorem gridOfBanks {auth : Fin a → OriginalNamedReceiverBlock1225 (expected a b c) b → Prop}
    (bank : F.Banks auth) (read : F.Admissible auth) :
    GridSpan a b c (expected a b c) :=
  F.grid (F.rowsOfBanks bank read)

#print axioms rowsOfBanks
#print axioms gridOfBanks
end
end RectangularH3.V24Central.Frame738

end

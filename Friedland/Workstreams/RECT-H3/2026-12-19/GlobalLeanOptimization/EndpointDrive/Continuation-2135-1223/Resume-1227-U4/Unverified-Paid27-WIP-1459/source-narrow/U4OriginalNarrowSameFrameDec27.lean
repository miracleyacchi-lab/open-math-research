import U4OriginalNarrowPhysicalConstantsDec27
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
open RectangularH3.EarlyTransport46 RectangularH3.PaperPencil RectangularH3.Packet
namespace RectangularH3.V24Central
open scoped BigOperators Classical
set_option maxHeartbeats 2600000
noncomputable section
variable {a b c : ℕ}

theorem paperFourN {a b c : ℕ} (ha : 25≤a) (wide : 3*a≤b ∧ 120≤b ∧ b<16*a ∧ (4*a+2≤b ∨ L a b+6≤c) ∧ (220≤b ∨ c≤L a b+13))
    (lo : L a b+5≤c) (cap : c≤L a b+27) : fourAt a b c := by
  let r := expected a b c
  let m := r/a
  let N := finRotate a
  obtain ⟨_,pos,_,pts,⟨F,bd,h⟩,_⟩ := physicalConstantsN ha wide lo cap
  change 1≤2*m-b at pos
  have unit (i : Fin a) : 2*m ≤ nativeSupplyU6 a b (expected a b c) i :=
    Nat.mul_comm 2 m ▸ Nat.mul_le_mul (pts i).2.2.1 (pts i).1
  refine four_of_balance N _ _ F h ?_
  intro i
  have : c-L a b≤27 := by omega
  exact (bd i).trans (by have := unit i;have := unit (N.symm i);have := unit (N.symm (N.symm i));omega)

theorem allPacketsN {a b c : ℕ} (ha : 25≤a) (wide : 3*a≤b ∧ 120≤b ∧ b<16*a ∧ (4*a+2≤b ∨ L a b+6≤c) ∧ (220≤b ∨ c≤L a b+13))
    (lo : L a b+5≤c) (cap : c≤L a b+27) : Packet738 a b c := by
  let r := expected a b c
  let m := r/a
  let M := balancedOwner100 a r
  let d := thirdDegree100 a b r
  let N := finRotate a
  let sig:=r*(L a b+c)-a*b*c
  obtain ⟨_,pm,_,pts,_,_⟩ := physicalConstantsN ha wide lo cap
  change 1≤2*m-b at pm
  obtain ⟨A,B,C,D,rows,cols⟩ := paperFourN ha wide lo cap
  let V : Fin a→Fin 4→ℕ := fun i j=>if j=0 then A i else if j=1 then B i else if j=2 then C i else D i
  have eq (i) : ∑ j,V i j=nativeSupplyU6 a b r i := by
    rw [Fin.sum_univ_four]
    exact rows i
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
  refine ⟨V,?_,eq,?_,?_⟩
  · intro i
    let u:=M i-3*(2*d i+1)
    have bound : d i≤15 := (pts i).2.1
    have count : m≤M i := (pts i).2.2.1
    have small : 2*d i≤t+2 := by
      have := (balanced_owner_pair_bounds100 (R:=r) (show 0<a by omega) i).2
      unfold d thirdDegree100
      omega
    have narrow : 220≤b ∨ t≤13 := by unfold t;omega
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
  have dp : d (N.symm g)≤15 := (pts _).2.1
  have di : 2*d i≤t+2 := by
    have := (balanced_owner_pair_bounds100 (R:=r) (show 0<a by omega) i).2
    unfold d thirdDegree100
    omega
  change 2*d i+1≤c-b-d (N.symm g)
  omega

theorem seatsOfDataN {a b c : ℕ} (ha : 25≤a) (wide : 3*a≤b ∧ 120≤b ∧ b<16*a ∧ (4*a+2≤b ∨ L a b+6≤c) ∧ (220≤b ∨ c≤L a b+13))
    (lo : L a b+5≤c) (cap : c≤L a b+27) : OriginalSeats a b c := by
  let r:=expected a b c
  let m:=r/a
  let sig:=r*(L a b+c)-a*b*c
  let N:=finRotate a
  let P:=N.symm
  let M:=balancedOwner100 a r
  let d:=thirdDegree100 a b r
  obtain ⟨_,h,_,pts,_,data⟩ := physicalConstantsN ha wide lo cap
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

theorem plan738N {a b c : ℕ} (ha : 25≤a) (wide : 3*a≤b ∧ 120≤b ∧ b<16*a ∧ (4*a+2≤b ∨ L a b+6≤c) ∧ (220≤b ∨ c≤L a b+13))
    (lo : L a b+5≤c) (cap : c≤L a b+27) : FourPlan a b c := by
  let r := expected a b c
  let sig:=r*(L a b+c)-a*b*c
  let M:=balancedOwner100 a r
  let d:=thirdDegree100 a b r
  let N:=finRotate a
  let P:=N.symm
  obtain ⟨V,plans,_,cols,len⟩ := allPacketsN ha wide lo cap
  have h (i : Fin a) := readPieces (plans i)
  choose ps count eq using h
  have receipts := seatsOfDataN ha wide lo cap
  have pts := (physicalConstantsN ha wide lo cap).2.2.2.1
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

theorem frame738N {a b c : ℕ} (ha : 25≤a) (wide : 3*a≤b ∧ 120≤b ∧ b<16*a ∧ (4*a+2≤b ∨ L a b+6≤c) ∧ (220≤b ∨ c≤L a b+13))
    (lo : L a b+5≤c) (cap : c≤L a b+27) : Nonempty (Frame738 a b c) := by
  obtain ⟨ps,count,place⟩ := plan738N ha wide lo cap
  have capd := (physicalConstantsN ha wide lo cap).2.2.2.1
  have n := exactLabels ps (by omega : 0<a) (r:=expected a b c) (fun i=>(count i).2 0)
  let e := Fintype.equivOfCardEq (n.trans (Fintype.card_fin _).symm)
  exact ⟨⟨ps,count,e,fun i=>⟨(capd i).1,Nat.lt_succ_of_le (capd i).2.1⟩,
    directions (by omega),place⟩⟩

#print axioms frame738N
end
end RectangularH3.V24Central

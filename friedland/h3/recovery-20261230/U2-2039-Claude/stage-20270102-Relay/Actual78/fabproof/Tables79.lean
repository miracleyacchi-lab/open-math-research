import Frontier78
import U2V5_17_25
import U2V5_13_33
import U2V5_16_27
import U2T6_12_30
import U2T6_13_28
import U2T6_14_26
import U2T7_12_26
import U2T7_13_24
import U2T8_9_31
import U2T7_11_29
import U2V5_14_32
import U2T7_10_32
import U2T8_10_28
import U2T6_11_34

namespace RectangularH3.U2Jan.Tables79
open RankTable MultiLedger Endpoint CertificateScope
set_option Elab.async false
set_option maxHeartbeats 20000000
set_option maxRecDepth 65000
variable {a b c:ℕ}
def fresh : List Triple := [(5,17,25),(5,13,33),(5,16,27),(6,12,30),(6,13,28),(6,14,26),(7,12,26),(7,13,24),(8,9,31),(7,11,29),(5,14,32),(7,10,32),(8,10,28),(6,11,34)]
theorem admitted : fresh.all admits=true := by decide +kernel
theorem valid (h : (a,b,c)∈fresh) : finite a b c := by
  have he := List.all_eq_true.mp admitted _ h
  unfold admits at he
  dsimp only at he
  obtain ⟨lo,up,ab,bd,dd,eq,rv⟩ := of_decide_eq_true he
  obtain ⟨ht,hq,h1,h2,h3,h4,h5,h6⟩ := rv
  rw [←eq] at h1 h2 h3 h4 h6
  exact ⟨_,lo,up,ab,bd,dd,ht,hq,eq,h1,h2,h3,h4,h5,h6⟩

theorem proved (h : (a,b,c)∈fresh) : GridSpan a b c (expected a b c) := by
  simp only [fresh,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact Double.trimmed_grid (a:=5) (b:=17) (c:=25) (r:=48) (by decide) Trim.pass5_17_25
  · exact Double.trimmed_grid (a:=5) (b:=13) (c:=33) (r:=44) (by decide) Trim.pass5_13_33
  · exact Double.trimmed_grid (a:=5) (b:=16) (c:=27) (r:=47) (by decide) Trim.pass5_16_27
  · exact Binary.trimmed_grid (a:=6) (b:=12) (c:=30) (r:=47) (by decide) Trim.pass6_12_30
  · exact Binary.trimmed_grid (a:=6) (b:=13) (c:=28) (r:=49) (by decide) Trim.pass6_13_28
  · exact Binary.trimmed_grid (a:=6) (b:=14) (c:=26) (r:=50) (by decide) Trim.pass6_14_26
  · exact Binary.trimmed_grid (a:=7) (b:=12) (c:=26) (r:=51) (by decide) Trim.pass7_12_26
  · exact Binary.trimmed_grid (a:=7) (b:=13) (c:=24) (r:=52) (by decide) Trim.pass7_13_24
  · exact Binary.trimmed_grid (a:=8) (b:=9) (c:=31) (r:=49) (by decide) Trim.pass8_9_31
  · exact Binary.trimmed_grid (a:=7) (b:=11) (c:=29) (r:=50) (by decide) Trim.pass7_11_29
  · exact Double.trimmed_grid (a:=5) (b:=14) (c:=32) (r:=46) (by decide) Trim.pass5_14_32
  · exact Binary.trimmed_grid (a:=7) (b:=10) (c:=32) (r:=48) (by decide) Trim.pass7_10_32
  · exact Binary.trimmed_grid (a:=8) (b:=10) (c:=28) (r:=51) (by decide) Trim.pass8_10_28
  · exact Binary.trimmed_grid (a:=6) (b:=11) (c:=34) (r:=46) (by decide) Trim.pass6_11_34

theorem separate : Disjoint MultiFinite157.paid fresh.toFinset := by
  have eq:fresh.all (fun t => !MultiLedger.hit t && decide (t∉Advance157.certified))=true:=by decide +kernel
  apply Finset.disjoint_left.mpr
  intro t old now
  have ne:=List.all_eq_true.mp eq _ (List.mem_toFinset.mp now)
  simp only [Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at ne
  rcases Finset.mem_union.mp old with h|h
  · have e:=List.all_eq_true.mp all_tests.2 _ (List.mem_toFinset.mp h)
    exact Bool.noConfusion (e.symm.trans ne.1)
  exact ne.2 (List.mem_filter.mp (List.mem_toFinset.mp h)).1

def paid:=MultiFinite157.paid ∪ fresh.toFinset
def left:=whole \ paid
theorem count:paid.card=5837 := by
  rw [paid,Finset.card_union_of_disjoint separate,MultiFinite157.count]
  have h:fresh.Nodup:=by decide +kernel
  rw [List.toFinset_card_of_nodup h]
  decide +kernel

theorem covered (h:(a,b,c)∈paid) :
    (a,b,c)∈whole ∧ GridSpan a b c (expected a b c) := by
  rcases Finset.mem_union.mp h with m|m
  · exact MultiFinite157.proved m
  have t:=List.mem_toFinset.mp m
  exact ⟨RankTable.mem.mpr (valid t),proved t⟩

theorem exact_count:left.card=50181 := by
  have sub:paid ⊆ whole:=by rintro ⟨a,b,c⟩ h;exact (covered h).1
  rw [left,Finset.card_sdiff_of_subset sub,RankTable.exact_count,count]

theorem finite_iff :
    Endpoint.H2 ↔ ∀ a b c, (a,b,c)∈left → Narrow.Left a b c →
      PlusPlane.check a b c=false → Radial a b c (expected a b c) := by
  rw [as_table]
  constructor
  · exact fun h a b c u _ _ => equivalence.mpr (h a b c (RankTable.mem.mp (Finset.mem_sdiff.mp u).1))
  intro h a b c f
  by_cases e : (a,b,c)∈paid
  · exact (covered e).2
  have u : (a,b,c)∈left := Finset.mem_sdiff.mpr ⟨RankTable.mem.mpr f,e⟩
  cases t : PlusPlane.check a b c with
  | true => exact PlusPlane.sound t
  | false => exact Narrow.reduce (fun bad => equivalence.mp (h _ _ _ u bad t))

open Row in
def hit (a b d : Nat) :=
  let c := endpoint a b d
  if 5≤a ∧ a≤b ∧ Row.valid a b d ∧ 2125≤a*b*c ∧ a*b*c≤2249 then decide (PlusPlane.check a b c=true ∨ (a,b,c)∈(fresh ++ Advance157.certified)) else true

theorem scanned : Row.all (fun a => Row.all (fun b =>
    Row.all (hit a b) (3*b-(a+b-2)+1)) 18) 18 = true := by decide +kernel

open Row in
theorem small {a b c : Nat} (f : finite a b c) (u : 2125≤a*b*c) (v : a*b*c≤2249) : PlusPlane.check a b c=true ∨ (a,b,c)∈(fresh ++ Advance157.certified) := by
  obtain ⟨d,ha,_,hab,_,hd,he,hq,hc,h1,h2,h3,h4,h5,h6⟩ := f
  have hb : b<18 := by
    apply Nat.lt_of_not_ge
    intro ge
    have k := Nat.mul_le_mul (Nat.mul_le_mul ha ge) (show 26≤c by omega)
    omega
  have ha' := Row.allAt (n:=18) (i:=a) scanned (by omega)
  have hb' := Row.allAt (n:=18) (i:=b) ha' hb
  have ht := Row.allAt (i:=d) (f:=hit a b) (n:=3*b-(a+b-2)+1) hb' (Nat.lt_succ_of_le hd)
  change c=endpoint a b d at hc
  subst c
  have ok : Row.valid a b d := ⟨he,hq,h1,h2,h3,h4,h5,h6⟩
  unfold hit at ht
  dsimp only at ht
  rw [if_pos ⟨ha,hab,ok,u,v⟩] at ht
  exact of_decide_eq_true ht



theorem below (f:finite a b c) (v:a*b*c<2250) :
    GridSpan a b c (expected a b c) := by
  by_cases h:a*b*c<2125
  · exact PlusBand.below f h
  rcases small f (by omega) (by omega) with yes|yes
  · exact PlusPlane.sound yes
  exact (List.mem_append.mp yes).elim proved Advance157.proved

#print axioms count
#print axioms proved
#print axioms covered
#print axioms exact_count
#print axioms finite_iff
#print axioms below
end RectangularH3.U2Jan.Tables79

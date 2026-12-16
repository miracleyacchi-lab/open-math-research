import UpperPacketCoverage

namespace RectangularH3.Packet.Upper
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def catalogue : List ℕ := data0 ++ data1 ++ data2 ++ data3 ++ data4 ++ data5 ++ data6

def decode (z : ℕ) : ℕ × ℕ × ℕ := (z%32,z/32%128,z/4096%512)
def keys := catalogue.map decode

theorem all_good : catalogue.all checked = true := by
  simp only [catalogue,List.all_append,good0,good1,good2,good3,good4,good5,good6,Bool.and_true]

def admissible (t : ℕ × ℕ × ℕ) : Bool :=
  let (a,b,c) := t
  decide (13≤a ∧ a≤24 ∧ a≤b ∧ b≤64 ∧ b<c ∧ c<(a-1)*(b-1) ∧
          2*(a+b-2)≤c+5 ∧ 3*b<a*b-Atlas.rank a b c)

theorem all_admissible : keys.all admissible = true := by decide +kernel

theorem grid_key {a b c : ℕ} (hk : (a,b,c) ∈ keys) :
    GridSpan a b c (expected a b c) := by
  have ha := List.all_eq_true.mp all_admissible _ hk
  change decide (13≤a ∧ a≤24 ∧ a≤b ∧ b≤64 ∧ b<c ∧ c<(a-1)*(b-1) ∧
          2*(a+b-2)≤c+5 ∧ 3*b<a*b-Atlas.rank a b c) = true at ha
  obtain ⟨ha,_,hab,_,hbc,_,_,_⟩ := of_decide_eq_true ha
  obtain ⟨z,hz,he⟩ := List.mem_map.mp hk
  simp only [decode,Prod.mk.injEq] at he
  obtain ⟨rfl,rfl,rfl⟩ := he
  exact Rotor.grid_probe (code:=z/2097152) (by omega) (by omega) (by omega)
    (List.all_eq_true.mp all_good z hz)

theorem catalogue_size : keys.length=206 := by decide +kernel
theorem catalogue_unique : keys.Nodup := by decide +kernel
theorem catalogue_small : (keys.filter fun t => t.2.1≤34).length=85 := by decide +kernel
theorem catalogue_wide : (keys.filter fun t => 35≤t.2.1).length=121 := by decide +kernel
theorem example_narrow : GridSpan 13 15 47 (expected 13 15 47) :=
  grid_key (by decide +kernel)
theorem example_wide : GridSpan 13 36 89 (expected 13 36 89) :=
  grid_key (by decide +kernel)

#print axioms grid_key
#print axioms all_admissible
#print axioms catalogue_unique
#print axioms catalogue_size
#print axioms catalogue_small
#print axioms catalogue_wide
#print axioms example_narrow
#print axioms example_wide
end RectangularH3.Packet.Upper

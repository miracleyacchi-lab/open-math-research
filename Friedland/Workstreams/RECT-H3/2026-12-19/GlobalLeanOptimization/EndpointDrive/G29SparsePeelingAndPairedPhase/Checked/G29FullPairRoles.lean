import G29FullPair1011RoleLabels
import Mathlib.Data.Finset.Sort
namespace RectangularH3.External.G29.FullPairRoles
open FullPair1011
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 9000000
def prefixTape : Nat := 0x16358a4490e429064095a559525394a519424f93a4d9324b92a499224791a450015a566328c6308be2e9124390a419023f8fa3d8f23b8ea398e2378da358d233001515422087e1e8761c8ca318c22f8ba2d8b22b8aa298a22789a258922388a210014851e0e8360c82e0a8821f87a1d8721b86a198621785a158521384a118420f0013f4f9fc7edfa7e5f883a0d8320b82a098220781a058120380a01801ff7f9fd001364d5ea7a5e879de67f1fb7e9f97e1f77d9f57d1f37c9f17c1ef7b9ed7b1eb0012d4b1d875dd6755d47a9e97a1e7799e5791e3789e1781df779dd771db769d90012448dc6715c470dc2761d7759d5751d3749d1741cf739cd731cb729c9721c70011b469b46cdb26c5b0719c5711c3709c1701bf6f9bd6f1bb6e9b96e1b76d9b500112445a2685a067d9e6d1b36c9b16c1af6b9ad6b1ab6a9a96a1a7699a5691a3001094219063d8e6358c689a16819f6799d6719b6699966197659956519364991001003fd7e5f57c5ed7a6418f6398d6318b62989621876198561183609816017f000f73d96c5ad6a5a5685f97d5f17b5e9795e1775d9755d1735c9715c16f5b96d000ee3b55a5655855d565b16b5a9695a1675996559163589615815f5795d5715b000e53914851d465154456959561575595555153549515414f5394d5314b52949000dc36d364d5344cd32521475194551143509415013f4f93d4f13b4e9394e137000d33492448d22485204d9354d1334c9314c12f4b92d4b12b4a9294a12749925000ca325124451043d0e49123489214811f4791d4711b46919461174591545113000c1301003fcfe3f4fc449114410f4390d4310b4290942107419054110340901000b82dcee3b4ec3acea400ff3f8fd3f0fb3e8f93e0f73d8f53d0f33c8f13c0ef000af2b8dc36cda364d83b8ed3b0eb3a8e93a0e7398e5390e3388e1380df378dd000a6294ca324c831cc6370db368d9360d7358d5350d3348d1340cf338cd330cb0009d270b82dcb62d4b4328c9320c7318c5310c3308c1300bf2f8bd2f0bb2e8b90009424ca6294a428ca22e0b72d8b52d0b32c8b12c0af2b8ad2b0ab2a8a92a0a70008b2289424c9224490298a5290a3288a12809f2789d2709b268992609725895000701bc82204801fc7e25093248912408f2388d2308b228892208721885210830005e174701bc6e1b46c208812007f1f87d1f07b1e8791e0771d8751d0731c871000822045e1745c16c5a1c06f1b86d1b06b1a8691a0671986519063188611805f000671984c12c4a124481785d1705b16859160571585515053148511404f1384d000551503a0e4380dc361304b12849120471184511043108411003f0f83d0f03b0004c12c2809c26094240e8390e0370d8350d0330c8310c02f0b82d0b02b0a82900043108160541404c120a0270982509023088210801f0781d0701b0681906017

def firstRole (b : Fin 32) (i : Fin 26) : Fin 608 :=
  ⟨readTape prefixTape 10 (b.val*26+i.val) % 608,Nat.mod_lt _ (by decide)⟩

theorem prefix_unique : ∀ b : Fin 32, (List.ofFn (firstRole b)).Nodup := by
  decide +kernel

def roleEmb (b : Fin 32) : Fin 26 ↪ Fin 608 :=
  ⟨firstRole b,List.nodup_ofFn.mp (prefix_unique b)⟩

def used (b : Fin 32) : Finset (Fin 608) := Finset.univ.map (roleEmb b)

theorem used_card (b : Fin 32) : (used b).card=26 := by simp [used]

def firstEquiv (b : Fin 32) : Fin 26 ≃ {x : Fin 608 // x ∈ used b} :=
  Equiv.ofBijective (fun i => ⟨firstRole b i, by
    exact Finset.mem_map.mpr ⟨i,Finset.mem_univ i,rfl⟩⟩)
    ⟨fun i j h => (roleEmb b).injective (congrArg Subtype.val h),by
      intro x
      obtain ⟨i,_,hi⟩ := Finset.mem_map.mp x.property
      exact ⟨i,Subtype.ext hi⟩⟩

def rest (b : Fin 32) : Finset (Fin 608) := Finset.univ \ used b

theorem rest_card (b : Fin 32) : (rest b).card=582 := by
  unfold rest
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),used_card]
  simp

def restEquiv (b : Fin 32) : Fin 582 ≃ {x : Fin 608 // x ∉ used b} :=
  ((rest b).orderIsoOfFin (rest_card b)).toEquiv.trans
    (Equiv.subtypeEquivRight (fun _ => by simp [rest]))

def allRoles (b : Fin 32) : Fin 608 ≃ Fin 608 :=
  ((@finSumFinEquiv 26 582).symm : Fin 608 ≃ Fin 26 ⊕ Fin 582).trans
    ((Equiv.sumCongr (firstEquiv b) (restEquiv b)).trans (Equiv.sumCompl (· ∈ used b)))

#print axioms prefix_unique
#print axioms allRoles
end
end RectangularH3.External.G29.FullPairRoles

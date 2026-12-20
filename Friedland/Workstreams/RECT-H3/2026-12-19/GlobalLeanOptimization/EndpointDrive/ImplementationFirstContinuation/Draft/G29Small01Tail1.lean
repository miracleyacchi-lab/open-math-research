import G29Small01Peel1
import G29TemporalRowRead
namespace RectangularH3.External.G29.Small01
namespace Bank1
open Matrix RectangularH3.SparsePeeling RectangularH3.Krylov
open scoped BigOperators
noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 9000000
open Mixed89 (readBits)
instance : NeZero remain := ⟨by decide⟩

def scaleTape : Nat := 0xd82c8d09b903f8fbb4444f6e12bdec5463a46c4f0e73dd476c124391d42a7cd83d360c4f4f8c9d0f836e47f35ae8482dfa33b9f2f817ca5b2139e2166ccc78a95ac68f94fe6ea4a50a3a28b12538ed629086139096779e26992e097a05025f94bbd3734f6749b683d4a01949a3186c26c4d05f467bc223d61e48377b9a662b9805d2258a0ed5bfa3d04b0a1e91da64c222ee8fb24dc390770a0901c5e2473e55f717c2eb09175772bd9fb31cfdf0dd0ac059b8470de029a6f4f760fb30654441030c36b9734275c5d68579f229bc2217f6bf1f873331cc0a5c3d373bb0355c2c7aea3d0ca2a30e8f7d65233c7cbca3dc98f3b0d49e0180609795a5924e580f3232fc3f5e245c93ccf807b67e26af17275a408aa8019fc2a01b02cd331147eb2ddc2dfb98b1c226c52e9e7a084c40d6f93e73fd14a9b3d06d97286103625ad021945e21ec7ca0f75d69121e1aceff56b5005f8e925f08e7926ac4d6cec3bd8b8b2b808160ee86ea30ec057257c927d3c4f6195c32244680c0738e2ae9546e1a94d2c37a169adfa61ed166d71df191e754eac8d974ee7c60ac9ba0c0ede83ead759e0908088e8832b4aa9ba0d1803394ed84005beebabc8bedc55c195d9aca0abf1fc822edaec21015a4ab7273182829b3c121b9fd91fcaf65b33424b94b348c4a9fb058662ecaccca49eed63c9871d152f097975ee72a5ef7204b0eead0b95fdb652ee75c9fe5cd553ae62694a7789b62343e434fca16b46171774f49d87cf81d4687741222e9c4a6ea2279c4a48ca544f70f2e3b28d4f4c192b7e95980d46cd245f19f85843a65e4080c91d693bd902883f0e63bf812ddf20b21dd6b1fdcee67f7e1507436372aabe09951b10db462c4c50e2cb05a211d5cc26e4747c9e29e5ce879b24ba34e542d00c225169961e0113791afc7ce350bc3eb3bd0f3ea1872915dafcba48736bba65e87868125982f8dafad98f04861513add3c90fdd15231be9d04b56c6280761b4caee9eb4b7964a8f380769ef323ada1af50a00968c25a069f8e97c84860ef113da76017b4864c3d564452e9e3c1f5b621741ba456b481acaf68329a592b05af3a77fd2b1efd2ab0132151a3a0b003fae249b67e5f8f5143c43ef4e51b31c2edcad6975732d6f126f84d18451f0213cfbcec40642580bc6e71837e5e59ea6d53c2c174fdda83075e14e2e0b55bcc5ce0c99fa7d26dd2e0ba1a298b7ec3e840f918227349a80f04cd503cbcbdd0d15395da288c08f098ef3a7d7e726c1b544c1fb3b76e1a64f647078a9aa01b93f8bd3123a24e200ad056f0591f6ef598362653fc243b2f77a23904a3ec9bd7bea57ad1715042c55d779da6f1c9905d2a9526a579c392be6e952f2b320944b11a6ac24a9a534be7c8b50ab1a692fc15a7aa40609348e9e5386d29db59f1bf414d81d32ce28923304d6d8332c673081e39c31885044ee77171cb4d08c450af4703431ceb09f4e5172f29561dd5a167c85b6659f2b24c0f1604a8709f4af9f626bb27eb8c28ed374abfb670a16c6b05d512a544cd5a66699da7bedc5dfe8c880a71b64a39d4735f0ef3d3b023d77e967117367df6e55f082604cf228d05c8be3aa0244c10508eb5e76e94a89bc1d0f8234268f9fe73e31c4d18b1ddca7f13c6b240232c32b4823682ac0f248f8a61f51cb1b7d1f064ec63b0a7bd20a26e7b4a923a3954d782b420dd32ff237684d5db915259ff4172bbfa2ac6ee272270b5f675d6f316fec46ace15c2f4c4559ac3bf4a79f517d0f621077f8c05d399c76fe26cf996a2b14e9cb95d9f971b4f20a06c66d4c02e6f621317cccafc57d89b56ee94c345a
def scaleNat (j : Fin remain) : Nat := readBits 10 scaleTape j.val
def scale (j : Fin remain) : ZMod 1009 := scaleNat j
def exactScaled : Matrix (Fin remain) (Fin remain) (ZMod 1009) :=
  tailOrdered * diagonal scale
def exactScaledNat : Matrix (Fin remain) (Fin remain) Nat :=
  Matrix.of fun i j => ((tailOrdered i j) * scale j).val

theorem exactScaled_eq : exactScaledNat.map (Nat.castRingHom (ZMod 1009)) = exactScaled := by
  ext i j
  simp [exactScaled,exactScaledNat,Matrix.mul_diagonal]

def offsetIndex : Fin remain → Fin 1103 :=
  after (show pivotCount≤1103 by decide)

def tailCols (i : Fin remain) : List (Fin remain) :=
  ((oldCandidateIndices (offsetIndex i)).filterMap fun oc =>
    let c := index invC oc
    if pivotCount≤c.val then some (Fin.ofNat remain (c.val-pivotCount)) else none).dedup

theorem tailCols_covers (i j : Fin remain) (h : exactScaledNat i j ≠ 0) :
    j ∈ tailCols i := by
  have hz : bankOrdered (offsetIndex i) (offsetIndex j) ≠ 0 := by
    intro he
    apply h
    change (bankOrdered (offsetIndex i) (offsetIndex j)*scale j).val=0
    rw [he,zero_mul]
    rfl
  have hc := candidateOfNonzero _ _ hz
  unfold tailCols
  rw [List.mem_dedup]
  apply List.mem_filterMap.mpr
  refine ⟨index cTape (offsetIndex j),hc,?_⟩
  rw [cinv]
  have hj : pivotCount≤(offsetIndex j).val := Nat.le_add_right _ _
  rw [if_pos hj]
  congr 1
  apply Fin.ext
  change (pivotCount+j.val-pivotCount)%remain=j.val
  rw [Nat.add_sub_cancel_left,Nat.mod_eq_of_lt j.isLt]

def exactSupport (i : Fin remain) : Finset (Fin remain) :=
  (tailCols i).toFinset

theorem exactScaledNat_zero (i j : Fin remain) (h : j∉exactSupport i) :
    exactScaledNat i j = 0 := by
  by_contra he
  exact h (List.mem_toFinset.mpr (tailCols_covers i j he))

theorem exactScaledNat_bound (i j : Fin remain) : exactScaledNat i j ≤ 1008 := by
  have h := ZMod.val_lt (tailOrdered i j * scale j)
  exact Nat.le_of_lt_succ h

def sortedNZ (i : Fin remain) : List (Fin remain) :=
  ((tailCols i).filter fun j => exactScaledNat i j != 0).mergeSort (fun a b => a.val ≤ b.val)

def packedActual (i : Fin remain) : Nat :=
  pack22 ((sortedNZ i).map fun j => (j.val, exactScaledNat i j))

theorem actual_mass (f : Nat → Nat) (i : Fin remain) (hLen : (sortedNZ i).length≤16) :
    rowMass22 f 16 (packedActual i) =
      ∑ j, exactScaledNat i j * f j.val := by
  unfold packedActual
  rw [rowMass22_pack22 f _ 16 (by simpa using hLen)]
  · simp only [List.map_map]
    have hd : (sortedNZ i).Nodup := by
      unfold sortedNZ
      apply (List.mergeSort_perm _ _).nodup_iff.mpr
      exact List.Nodup.filter _ (List.nodup_dedup _)
    rw [← List.sum_toFinset _ hd]
    apply Finset.sum_subset (Finset.subset_univ _)
    intro j _ h
    have hZ : exactScaledNat i j=0 := by
      by_contra hn
      apply h
      rw [List.mem_toFinset,sortedNZ,List.mem_mergeSort,List.mem_filter]
      exact ⟨tailCols_covers i j hn,by simpa using hn⟩
    change exactScaledNat i j * f j.val = 0
    rw [hZ,zero_mul]
  · intro e he
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp he
    have h1 : j.val<4096 := j.isLt.trans (by decide)
    have h2 : 0 < exactScaledNat i j := by
      rw [sortedNZ,List.mem_mergeSort,List.mem_filter] at hj
      exact Nat.pos_iff_ne_zero.mpr (by simpa using hj.2)
    have h3 := exactScaledNat_bound i j
    exact ⟨h1,h2,by omega⟩

theorem tail_det_of_scaled (h : exactScaled.det≠0) : tailOrdered.det≠0 := by
  rw [exactScaled,Matrix.det_mul] at h
  exact left_ne_zero_of_mul h

#print axioms tailCols_covers
#print axioms exactScaledNat_zero
#print axioms tail_det_of_scaled
end
end Bank1
end RectangularH3.External.G29.Small01

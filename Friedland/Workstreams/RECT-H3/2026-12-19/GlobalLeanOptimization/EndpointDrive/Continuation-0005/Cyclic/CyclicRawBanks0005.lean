import CyclicPhysicalRaw2342

namespace RectangularH3.G29OneTarget

noncomputable def nativeRawBanks0005
    (Y : ∀ g : Fin 25, Fin (M g.val) → Fin 47 → ℂ)
    (Z : ∀ g : Fin 25, Fin (M g.val) → Fin 75 → ℂ) : RawYZ2320 → ℂ
  | .inl (p,l) => let j := nativePointRead2342 p; Y j.1 j.2 l
  | .inr (p,k) => let j := nativePointRead2342 p; Z j.1 j.2 k

theorem native_raw_bank_y0005
    (Y : ∀ g : Fin 25, Fin (M g.val) → Fin 47 → ℂ)
    (Z : ∀ g : Fin 25, Fin (M g.val) → Fin 75 → ℂ)
    (g : Fin 25) (j : Fin (M g.val)) (l : Fin 47) :
    nativeRawBanks0005 Y Z (rawYIndex2320 (nativeLabel g j) l) = Y g j l :=
  congrArg (fun s : NativePoint2342 => Y s.1 s.2 l) (native_point_read2342 g j)

theorem native_raw_bank_z0005
    (Y : ∀ g : Fin 25, Fin (M g.val) → Fin 47 → ℂ)
    (Z : ∀ g : Fin 25, Fin (M g.val) → Fin 75 → ℂ)
    (g : Fin 25) (j : Fin (M g.val)) (l : Fin 75) :
    nativeRawBanks0005 Y Z (rawZIndex2320 (nativeLabel g j) l) = Z g j l :=
  congrArg (fun s : NativePoint2342 => Z s.1 s.2 l) (native_point_read2342 g j)

#print axioms native_raw_bank_y0005
#print axioms native_raw_bank_z0005
end RectangularH3.G29OneTarget

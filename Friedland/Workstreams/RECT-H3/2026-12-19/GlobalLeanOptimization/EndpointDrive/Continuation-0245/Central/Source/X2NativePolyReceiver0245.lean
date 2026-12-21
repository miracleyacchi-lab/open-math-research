import X2RawGraph0245
import X2NativeParameterAction0203
import X2NativePivotWitness0203
import X2LiteralNumerators0134

namespace RectangularH3.X2
open MvPolynomial RectangularH3.Contact
noncomputable section
variable {K G I₀ J₀ I J : Type*} [Field K]
variable {B Q T W WP WC : G → Type*}
variable [∀u,Fintype (B u)] [∀u,Fintype (Q u)] [∀u,Fintype (T u)]
variable [Fintype I₀] [Fintype J₀]

abbrev NativeRing0245 (K G I₀ J₀ : Type*) [Field K] (B Q T W WP WC : G → Type*) :=
  Poly0203 (NativeCoord0203 G I₀ J₀ B Q T W WP WC) K

def nativeYPoly0245 (u : G) (l : Site0203 B Q T u) (r : I₀) :
    NativeRing0245 K G I₀ J₀ B Q T W WP WC := X (.y u l r)

def nativeZPoly0245 (u : G) (l : Site0203 B Q T u) (r : J₀) :
    NativeRing0245 K G I₀ J₀ B Q T W WP WC := X (.z u l r)

def nativeJoinedZPoly0245 (g p : G) :
    (Site0203 B Q T g ⊕ Site0203 B Q T p) → J₀ → NativeRing0245 K G I₀ J₀ B Q T W WP WC :=
  Sum.elim (nativeZPoly0245 g) (nativeZPoly0245 p)

def encodeNative0245 (A : X2RawReceiver0134 K G I₀ J₀ B Q T W WP WC) :
    NativeCoord0203 G I₀ J₀ B Q T W WP WC → K
  | .slope u l => (A.donor u).slope l
  | .speed u l => (A.donor u).speed l
  | .y u l r => (A.donor u).y l r
  | .z u l r => (A.donor u).z l r
  | .w u l r => A.w u l r
  | .wp u l r => A.wp u l r
  | .wc u l r => A.wc u l r
  | .anchor u => A.anchor u

omit [Field K] [∀u,Fintype (B u)] [∀u,Fintype (Q u)] [∀u,Fintype (T u)] [Fintype I₀] [Fintype J₀] in
theorem decode_encode_native0245 (A : X2RawReceiver0134 K G I₀ J₀ B Q T W WP WC) :
    decodeNative0203 (encodeNative0245 A)=A := rfl

omit [Fintype I₀] [Fintype J₀] in
theorem native_y_frame_poly0245 (x : NativeCoord0203 G I₀ J₀ B Q T W WP WC→K) (g : G) :
    evalFrame0245 (nativeYPoly0245 g) x=nativeYMarked0203 (decodeNative0203 x) g := by
  simp only [evalFrame0245, nativeYPoly0245, eval_X]
  rfl

omit [Fintype I₀] [Fintype J₀] in
theorem native_z_frame_poly0245 (x : NativeCoord0203 G I₀ J₀ B Q T W WP WC→K) (g p : G) :
    evalFrame0245 (nativeJoinedZPoly0245 g p) x=nativeZUsed0203 (decodeNative0203 x) g p := by
  unfold evalFrame0245 nativeZUsed0203
  congr 1
  funext l r
  cases l <;> simp [nativeJoinedZPoly0245,nativeZPoly0245,decodeNative0203]

def nativeYDen0245 (g : G) (SY : YTopSplit0203 K B Q T g I₀ I) :
    NativeRing0245 K G I₀ J₀ B Q T W WP WC := by
  classical
  exact (rawGraphTop0245 SY (nativeYPoly0245 g)).det

def nativeZDen0245 (g p : G) (SZ : ZTopSplit0203 K B Q T g p J₀ J) :
    NativeRing0245 K G I₀ J₀ B Q T W WP WC := by
  classical
  exact (rawGraphTop0245 SZ (nativeJoinedZPoly0245 g p)).det

/-- Exact same original Y,Z ring and the same markers, with only the
physical two quotient factors scaled by their nonzero determinants. -/
def nativeProjectedPolynomial0245 (g p : G) (SY : YTopSplit0203 K B Q T g I₀ I)
    (SZ : ZTopSplit0203 K B Q T g p J₀ J) :
    X2RawReceiver0134 (NativeRing0245 K G I₀ J₀ B Q T W WP WC) G I J B Q T W WP WC := by
  classical
  exact ⟨fun u => ⟨fun l => X (.slope u l),fun l => X (.speed u l),
    fun l => rawGraphNumerator0245 SY (nativeYPoly0245 g) (nativeYPoly0245 u l),
    fun l => rawGraphNumerator0245 SZ (nativeJoinedZPoly0245 g p) (nativeZPoly0245 u l)⟩,
    fun u w b => X (.w u w b), fun u w b => X (.wp u w b), fun u w b => X (.wc u w b),
    fun u => X (.anchor u)⟩

#print axioms decode_encode_native0245
#print axioms native_y_frame_poly0245
#print axioms native_z_frame_poly0245
end
end RectangularH3.X2

import SplitRaw26

namespace RectangularH3.Split26
open Function
variable {I J K L R S A U B V C : Type*}

def leftXY : XLab R B (C ⊕ S) ↪ XLab (R ⊕ S) (B ⊕ V) C where
  toFun
    | .inl r => .inl (.inl r)
    | .inr (.inl b) => .inr (.inl (.inl b))
    | .inr (.inr (.inl c)) => .inr (.inr c)
    | .inr (.inr (.inr s)) => .inl (.inr s)
  inj' := by
    rintro (r|b|c|s) (r'|b'|c'|s') h <;> simp_all

def rightXY : XLab S V (C ⊕ R) ↪ XLab (R ⊕ S) (B ⊕ V) C where
  toFun
    | .inl s => .inl (.inr s)
    | .inr (.inl v) => .inr (.inl (.inr v))
    | .inr (.inr (.inl c)) => .inr (.inr c)
    | .inr (.inr (.inr r)) => .inl (.inl r)
  inj' := by
    rintro (s|v|c|r) (s'|v'|c'|r') h <;> simp_all

def leftZ : ZLab R A B ↪ ZLab (R ⊕ S) (A ⊕ U) (B ⊕ V) :=
  .sumMap .inl (.sumMap .inl .inl)

def rightZ : ZLab S U V ↪ ZLab (R ⊕ S) (A ⊕ U) (B ⊕ V) :=
  .sumMap .inr (.sumMap .inr .inr)

def injLeft : Par I J K R A B (C ⊕ S) ↪
    Par I J (K ⊕ L) (R ⊕ S) (A ⊕ U) (B ⊕ V) C :=
  .sumMap (.prodMap leftXY (.refl I)) <|
    .sumMap (.prodMap leftXY (.refl J)) (.prodMap leftZ .inl)

def injRight : Par I J L S U V (C ⊕ R) ↪
    Par I J (K ⊕ L) (R ⊕ S) (A ⊕ U) (B ⊕ V) C :=
  .sumMap (.prodMap rightXY (.refl I)) <|
    .sumMap (.prodMap rightXY (.refl J)) (.prodMap rightZ .inr)

def sideZ : ZLab (R ⊕ S) (A ⊕ U) (B ⊕ V) → Bool
  | .inl (.inl _) | .inr (.inl (.inl _)) | .inr (.inr (.inl _)) => false
  | .inl (.inr _) | .inr (.inl (.inr _)) | .inr (.inr (.inr _)) => true

def sideAxis : K ⊕ L → Bool
  | .inl _ => false
  | .inr _ => true

/-- Set to zero coordinates crossing the requested direct sum, while leaving
every active variable untouched. Each child gets its own full parameter
space, though the children share some of the parent's variables. -/
def zeroInactive {F : Type*} [Zero F]
    (p : Par I J (K ⊕ L) (R ⊕ S) (A ⊕ U) (B ⊕ V) C → F) :
    Par I J (K ⊕ L) (R ⊕ S) (A ⊕ U) (B ⊕ V) C → F
  | .inl t => p (.inl t)
  | .inr (.inl t) => p (.inr (.inl t))
  | .inr (.inr (t,k)) => if sideZ t = sideAxis k then p (.inr (.inr (t,k))) else 0

end RectangularH3.Split26

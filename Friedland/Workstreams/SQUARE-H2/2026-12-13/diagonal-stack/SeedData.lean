import Unified

namespace ResearchVerification.Friedland.SquareH2.DiagonalStack.Frozen

open CompleteCoverage SquareWidthAnchors LiteralParameterGlue HeadCoreJointLift Matrix
local instance prime : Fact (Nat.Prime 1009) := ⟨CompactElimination1009.prime1009⟩

structure Profile where
  a : ℕ
  m : ℕ
  q : ℕ
  h : ℕ
  k : ℕ
  copies : ℕ
  seed : ℕ

def table : Array Profile := #[
  ⟨23,26,9,8,6,1,20492175⟩,
  ⟨21,23,8,7,3,1,20472064⟩,
  ⟨23,24,8,8,8,1,20492101⟩,
  ⟨21,26,9,8,11,1,20472175⟩,
  ⟨22,25,8,9,21,1,20482138⟩,
  ⟨18,26,9,8,17,1,20442175⟩,
  ⟨23,23,7,9,21,1,20492064⟩,
  ⟨15,26,10,6,6,1,20412175⟩,
  ⟨20,21,7,7,7,1,20461990⟩,
  ⟨18,21,7,7,11,1,20441990⟩,
  ⟨18,28,10,8,16,1,20442249⟩,
  ⟨17,35,14,7,7,1,20432508⟩,
  ⟨19,23,8,7,8,1,20452064⟩,
  ⟨22,26,9,8,9,1,20482175⟩,
  ⟨20,20,6,8,18,1,20461953⟩,
  ⟨20,34,13,8,9,1,20462471⟩,
  ⟨14,22,8,6,9,1,20402027⟩,
  ⟨12,71,33,5,2,3,20383840⟩,
  ⟨17,18,6,6,6,1,20431879⟩,
  ⟨14,15,5,5,5,1,20401768⟩,
  ⟨12,45,20,5,3,2,20382878⟩,
  ⟨14,17,6,5,4,1,20401842⟩,
  ⟨15,15,5,5,4,1,20411768⟩,
  ⟨15,17,6,5,3,1,20411842⟩,
  ⟨12,46,20,6,9,3,20382915⟩,
  ⟨14,18,6,6,11,1,20401879⟩,
  ⟨14,20,7,6,10,1,20401953⟩,
  ⟨14,21,8,5,3,1,20401990⟩,
  ⟨12,12,4,4,3,1,20381657⟩,
  ⟨14,23,9,5,2,1,20402064⟩,
  ⟨12,14,5,4,2,1,20381731⟩,
  ⟨12,70,32,6,8,4,20383803⟩,
  ⟨14,26,10,6,8,1,20402175⟩,
  ⟨12,33,14,5,4,2,20382434⟩,
  ⟨10,76,36,4,1,4,20364025⟩,
  ⟨12,25,10,5,5,1,20382138⟩,
  ⟨12,26,10,6,11,2,20382175⟩,
  ⟨16,20,7,6,7,1,20421953⟩,
  ⟨10,36,16,4,2,2,20362545⟩,
  ⟨10,77,36,5,6,5,20364062⟩,
  ⟨14,14,4,6,13,1,20401731⟩,
  ⟨10,16,6,4,4,1,20361805⟩,
  ⟨10,37,16,5,7,3,20362582⟩,
  ⟨12,146,70,6,7,8,20386615⟩,
  ⟨14,16,5,6,12,1,20401805⟩,
  ⟨10,24,10,4,3,2,20362101⟩,
  ⟨10,23,9,5,8,2,20362064⟩,
  ⟨12,17,6,5,7,1,20381842⟩,
  ⟨12,34,14,6,10,2,20382471⟩,
  ⟨8,15,6,3,2,1,20341768⟩,
  ⟨10,10,3,4,6,1,20361583⟩,
  ⟨12,145,70,5,1,6,20386578⟩,
  ⟨8,34,15,4,5,3,20342471⟩,
  ⟨10,17,6,5,9,1,20361842⟩,
  ⟨8,16,6,4,6,2,20341805⟩,
  ⟨8,9,3,3,3,1,20341546⟩,
  ⟨8,10,3,4,7,1,20341583⟩,
  ⟨8,33,15,3,1,2,20342434⟩,
  ⟨9,10,3,4,7,1,813517⟩,
  ⟨9,12,4,4,6,1,1059643948⟩,
  ⟨9,18,7,4,5,1,2656999271⟩,
  ⟨9,41,18,5,8,4,2952791758⟩,
  ⟨9,217,106,5,7,18,278787587⟩,
  ⟨11,11,3,5,10,1,3901188279⟩,
  ⟨11,15,5,5,9,1,2510135952⟩,
  ⟨11,17,6,5,8,1,234099899⟩,
  ⟨11,23,9,5,7,2,3066598342⟩,
  ⟨11,31,13,5,6,2,304456387⟩,
  ⟨11,60,27,6,10,4,1459857227⟩,
  ⟨11,144,69,6,9,9,2406309780⟩,
  ⟨13,13,4,5,8,1,92969447⟩,
  ⟨13,15,5,5,7,1,310011160⟩,
  ⟨13,17,6,5,6,1,3938548315⟩,
  ⟨13,18,6,6,12,1,963759869⟩,
  ⟨13,20,7,6,11,1,4080164279⟩,
  ⟨13,24,9,6,10,1,4019607050⟩,
  ⟨13,30,12,6,9,2,3111154075⟩,
  ⟨13,36,15,6,8,2,269819492⟩,
  ⟨13,48,21,6,7,2,1165064832⟩,
  ⟨13,83,38,7,12,5,655993609⟩,
  ⟨13,153,73,7,11,8,901481427⟩,
  ⟨13,781,387,7,10,39,3376074910⟩,
  ⟨9,9,3,3,3,1,718293⟩,
  ⟨9,11,4,3,2,1,2442686954⟩,
  ⟨9,15,6,3,1,1,881023427⟩,
  ⟨9,21,9,3,0,1,50861872⟩,
  ⟨9,28,12,4,4,2,725928513⟩,
  ⟨9,70,33,4,3,5,252336583⟩,
  ⟨11,12,4,4,4,1,4278111142⟩,
  ⟨11,16,6,4,3,1,4205136009⟩,
  ⟨11,20,8,4,2,1,3716245536⟩,
  ⟨11,26,11,4,1,1,2446325403⟩,
  ⟨11,36,16,4,0,2,491418474⟩,
  ⟨11,45,20,5,5,3,1232057405⟩,
  ⟨11,85,40,5,4,5,3516777530⟩,
  ⟨11,441,218,5,3,22,2333789371⟩,
  ⟨13,14,5,4,1,1,2141746960⟩,
  ⟨13,16,6,4,0,1,1238876947⟩,
  ⟨13,19,7,5,5,1,2593962794⟩,
  ⟨13,23,9,5,4,1,137394327⟩,
  ⟨13,27,11,5,3,1,2158318328⟩,
  ⟨13,33,14,5,2,2,3788843805⟩,
  ⟨13,41,18,5,1,2,578705686⟩,
  ⟨13,55,25,5,0,2,691427635⟩,
  ⟨13,66,30,6,6,3,2845732100⟩,
  ⟨13,108,51,6,5,5,2519981323⟩,
  ⟨13,258,126,6,4,11,2602023430⟩]

def atIndex (i : Fin 107) : Profile := table[i.val]?.getD ⟨0,0,0,0,0,0,0⟩

def agrees (i : Fin 107) : Bool :=
  let c := atIndex i
  decide ((c.a,c.m)=literal[i.val]?.getD (0,0) ∧ 2≤c.a ∧ c.m=c.q*2+c.h ∧
    expected c.a c.m=c.q*c.a+c.k ∧ c.k≤c.a ∧ 1≤c.copies ∧ c.copies≤c.q)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem aligned : ∀ i : Fin 107, agrees i=true := by decide +kernel

def state (s : ℕ) : ℕ → ℕ
  | 0 => s
  | n+1 => (1664525*state s n+1013904223)%4294967296

def draw (s j : ℕ) : ℕ := (state s (j+1)/256)%1009

def start (c : Profile) (b r : ℕ) : ℕ :=
  2*c.k*c.h+(b%c.copies*c.a+r)*(c.a+2*(c.h+2))

def long (c : Profile) (side : ℕ) : Point c.q c.a c.k → LA c.h → ℤ
  | .inl (b,r),j => draw c.seed (start c b.val r.val+c.a+side*(c.h+2)+(laCode j).val)
  | .inr _,.inl _ => 0
  | .inr t,.inr j => draw c.seed ((side*c.k+t.val)*c.h+j.val)

def data (c : Profile) : Data ℤ c.a c.q c.h c.k :=
  ⟨fun u i => match u with
    | .inl (b,r) => (draw c.seed (start c b.val r.val+i.val) : ℤ)
    | .inr t => if i.val=t.val then 1 else 0,
    long c 0,long c 1⟩

def coeffs (c : Profile) (b : Fin c.q) (i : Fin c.a) : ℤ :=
  ((1+draw 173 (b.val*c.a+i.val)%1008 : ℕ) : ℤ)

abbrev reduced (c : Profile) := mapData (Int.castRingHom (ZMod 1009)) (data c)

abbrev mult (c : Profile) (b : Fin c.q) (i : Fin c.a) : ZMod 1009 :=
  (coeffs c b i : ZMod 1009)

theorem mult_ne (c : Profile) (b : Fin c.q) (i : Fin c.a) : mult c b i≠0 := by
  unfold mult coeffs
  rw [Int.cast_natCast,ne_eq,ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)

theorem coord (c : Profile) (h : c.k≤c.a) :
    LiteralAdaptedEquations.CoordinateMarks (reduced c) (Fin.castLE h) := by
  intro t i
  change (Int.castRingHom (ZMod 1009)) (if i.val=t.val then 1 else 0) =
    if i=Fin.castLE h t then 1 else 0
  by_cases he : i.val=t.val
  · have hi : i=Fin.castLE h t := Fin.ext he
    rw [if_pos he,if_pos hi,map_one]
  · have hi : i≠Fin.castLE h t := fun hh => he (congrArg Fin.val hh)
    rw [if_neg he,if_neg hi,map_zero]

/-- Only linear algebra on the displayed factors remains here. -/
structure Elimination (c : Profile) where
  n : ℕ
  d : ℕ
  basis : Matrix (Fin (nc c.a c.h)) (Fin n) (ZMod 1009)
  spans : ∀ v, (coreMatrix (reduced c)).mulVec v=0 → ∃ x,basis.mulVec x=v
  weights : Fin c.q → Fin n → ZMod 1009
  compatible : ∀ b x, coreScale (mult c b) (basis.mulVec x)=
    basis.mulVec (fun i => weights b i*x i)
  border : ∀ b z, (localMatrix (reduced c) b).mulVec
    (localVec (0 : Fin (nc c.a c.h) → ZMod 1009) z)=0 → z=0
  S : Fin c.q → Matrix (Fin d) (Fin n) (ZMod 1009)
  rows : ∀ b x z, (localMatrix (reduced c) b).mulVec (localVec (basis.mulVec x) z)=0 →
    (S b).mulVec x=0
  full : ∀ x : Fin n → ZMod 1009, (∀ b,(S b).mulVec (fun i => weights b i*x i)=0) → x=0

def Remaining : Prop := ∀ i : Fin 107, Nonempty (Elimination (atIndex i))

theorem entries (H : Remaining) : Entries := by
  intro i
  have ha := aligned i
  simp only [agrees,decide_eq_true_eq] at ha
  obtain ⟨eq,hs,hm,hr,hk,_⟩ := ha
  rw [← eq]
  obtain ⟨E⟩ := H i
  let c := atIndex i
  refine ⟨hs,c.q,c.h,c.k,hm,hr,data c,coeffs c,?_⟩
  exact ⟨⟨Fin.castLE hk,coord c hk,mult_ne c,E.n,E.d,E.basis,E.spans,
    E.weights,E.compatible,E.border,E.S,E.rows,E.full⟩⟩

theorem exact_of_elimination (H : Remaining) (R : RestrictedHead.RestrictedOvermark) :
    H2AnchorEquivalence.H2Exact :=
  exact_of_geometry (entries H) R

end ResearchVerification.Friedland.SquareH2.DiagonalStack.Frozen

import FourV24PhysicalSide1442

namespace RectangularH3.Four.V24
open Matrix
open scoped BigOperators Matrix
noncomputable section

def lowPlane1442 : Fin 2↪Fin 4:=Fin.castAddEmb 2
def highPlane1442 : Fin 2↪Fin 4:=Fin.natAddEmb 2
def firstGroup1442 (m n:ℕ):Fin m↪Fin (m+n):=Fin.castAddEmb n
def secondGroup1442 (m n:ℕ):Fin n↪Fin (m+n):=Fin.natAddEmb m

def planeLine1442 (E:Fin 2↪Fin 4) (s:ℂ) : Fin 4→ℂ :=
  fun h=>∑i:Fin 2,if E i=h then (if i=0 then 1 else s) else 0

def planeAxis1442 (E:Fin 2↪Fin 4) (i:Fin 2):Fin 4→ℂ:=fun h=>if E i=h then 1 else 0

theorem planeLine_eq1442 (E:Fin 2↪Fin 4) (s:ℂ) (i:Fin 4):
    planeLine1442 E s i=planeAxis1442 E 0 i+s*planeAxis1442 E 1 i := by
  simp only [planeLine1442,planeAxis1442,Fin.sum_univ_two,show (1:Fin 2)≠0 by decide,if_false]
  split_ifs <;> ring

theorem tangent_affine1442 {a b c r:ℕ}
    (x p:Fin r→Fin a→ℂ) (y:Fin r→Fin b→ℂ) (z:Fin r→Fin c→ℂ) (lam:ℂ):
    tangentMatrix (fun j h=>x j h+lam*p j h) y z =
      tangentMatrix x y z+lam•(tangentMatrix (fun j h=>x j h+p j h) y z-tangentMatrix x y z) := by
  ext ⟨h,v,k⟩ ⟨j,i|i|i⟩ <;> simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,tangentMatrix] <;>
    split_ifs <;> ring


def physicalX1520 {m n:ℕ} (t:Fin (m+n)→ℂ) : Fin (m+n)→Fin 4→ℂ :=
  Fin.addCases (fun i=>planeLine1442 lowPlane1442 (t (firstGroup1442 m n i)))
    (fun i=>planeLine1442 highPlane1442 (t (secondGroup1442 m n i)))

def physicalP1520 {m n:ℕ} (t:Fin (m+n)→ℂ) (u u':ℕ) : Fin (m+n)→Fin 4→ℂ :=
  Fin.addCases (fun i h=>t (firstGroup1442 m n i)^u*planeAxis1442 highPlane1442 0 h)
    (fun i h=>t (secondGroup1442 m n i)^u'*planeAxis1442 lowPlane1442 0 h)

def physicalDepOne1520 {m n b c D:ℕ} (t:Fin (m+n)→ℂ) (w:Fin D→Fin m→ℂ)
    (y:Fin (m+n)→Fin b→ℂ) (z:Fin (m+n)→Fin c→ℂ)
    (a:Fin D×Fin m) : ArmIndex 4 b c (m+n)→ℂ :=
  evenDivisorDependency1225 t (Function.extend (firstGroup1442 m n) (w a.1) (fun _=>0)) (planeAxis1442 lowPlane1442 1) y z (firstGroup1442 m n a.2)

def physicalDepTwo1520 {m n b c Q:ℕ} (t:Fin (m+n)→ℂ) (v:Fin Q→Fin n→ℂ)
    (y:Fin (m+n)→Fin b→ℂ) (z:Fin (m+n)→Fin c→ℂ)
    (a:Fin Q×Fin n) : ArmIndex 4 b c (m+n)→ℂ :=
  evenDivisorDependency1225 t (Function.extend (secondGroup1442 m n) (v a.1) (fun _=>0)) (planeAxis1442 highPlane1442 1) y z (secondGroup1442 m n a.2)

def physicalV1520 {m n b c D Q:ℕ} (t:Fin (m+n)→ℂ) (w:Fin D→Fin m→ℂ) (v:Fin Q→Fin n→ℂ)
    (y:Fin (m+n)→Fin b→ℂ) (z:Fin (m+n)→Fin c→ℂ) :
    Matrix (ArmIndex 4 b c (m+n)) ((Fin D×Fin m)⊕(Fin Q×Fin n)) ℂ :=
  fun a j=>Sum.elim (fun j=>physicalDepOne1520 t w y z j a) (fun j=>physicalDepTwo1520 t v y z j a) j

theorem physicalX_readOne1520 {m n:ℕ} (t:Fin (m+n)→ℂ) (i:Fin m) (h:Fin 4):
    physicalX1520 (m:=m) (n:=n) t (firstGroup1442 m n i) h =
      planeAxis1442 lowPlane1442 0 h+t (firstGroup1442 m n i)*planeAxis1442 lowPlane1442 1 h := by
  rw [show firstGroup1442 m n i=Fin.castAdd n i from rfl]
  simp only [physicalX1520,Fin.addCases_left]
  exact planeLine_eq1442 lowPlane1442 _ _

theorem physicalX_readTwo1520 {m n:ℕ} (t:Fin (m+n)→ℂ) (i:Fin n) (h:Fin 4):
    physicalX1520 (m:=m) (n:=n) t (secondGroup1442 m n i) h =
      planeAxis1442 highPlane1442 0 h+t (secondGroup1442 m n i)*planeAxis1442 highPlane1442 1 h := by
  rw [show secondGroup1442 m n i=Fin.natAdd m i from rfl]
  simp only [physicalX1520,Fin.addCases_right]
  exact planeLine_eq1442 highPlane1442 _ _

theorem physicalP_readOne1520 {m n:ℕ} (t:Fin (m+n)→ℂ) (u u':ℕ) (i:Fin m) (h:Fin 4):
    physicalP1520 (m:=m) (n:=n) t u u' (firstGroup1442 m n i) h =
      t (firstGroup1442 m n i)^u*(if highPlane1442 0=h then 1 else 0) := by
  rw [show firstGroup1442 m n i=Fin.castAdd n i from rfl]
  simp only [physicalP1520,Fin.addCases_left,planeAxis1442]
  rfl

theorem physicalP_readTwo1520 {m n:ℕ} (t:Fin (m+n)→ℂ) (u u':ℕ) (i:Fin n) (h:Fin 4):
    physicalP1520 (m:=m) (n:=n) t u u' (secondGroup1442 m n i) h =
      t (secondGroup1442 m n i)^u'*(if lowPlane1442 0=h then 1 else 0) := by
  rw [show secondGroup1442 m n i=Fin.natAdd m i from rfl]
  simp only [physicalP1520,Fin.addCases_right,planeAxis1442]
  rfl

#print axioms planeLine_eq1442
#print axioms tangent_affine1442
#print axioms physicalX_readOne1520
#print axioms physicalX_readTwo1520
#print axioms physicalP_readOne1520
#print axioms physicalP_readTwo1520
end
end RectangularH3.Four.V24

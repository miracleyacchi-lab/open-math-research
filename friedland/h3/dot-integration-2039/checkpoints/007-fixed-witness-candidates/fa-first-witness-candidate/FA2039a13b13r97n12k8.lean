import FABinaryFast
import FlatSweep
import Repeat
open RectangularH3 FACombo FACombo.Binary
namespace FA2039a13b13r97n12k8
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 90000
set_option maxHeartbeats 800000000
set_option linter.style.longLine false

def X (t : Nat) := (0x14048bbb73f20229ab543b05586b63a73a30cd4d88395d57b72546ecaf0902e9813a5353574bdef8c8179e9969511a1c02a1545b9b0d89d9dd70e9db51537ce9ab6610a079c054fd1d97e96e9a10a6e4212a99acba607242c02c8f67de77301bed591892336844902c06f258345e3609e3a5b3813f37458b9f7c7b52deabca6f0dedb40cb3c722670aab096f1e14b2948b1028555d4c0aa0b0687d091b1a >>> (t*13)) % 8192
def Y (t : Nat) := (0x4645544cd0de4fffd84976884985eec8e956a5495514d8696773b732772bf5503c5b0fda72d9f84e97312e82c56bb8f5e35e4a79e49a9664f956d978e5cf853b700291262417d1e986e7cc0750239929a3045f3191f1a2bcebb493316780cc06ceed9c2dc97c2f53c5af0380094119895e47b98e575418de05b9a4fb80096f479f9af6e0c57c2685828f6bf7469bc1affc5a55a1cf67971f72c8f2382ac >>> (t*13)) % 8192
def W (t : Nat) := (0xfab569d7 >>> (t*4)) % 16
def indices : Nat := 0xaeeb8ae6b7ad6b4acdebacab6ac2adac6afab2abaa6a8aaaa57aaa4a9ea6a8aa0a8e9ca7e9ea6e98a75e9a5e99a6a96a5694a4e91a428fa368c79e5f9b28b8d9e68b1e4795e2781e3785df779d5771db775d6761d960dd475dd374982605804dd7e5f17d5fd7a5e57b5e1775d9755cd6e5c1745c9715bd6c5b56a5a56b5a12c59967589655916357d615715d5796056d58515565695955d5455553549405454b4f92953d435354e5413053147525244e9234a9484e53d511464d5414994a4c9334b92d5093c4fd3b4d9314d1384bd2b4a12749689a3a88a1e85a128aa0e7ba0a81a01d19fa7c9fe7a9da779f66a9a2759ae6773a659a6709e663992669865e97262969cf9765996e5893e4195e458e22b84a1c735c9731cb729c670dc8709c571dc1701be6fdba6f1226f5bb6e5b84852047cd64751b4711e465184691745915451124350f44d114410e42d0c425084290732d054190141103408fe400fb3f0fd3fcfa3dce43d4f93e0f63ccf43c8f137cf03a8dd320ee388ec3b4ef33ceb398e830cd9308c939cd8370e3394d4380c53a4d1348cd330e136cde368d5340d335cce328c7318c49d2739be729c66e9564e951b695a529364c946499424b91e4a922466ce3e90a448ce408f63f8f23a8ee358d1b58c6378ca308be2e8a62680a2a8960d6d1b17e2276ca1d6c1ac6b5a76bdae6a9a868dab699a4685a53059f681a2678c02fcbe1d4bc2e8bb2f4b82dcb92d8b52d0b32c4ac2b8b22c0af2b4aa2aca829ca92986a290a5280a3288a12749f2689b2709e2649620c94260972549224c912407e23c891f0672348122c8c2386e2288521c621e0611a0861dc7b208841cc7f190881c0711b06b2007a1f4791d06f1c8761b4691986518e218b6228921a8822387e0586e16676188661585e1484e0c83e04806108299c82e088020e825ff81e067f9fb7e9fc66df97d5fd7d9f77c9f17d1ef7c1ec65d987b9ed6559963596649946459363d8e6318a625866206062d876158417c5e1741416c591685c15c5616055150531485012c4d1444f1384c1244a11c4612045024431103f108411003c0f8390e83b0f4380d4220cc370d8340c4320c02f0742e0a01b0182c0802a0ac2d03429090260041700007094160682108c120780309c0f0400b0281f0641c06013038110540c0200501002

def fastEq := fa_fastEq 13 13 97 4 8 X Y W
theorem eq_fastEq (z : ℕ) : fastEq z = equations 13 13 97 4 8 X Y W z :=
  fa_eq_fastEq (by decide) (by decide) (by decide) X Y W z

abbrev Family := Fin 4 → Mat 13 13 2
def original := equations 13 13 97 4 8 X Y W
def Satisfies (f : Family) : Prop := ∀ z, dot f (original z)=0
def Consequence (v : Nat) : Prop := ∀ f : Family, Satisfies f → dot f v=0

theorem combine (x y : Nat) (u : Consequence x) (v : Consequence y) :
    Consequence (Nat.xor x y) := by
  intro f h
  change dot f (x ^^^ y)=0
  rw [dot_xor,u f h,v f h,zero_add]

theorem fromInput (z : Nat) : Consequence (original z) := fun _ h => h z

def Block (i j : Nat) : Prop := ∀ f : Family, Satisfies f → Below f j → Below f i

theorem singleton (i x : Nat) (u : Consequence x)
    (e : Nat.land x (Nat.sub (Nat.shiftLeft 1 (Nat.add i 1)) 1) = Nat.shiftLeft 1 i) :
    Block i (Nat.add i 1) := by
  intro f h
  apply pivotRow (u f h)
  change x &&& ((1 <<< (i+1))-1) = 1 <<< i at e
  simpa only [Nat.shiftLeft_eq,one_mul] using e

theorem join (i j k : Nat) (l : Block i j) (r : Block j k) : Block i k :=
  fun f h x => l f h (r f h x)

theorem part (p : Block 0 676) : Part 13 13 97 12 8 := by
  apply binaryPart (q:=4) (k:=8) (by decide) (by decide) (by decide) X Y W
  intro f h t
  have base : Below f 676 := by
    intro u j i e
    omega
  funext j i
  exact p f h base t j i (Nat.zero_le _)

open Lean

structure Node where
  x : Expr
  proof : Expr
deriving Inhabited

def nodeOf (i row : Nat) : Node :=
  ⟨mkRawNatLit row, mkConst (.num `FA2039a13b13r97n12k8.piv i)⟩

def merge (l r : Node) : Node :=
  ⟨mkApp2 (mkConst ``Nat.xor) l.x r.x,
    mkApp4 (mkConst ``combine) l.x r.x l.proof r.proof⟩

def reduceTree (xs : Array Node) (lo len : Nat) : Node :=
  if len ≤ 1 then xs[lo]! else
    merge (reduceTree xs lo (len/2)) (reduceTree xs (lo+len/2) (len-len/2))
termination_by len
decreasing_by all_goals omega

def saveProof (name : Name) (type proof : Expr) : CoreM Unit :=
  if Lean.debug.skipKernelTC.get (← getOptions) then
    throwError "Kernel type checking must be enabled"
  addDecl (.thmDecl {name,levelParams:=[],type,value:=proof})

def oneStep (i row : Nat) : Expr :=
  let v := nodeOf i row
  let a := mkRawNatLit i
  let b := mkRawNatLit (1 <<< i)
  let e := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) b
  mkApp4 (mkConst ``singleton) a v.x v.proof e

def steps (rows : Array Nat) (lo len : Nat) : Expr :=
  if len ≤ 1 then oneStep lo rows[lo]! else
    let t := len/2
    mkApp5 (mkConst ``join) (mkRawNatLit lo) (mkRawNatLit (lo+t)) (mkRawNatLit (lo+len))
      (steps rows lo t) (steps rows (lo+t) (len-t))
termination_by len
decreasing_by all_goals omega

theorem fastInput (z : Nat) : Consequence (fastEq z) := by
  rw [eq_fastEq]
  exact fromInput z

def emit (lo stop : Nat) (title : Name) : CoreM Unit := do
  let mut rows : Array Nat := #[]
  let env ← getEnv
  for j in [:lo] do
    let nm := Name.num `FA2039a13b13r97n12k8.piv j
    let some c := env.find? nm | throwError "Missing pivot {j}"
    let some n := c.type.appArg!.rawNatLit? | throwError "Malformed pivot {j}"
    rows := rows.push n
  let mut cnt : Nat := 0
  for j in [lo:stop] do
    let z := (indices >>> (j*10)) % 1024
    let mut r := fastEq z
    let mut part : Nat := 0
    let mut terms : Array Node := #[⟨mkApp (mkConst ``fastEq) (mkRawNatLit z),
       mkApp (mkConst ``fastInput) (mkRawNatLit z)⟩]
    for _ in [:j+1] do
      if r == 0 then throwError "Dependent row {j}"
      let low := (r ^^^ (r-1)).log2
      if low >= j then
        unless low == j do throwError "Unexpected leading coordinate {low}"
        break
      let v := rows[low]!
      terms := terms.push (nodeOf low v)
      r := r ^^^ v
      cnt := cnt+1
      if terms.size == 80 then
        let u := reduceTree terms 0 terms.size
        let nm := Name.num (.num `FA2039a13b13r97n12k8.cross j) part
        saveProof nm (mkApp (mkConst ``Consequence) (mkRawNatLit r)) u.proof
        terms := #[⟨mkRawNatLit r,mkConst nm⟩]
        part := part+1
    let got := reduceTree terms 0 terms.size
    saveProof (.num `FA2039a13b13r97n12k8.piv j) (mkApp (mkConst ``Consequence) (mkRawNatLit r)) got.proof
    rows := rows.push r
  saveProof title (mkApp2 (mkConst ``Block) (mkRawNatLit lo) (mkRawNatLit stop))
     (steps rows lo (stop-lo))
  logInfo m!"Verified rows [{lo}, {stop}), {cnt} binary additions"

end FA2039a13b13r97n12k8

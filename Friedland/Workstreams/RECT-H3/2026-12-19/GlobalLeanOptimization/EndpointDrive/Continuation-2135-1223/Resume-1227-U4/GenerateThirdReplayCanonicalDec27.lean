module
import Lean.Replay
import Lean.Util.FoldConsts
open Lean Lean.Meta
def stopU4 {α:Type} (s:String):IO α := throw (IO.userError s)
def ppName (n:String):Name := ("RectangularH3.PaperPencil."++n).toName
def extName (n:String):Name := ("RectangularH3.V24Third."++n).toName
/-- Exactly the original Proof38 expression transformation, on the fixed original
kernel values already present in the canonical parent.  The transformed declarations
are kernel replayed with doCheck, preserving the type and complete proof term. -/
public unsafe def main(args:List String):IO Unit:=do
  let [parents,out,file] := args | stopU4 "parents outputModule file"
  initSearchPath (←findSysroot)
  let some rp ← IO.getEnv "H3_VERIFIED_REAL_PROVIDERS" | stopU4 "missing real providers"
  Lean.searchPathRef.set ((rp.splitOn ":").map System.FilePath.mk)
  let imports : Array Import := ((←IO.FS.readFile parents).splitOn "\n" |>.filter (!·.isEmpty) |>.map (fun n=>({module:=n.toName}:Import))).toArray
  let orig←importModules imports {} 0 (loadExts:=false)
  let full := (ppName "wide_quad_all_true_dimensions_each_polynomial_on_original_radial_arms1225")
  let frame := (ppName "wide_quad_unbounded_original_mark_count_supplies_one_physical_frame1504")
  let plus := (ppName "wide_u6_true_plus_one_matrix_at_every_chosen_output1234")
  let mut map : List (Name × Name) :=
    [((ppName "wide812_plus_one_all_true_totals1100"),(extName "activeCost")),
     ((ppName "wide812_true_rounded_owner_labels1104"),(extName "labels")),
     (Name.str plus "_proof_1_4",(extName "basepos")),
     (Name.str frame "_proof_1_1",(extName "bigger")),
     (Name.str frame "_proof_1_2",(extName "ordered")),
     (Name.str full "_proof_1_2",(extName "minrank"))]
  let mut stock : Std.HashMap Name ConstantInfo := {}
  let mut order : Array Name := #[]
  for (n,newname) in [((ppName "wide812_original_balanced_all1122"),"balanced"),
      ((ppName "wide812_exact_plus_one_physical_tests1108"),"phys"),
      ((ppName "wide_u6_genuine_one_F_all_exterior_owners1232"),"exterior"),
      ((ppName "wide_u6_true_active_matrix_at_every_chosen_output1244"),"active"),
      ((ppName "wide_u6_exact_plus_one_kernel1219"),"kp"),(plus,"plusOne"),
      (frame,"frame"),(full,"allTests")] do
    let some (.thmInfo ci) := orig.find? n | stopU4 s!"missing theorem {n}"
    let target := Name.str (extName "Upper") newname
    let tr := fun (e : Expr) => e.replace fun node => do
      if let .const z lv := node then
        let u ← map.lookup z
        return .const u lv
      if node.isAppOfArity ("HMul.hMul".toName) 6 then
        let y := node.getArg! 4
        if y.isAppOfArity ("OfNat.ofNat".toName) 3 && (y.getArg! 1).rawNatLit? == some 100 then
          return mkApp2 node.appFn!.appFn! (mkNatLit 8) node.appArg!
      guard (node.isAppOfArity ("LE.le".toName) 4)
      let lhs := node.getArg! 2
      guard (lhs.isAppOfArity ("HMul.hMul".toName) 6)
      let num := lhs.getArg! 4
      guard (num.isAppOfArity ("OfNat.ofNat".toName) 3)
      let some x := (num.getArg! 1).rawNatLit? | none
      if x==4 then
        return mkApp2 node.appFn!.appFn! (mkApp (mkConst (extName "threshold")) lhs.appArg!) node.appArg!
      if x==100 then
        return mkApp2 node.appFn!.appFn! (mkApp2 lhs.appFn!.appFn! (mkNatLit 8) lhs.appArg!) node.appArg!
      none
    let newt : ConstantInfo:=.thmInfo {name:=target,levelParams:=ci.levelParams,type:=tr ci.type,value:=tr ci.value}
    stock:=stock.insert target newt;order:=order.push target
    IO.println s!"NATIVE ORIGINAL {n} -> {target}"
    map := (n,target)::map

  let newenv←Lean.Environment.replay stock (orig.setMainModule out.toName)
  let mut cs:Array ConstantInfo:=#[]
  for n in order do
    let some got:=newenv.toKernelEnv.find? n|stopU4 s!"missing replayed theorem {n}"
    let some expected:=stock[n]?|stopU4 s!"missing planned theorem {n}"
    unless got.type == expected.type && got.value? (allowOpaque:=true) == expected.value? (allowOpaque:=true) do stopU4 s!"type/value mismatch {n}"
    cs:=cs.push got
  let md:ModuleData:={isModule:=false,imports:=imports,constNames:=cs.map (·.name),constants:=cs,extraConstNames:=#[],entries:=#[]}
  saveModuleData ⟨file⟩ out.toName md
  IO.println s!"PROOF38_ORIGINAL_TERM_REPLAY_DO_CHECK_TRUE {cs.size}"

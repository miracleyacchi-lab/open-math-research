import Lean.Environment
import Lean.Data.Json
open Lean
partial def ast : Expr → Json
| .bvar n => Json.arr #[toJson "b",toJson n]
| .const n _ => Json.arr #[toJson "c",toJson (toString n)]
| e@(.app ..) => Json.arr (#[toJson "a", ast e.getAppFn] ++ e.getAppArgs.map ast)
| .lam n t v _ => Json.arr #[toJson "l",toJson n.toString,ast t,ast v]
| .forallE n t v _ => Json.arr #[toJson "f",toJson n.toString,ast t,ast v]
| .letE n t v b _ => Json.arr #[toJson "e",toJson n.toString,ast t,ast v,ast b]
| .lit (.natVal n) => Json.arr #[toJson "n",toJson (toString n)]
| .lit (.strVal s) => Json.arr #[toJson "s",toJson s]
| .mdata _ e => ast e
| .proj n i e => Json.arr #[toJson "p",toJson n.toString,toJson i,ast e]
| _ => Json.arr #[toJson "unknown"]
public unsafe def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "need exact olean")
  let (md, reg) ← readModuleData ⟨file⟩
  let _keep := [reg]
  for ci in md.constants do
    let name := ci.name.toString
    if name.startsWith "RectangularH3." || name.startsWith "H3Flow66." then
      match ci with
      | .defnInfo d => IO.println (Json.arr #[toJson name,ast d.value]).compress
      | _ => pure ()

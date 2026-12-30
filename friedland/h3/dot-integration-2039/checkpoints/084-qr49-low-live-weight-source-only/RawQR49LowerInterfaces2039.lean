import Lean.Environment
open Lean
def main (args : List String) : IO Unit := do
  for p in args do
    let (m,_r) ← readModuleData ⟨p⟩
    for ci in m.constants do
      let n:=ci.name.toString
      if ["paper_actual_layer_49_p60","paper_original_sharp49_from_true_direct_H",
        "paper_actual_width_original_mixed_and_sharp49_together",
        "paper_native_nondying_Hj_for_arbitrary_owner_family",
        "paper_raw_owner_sum_physical_p60","paper_true_all_selected_Hj_open_p60",
        "paper724_all_original_live_Hj_at_every_record_on_the_genuine_two_h_peak1728"].any (fun t=>n.endsWith ("."++t)) then
        IO.println s!"DECL {n} from {p}\nTYPE {ci.type}"

import PivotAATest
import PivotAA98001
import PivotAA98Side
namespace RectangularH3.SmallW.Raw.Pivot
open Layout
set_option Elab.async false
set_option maxHeartbeats 5400000
set_option maxRecDepth 130000

theorem all : Checks:=by
  intro q h
  have x:(queries model).filter (fun k=>decide (k∉queries plain))=[
    ⟨5,6,0,(8,18),(8,18),true,true,true⟩,
    ⟨5,6,0,(8,18),(1,1),true,false,false⟩,
    ⟨5,6,0,(1,1),(8,18),false,true,false⟩,
    ⟨5,6,0,(8,18),(3,5),true,false,false⟩,
    ⟨5,6,0,(3,5),(8,18),false,true,false⟩,
    ⟨5,6,0,(8,18),(2,3),true,false,false⟩,
    ⟨5,6,0,(2,3),(8,18),false,true,false⟩]:=by decide +kernel
  by_cases old:q∈queries plain
  · exact verified56 _ old
  have hit:q∈(queries model).filter (fun k=>decide (k∉queries plain)):=List.mem_filter.mpr ⟨h,decide_eq_true old⟩
  rw [x] at hit
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Cert.answerM98001
  · exact Cert.V98010.answerM98010
  · exact Cert.V98100.answerM98100
  · exact Cert.V98020.answerM98020
  · exact Cert.V98200.answerM98200
  · exact Cert.V98030.answerM98030
  · exact Cert.V98300.answerM98300
#print axioms all
end RectangularH3.SmallW.Raw.Pivot

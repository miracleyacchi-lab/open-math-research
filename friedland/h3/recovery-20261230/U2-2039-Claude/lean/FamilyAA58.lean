import ZeroZCount
import Table1250
import ProofM03120
import ProofM03130
import ProofM03020
import ProofM03221
import ProofM03220
import ProofM03230
import ProofM03030
import ProofM03331
import ProofM03320
import ProofM03330
namespace RectangularH3.SmallW.Raw
open Layout Cert
set_option Elab.async false
set_option maxHeartbeats 60000000
set_option maxRecDepth 65000
private def req58 (q:Query):Bool:=
  decide (q.a=5 ∧ q.k=8 ∧ q.dst.2≠lt q)
private theorem keys58 : (tests p1).filter req58=[
  ⟨5,8,0,(1,1),(5,7),false,false,false⟩,
  ⟨5,8,0,(1,1),(3,4),false,false,false⟩,
  ⟨5,8,0,(8,11),(5,7),true,false,false⟩,
  ⟨5,8,0,(5,7),(5,7),false,false,true⟩,
  ⟨5,8,0,(5,7),(5,7),false,false,false⟩,
  ⟨5,8,0,(5,7),(3,4),false,false,false⟩,
  ⟨5,8,0,(8,11),(3,4),true,false,false⟩,
  ⟨5,8,0,(3,4),(3,4),false,false,true⟩,
  ⟨5,8,0,(3,4),(5,7),false,false,false⟩,
  ⟨5,8,0,(3,4),(3,4),false,false,false⟩]:=by decide +kernel

theorem fam58 : Family 5 8:=by
  intro q h a k
  apply ZeroZ.reduce h
  intro ne
  have hq:q∈(tests p1).filter req58:=List.mem_filter.mpr ⟨h,decide_eq_true ⟨a,k,ne⟩⟩
  rw [keys58] at hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact answerM03120
  · exact answerM03130
  · exact answerM03020
  · exact answerM03221
  · exact answerM03220
  · exact answerM03230
  · exact answerM03030
  · exact answerM03331
  · exact answerM03320
  · exact answerM03330
#print axioms fam58
end RectangularH3.SmallW.Raw

import FA2039a13b13r97n12k8S150
namespace FA2039a13b13r97n12k8
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1500000000
set_option maxRecDepth 90000
run_cmd Lean.Elab.Command.liftCoreM (emit 300 450 `FA2039a13b13r97n12k8.block300)
#check block300
end FA2039a13b13r97n12k8

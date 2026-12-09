# Reproduction and audit
Run `OPENBLAS_NUM_THREADS=1 python -u check_shift.py`, `python arithmetic.py`, `python upper_tail.py`. Logs are the exact completed output; a streaming invocation failed before execution, ordinary run passed. NumPy 2.3.5, Numba 0.65.1. No rank-dependent retries. All analytical theorems independent of finite experiments. scan.py includes additional exploratory reflection bounds; arithmetic.py compares ONLY the previous independent/coupled gates and conic case against the new two-shift theorem. No claims about those exploratory bounds. No Lean or official submission. Local executed Git blob IDs:
check_shift.py a51d2ec91ae24b5eb2a8e288d85b3500dd8b98ff
scan.py e6938ef1680968222bb82cff36cc5138dc69ca14
shift.py 1207eb4eaea2dcedd2a5237b43079f7b9dfda682
upper_tail.py f01757221e67992c5531cd07458fcd252c0be1ea
arithmetic.py a3ff0341523dac8916463a61f42290cba472a6dd
shift.log d1482264728e0a3559bf7bb91b4c692fe4782dcd
upper_tail.log bf62b1acf11153cacabfca3e220cf94060bebc3f
arithmetic.log 721fafe8b14696a02c44785fa11af2df532db516

# Exact replay

```sh
node check-boundary.js
python3 peel-plan.py | node peel-local.js
python3 check-arithmetic.py
sha256sum -c SHA256SUMS
```

Boundary entries with structured=true use exactly the prescribed groups and only the final radial arm; structured=false are the two explicitly exempt full tangent checks. The peeled test uses actual first and second factors and the quotient dual equations of both kinds of receivers in the (20,72,131) allocation; it does not claim to run the entire ambient 188,640-dimensional Jacobian. The arithmetic script checks rational constants and integer substitutions, not tensor ranks. The proofs cover the stated infinite classes.

```text
{"a":5,"b":5,"c":8,"r":13,"structured":false,"seed":1,"rank":200,"prime":1009}
{"a":7,"b":7,"c":12,"r":25,"structured":false,"seed":1,"rank":588,"prime":1009}
{"a":5,"b":7,"c":10,"r":18,"structured":true,"seed":1,"rank":350,"prime":1009}
{"a":7,"b":9,"c":14,"r":32,"structured":true,"seed":1,"rank":882,"prime":1009}
{"a":9,"b":9,"c":16,"r":41,"structured":true,"seed":1,"rank":1296,"prime":1009}
{"a":9,"b":11,"c":18,"r":50,"structured":true,"seed":1,"rank":1782,"prime":1009}
{"a":11,"b":15,"c":24,"r":83,"structured":true,"seed":2,"rank":3960,"prime":1009}
{"a":20,"b":72,"c":131,"r":854,"target":0,"negativeDonors":2,"ordinaryCrossRows":48,"rank":1758,"rows":1848,"modulus":1009}
{"a":20,"b":72,"c":131,"r":854,"target":3,"negativeDonors":1,"ordinaryCrossRows":62,"rank":1172,"rows":1232,"modulus":1009}
14 exact band bounds and 201 integer family substitutions passed.
```

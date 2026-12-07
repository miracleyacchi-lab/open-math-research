# Executed verification and reproducibility
2026-12-07. Python 3.13.5, NumPy 2.3.5, exact modular integer operations. Run in this directory:
    python -u quota.py
    OPENBLAS_NUM_THREADS=1 python -u shared_actual.py
    g++ -O3 -std=c++17 literal.cpp -o /tmp/friedland_literal_component
    /tmp/friedland_literal_component literal_s4_1009.txt
    /tmp/friedland_literal_component literal_s4_1013.txt
The Python script regenerates the two factor files. Expected SHA256:
567880fdfffceac1cef01dc5c972db7d5d77acb9efcc35c73f4ba6923d3df0e9 literal_s4_1009.txt
5af5f8d50030a2cb7336c473ea1d1e90253ade24473c94750139b8d8fa514149 literal_s4_1013.txt
Exact executed source and log SHA256:
b0ff3d2154c9ffc707ade296ead72bf2f28b18aaad611827cc7a351b63a43fdd quota.py
6fff3cc39b44f0fda5fec63dd9e32be5227052580dd2ce5f2d29c4e7457138e8 shared_actual.py
71dad17ef968dbd5164bf199731e2c6f0994d7b682bf47d748d313173998d7f8 literal.cpp
cf0b10cf705ccc9759f978a814f9bb69a42e3436657e371c7df6085583e83800 quota.log
a33cc766ae44c3a00bf5ae3fcb0c446d1b7269522725e20155a5ac3e9b64fa75 shared_actual.log
e78a01511cbcb1536b2aa41c4d9fa6b06799cf368c4513bb4176bdb14a1842ea literal.log
f0447651d840c0fe31b2e865ac45bd3be0c02eeddf08af9f7b6a5a0a373f798d DisjointComponentArithmetic.lean (active ResearchVerification/Friedland module)
Full local proof SHA256 18695043ab591257a63b6f948c49b912f07826933894a2a0f289755c8b6df40b; repository proof is condensed.
Prior run 47784325283 failed because of two unnecessarySeqFocus warnings promoted by --wfail. Both arithmetic declarations printed permitted axioms; whole kernel audit did not run. Replaced the two unnecessary <;> combinators by sequential semicolons at 4058f930e7ff284bc1c82a94f15041a28e2e3aee; subsequent 47793241239 failed at missing active root import for already existing Erdos1052.AnchorDivisorRigidityArithmetic. Added that root import and own new module together at 628c1e4f4d1abab74cb078312a4221063f4d467a, preserved all existing imports. Run 47794987891 in progress at check; new arithmetic build/kernel/axiom audit not yet confirmed. Local lean/lake absent. No claim of formal geometric validation or official checker acceptance.

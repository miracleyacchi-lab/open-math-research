# Executed evidence
Prior exact CI47999675517 job147253464297 success, including pin/build/kernel/axiom gates. New CI not yet verified. Local Lean/lake absent. Pinned toolchain and dependency versions unchanged.

Reproduce budget: python reproduce_budget.py (executed output: det=378, scaled inverse exact; 375/375 bounded arithmetic cases passed). Local archive FRIEDLAND_EXCHANGE_PENCIL_20261208.zip includes complete additional executed source and raw logs; remote proof is condensed. No numerical rank estimates: C++ integer modular Gaussian elimination, and independent exact integer-valued BLAS block updates with n(p-1)^2<2^53; compared exact RREF entries against C++ in 10 matrices per run. Large direct rank run timed out before first output; not counted, replaced with exact compressed null-space verification.

GF1009 and GF1013 each 12 actual formats (3,3),(3,4),(3,5),(4,5),(5,6),(5,7),(7,8),(7,9),(9,10),(9,12),(11,12),(11,13), 20 nonexceptional first-normalized full and four known odd 3-slice deficiencies; untransformed tangent and compressed pencil ranks agree at t=1 (and t=3 for m≤8). Two common GL gauge controls show no gain. 32 actual local 2/3-block constructions both symmetric full and alternating injective. 8 initial and 2 large firstjet checks. Exact null identity and projective gauge checks:
p=1009 fmt=5x6x6 r=12 left=(15, 75) right=(120, 15) jet=(15, 15) integer_Cpp_rank=15 frame_fixed=7 active_max=5 same_J=PASS
p=1009 fmt=11x12x12 r=48 left=(198, 726) right=(1056, 198) jet=(198, 198) integer_Cpp_rank=198 frame_fixed=13 active_max=35 same_J=PASS
p=1009 fmt=15x16x16 r=86 left=(510, 1800) right=(2580, 540) jet=(510, 540) integer_Cpp_rank=510 frame_fixed=17 active_max=69 same_J=PASS
p=1013 fmt=5x6x6 r=12 left=(15, 75) right=(120, 15) jet=(15, 15) integer_Cpp_rank=15 frame_fixed=7 active_max=5 same_J=PASS
p=1013 fmt=11x12x12 r=48 left=(198, 726) right=(1056, 198) jet=(198, 198) integer_Cpp_rank=198 frame_fixed=13 active_max=35 same_J=PASS
p=1013 fmt=15x16x16 r=86 left=(510, 1800) right=(2580, 540) jet=(510, 540) integer_Cpp_rank=510 frame_fixed=17 active_max=69 same_J=PASS

Actual integer factor recipe: NumPy default_rng(612081) X integers(0,1009,(r,a)), W integers(0,1009,(r,m)) with W[:,0]=1, U integers(0,1009,(r,m)) with U[:,0]=0. Use coordinate complements excluding coordinate0. Form S0,S2,B,C,K0 by PROOF.md formulas. Find N=right null basis of S0,L=left null basis of K0, verify S0 N=0,L K0=0 and rank(L C N)=δ. Same integer data at both primes. Local source SHA256:
9182153f4f1ed90af98cea297f69b5c3a0094488657e5a39ace439510ebe03df certificate.py
cc757c4d12eecec2d213fa6a8b81a06b77adf02c47de87d9105fabd5cc00e6df firstjet.py
d0505ebab706275ca67bbfef8c3e4b65b7df8eebd1fc02f9e8963e3f4325348b local_blocks.py
fba63330b154b65d324916a8420fd81b0bd8f74f1cc8e1036ff1ae26d1ab41f5 verify.py
4e05b922a0302b4d966a5416bf059e566eb51e9a78133cb36107ed5f9bf2af09 elim.cpp
b4088646c2c2acc7b3694faed49c04f267fb6ddf651e4184f6eaafe9d081b0d3 ExchangePencil.lean
20f0061d35578bb5a15201f7058a083a14b6d6a2306085dee6138d55b969df15 reproduce_budget.py
dfe2ef369e0e49b0bdeea7b2ea3ab8d0fbe79d1ed2ac011fb20316be91f6a833 certificate.log
3378cc1f93dfd79b3239304b789b2b9371b8bbe6117eb226a4ecb859f2afc419 firstjet.log
97e89cd173d384033714596ee6cf986ccf4a908425b82d374119600eaffe35cb firstjet_large.log
dbc3ae329466352fafe3b5b515d61d23da624fb657b6c49ef7817ba03b210253 local_blocks.log
6b445fb90024cf71e956190a5461c07ff60626178d2d2ffb147bc3cf007d10af verify.log

Reproduce full local archive: g++ -O3 -march=native -shared -fPIC elim.cpp -o elim.so; OPENBLAS_NUM_THREADS=1 python -u verify.py; same local_blocks.py; firstjet.py; firstjet.py --large; certificate.py. No original large dense rank success claimed. No full Lean geometry, official checker or old repo writes.

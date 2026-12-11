# Executed exact controls
No extrapolation from these controls is used in the symbolic theorems. All counts below are actual completed runs. Farey splitter enumerated 540056 integer profiles with n,l<=16, m,k<=18 and all interior d>=1; included 337552 bases. Nonbase splits verified dimension decrease, owner capacity and exact additive rank budget. Another 5000 random integer profiles with dimensions up to 2000 passed. Initial assertion used strict-crossing inequality in an aligned case; corrected by making aligned cases explicit bases before the completed run. No rank claim from the failed run.
verify.py: 330 actual top-level supported K profile-prime checks (including base controls) at 1009,1013, zero rank drops; 30 literal original partial tangent comparisons using the same actual factors; maximum owner count 23. Separate 20000 arithmetic family checks for H2/a4 H3.
auxiliary.py: 36 literal auxiliary mixed-arm matrices full rank at the two primes; 20000 arithmetic controls for arbitrary first axis a=5..104 and allowed d and e progressions. No huge global Jacobian built. Proof supplies global witness by common-open gluing.
Exact executed source/log archive friedland_farey_20261212.zip, CRC verified, SHA256 c9e347db0f4f071426f7e6c94ec66ea7507a7469be1bef134c2075523c87536a.
farey.py 0909d3aadc04d4dcdd8e63134b7674e3c2d140be3d1bb415aa6fa197cf0e0c36
farey.log e3fcaae3654562a5e1259918c84df31306ab83947f08333446bb10d28e449c79
verify.py b12a220955c36180c56f987b890120662a170f78ff51a7b2f770c1346db3e91d
verify.log cbf63c2a156c6ff74c88a1487b0e7b343f6c6b0276989bf3e5525252cc8eb083
auxiliary.py 339e9e52def0175b300a8d40ae47b83c364ac9a4b4fb805963069bac0e081aea
auxiliary.log 2a78f469d92adb5077d2121acc06602d9f8b3266d62b4aefc90c0593b1807800
Reproduce via python farey.py; python verify.py; python auxiliary.py with NumPy. Compact arithmetic.py in this package is a transcription of the arithmetic controls, not separately executed after publication. No Lean, official checker or submission; no full local repository guard. New route, metadata target IDs, source text budgets, additive diff and expected-head nonforce update checked.

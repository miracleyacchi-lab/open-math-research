# Wave 16: interval masks and independent shift parameters

Build in modules.txt order after the earlier MidSpareCritical, MidTripleAll
chain and Wave14FamilyRoutes. The same lean 4.33.1 setup as Wave 15 applies.
For p=source full receiver size, d=m−(b−p), choose integers h,t with
h+t≤d<m. At evaluation v take the first d labels other than v. Their
actual indices are k for k<v and k+1 otherwise, so their winning colour
is at min(k,v). The red interval is [h,h+t). It contributes respectively
0, d−h or t as v lies before, within, or beyond it. The other direction
receives the complement in d. The red total is t(d−h)+(m−h−t)t.

MidMaskRows and MidMaskFeed prove the selected rows directly from Allowed.plain.
MidMaskOrder and MidMaskReceiver inject the two support lists into opposite
slot orders. The three weight blocks on each side require only nine overlap
tests, justified against all slots in MidMaskLimit. MidMaskGlue places the
common assignment on the original owner list. No stand-alone integer test
is promoted to tangent rank. The aggregate uses the literal grid theorem
with the quantifiers of the unmodified paper target.

RectangularH3.MidWave16.grid_covered hs h requires h : MidWave16.Covered a b c.
There is no unconditional smallLower claim. The exact arithmetic diagnostic
counts 25,790 reached among 26,430 lower keys and identifies the complement
of 640 in unresolved16. It is not itself a Lean proof of this count.
Of 865 masks, one overlaps a prior PACKETS31 example. 152 more choices
use the already verified three-channel construction. No earlier verified
Lean source changed. Stand-alone checker acceptance is not asserted.

To replay the candidate generation, in a separate scratch copy of this
directory follow the Wave 15 and triple READMEs through plans3, then:

    awk '$4==-1{print $1,$2,$3}' plans3 >unsolved3
    ./three 2 <unsolved3 >plans4
    awk '$4==-1{print $1,$2,$3}' plans4 >unsolved4
    c++ -O3 -std=c++17 -o rot rot.cpp
    ./rot 3 <unsolved4 >plans5
    c++ -O3 -std=c++17 -o mask mask.cpp
    ./mask 2 <unsolved4 >mask2
    python3 keys16.py
    python3 emit_mask.py
    python3 emit_more.py
    python3 combine_mask.py
    python3 diagnostic16.py

For the arithmetic diagnostic, include the earlier scan.py and pack31.in.
Only the supplied Lean files (not any C++/Python results) are needed
to reconstruct the stated conditional implication and concrete certificates.

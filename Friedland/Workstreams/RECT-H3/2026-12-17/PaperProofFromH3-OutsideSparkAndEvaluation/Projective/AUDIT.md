# HIGHER §1: exact support-motion rank and nonfull-support lift

Pinned reference: 53cb39adbdab13938d59043c48fdb7ce2bc1578b,
Friedland/Workstreams/RECT-H3/2026-12-16/five-rows-and-third-width/HIGHER.md
(blob 9890c05652b4bcc9e78cf9b9b0622a3c0901d), §1; CONTACT_FLAG and the
independent CONTACT-identities.ja.md, §2, give the nonfull-support lift.

1. ProjectiveSupportMotion133: assemble dP linearly using a fixed right
   inverse onto the actual word support P. For every true word velocity
   the readout agrees with the already checked genuine-arc descent,
   because it has the exact labelled readout after composing with the
   surjection onto P. Its kernel means exactly that each original
   labelled velocity lies in P.
2. ProjectiveSupportRank133: packing these local velocities is an
   actual linear equivalence from ker dP to the product of the local
   preimages of P. Every such packed word is permissible because each
   actual row of G_Γ is a linear combination of those labelled values.
   In an injective actual frame for K_i, the preimage dimension is
   dim(P∩K_i). Therefore rank dP plus the sum of those dimensions is
   ν+h p. Under the paper's common codimension w and h+c=r this is
   rank dP+c p=ν+r w. The sum formula is stronger than the uniform
   statement and does not assume generic equality of different w_i.
3. ProjectiveNonfullLift133: fixed-Jacobian conormals form the actual dual
   annihilator of the image M. Maximal rank of T=φ interpreted as C→W*,
   and the checked first-coefficient rank identity on each conormal
   line φ+tψ, imply ψ(e)∈P for e∈ker T. Pairing with v∈P^⊥ shows
   v⊗e is annihilated by every actual conormal, hence belongs to M.
   This proof uses double annihilator; it does not choose new marks.
4. ProjectiveNonfullContraction133: given the projected decomposition
   into true contact lifts (hLift), p<c supplies nonzero e∈ker T.
   Contraction in the third factor at a form with value 1 on e
   yields S=P^⊥ and hence Z=P. The declared theorem deliberately does
   not prove hLift. The latter is exactly the missing differentiation
   of the full moving-pair Jacobian plus the radial projection (not
   a fixed-pair support motion).

The earlier conditional coflag dimension g+w=p_Z is available once the
true intersection is established. The projected moving-pair lift
identity, full-support stopped-marker intersection T_i∩S=B_i, flag
motion bound, common record-base/fibre density, and final rank
contradiction remain open in Lean. No H3 parameter branch, GridSpan,
or official checker accepted as a result. No repository writes.

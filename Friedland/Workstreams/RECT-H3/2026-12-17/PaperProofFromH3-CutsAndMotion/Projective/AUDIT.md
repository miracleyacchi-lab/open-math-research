# HIGHER §1: the moving support and its literal contact flag

Pinned source: commit 53cb39adbdab13938d59043c48fdb7ce2bc1578b,
Friedland/Workstreams/RECT-H3/2026-12-16/five-rows-and-third-width/HIGHER.md,
blob 9890c05652b4bcc9e78cf9b9b0622a3c0901d, §1; the fixed-pair arguments
are explained in HIGHER-actual-fibre.ja.md §2. This packet continues
the already checked genuine conormal arc and ν+hp word-space result.

* ProjectivePolynomialMotion132: choose one constant rank compression
  P A(0) Q=1 for the polynomial labelled-word matrix A(t).
  Put B=P A Q, C=A Q and U=adj(B) P. On the one common open,
  im C(t)=im A(t), hence (C U)A=det(B) A as a polynomial matrix.
  Take degree one and apply to x∈ker A(0). The terms containing
  A(0)x vanish and the remaining identity places A'(0)x in im A(0).
  No rational derivative machinery, limit, or independent pivot is used.
* ProjectiveSupportDescent132: uses the actual fixed-pair arc from the
  checked word-velocity criterion, and restricts the support-rank
  maximality to the already maximal Gale-rank chart. Its marked-word
  numerator has coefficient 1 equal to d₁ A₀ plus the true marked
  velocity. The d₁ term annihilates any base relation. Accordingly,
  actual_support_descent132 proves that each admissible g determines a
  unique linear map P_f → W/P_f with exactly its labelled readout.
* ProjectiveActualContact132: defines D_i by evaluation of all literal
  marked forms at the same genuine word and same tangent X_i.
  word_test_iff132 proves D_i u=0 iff all of the same support annihilates
  X_i u. The bordered equation is exactly the radical of the actual
  Hessian restricted to ker D_i (border_radical132). Summing the images
  of these radicals yields a joint contact flag containing the same
  support, at every specialization (actual_arc_le_joint_contact_flag132).
  The local repaired border proof does not import the earlier failed
  ProjectiveContactBorder110 draft.
* ProjectiveContactOnArc132: builds the genuine Γ+tΔ and kernel word
  on one common guard; at precisely these parameters the contact flag
  is built from that word. The separate dimension formula is
  dim(Z∩A^⊥)+w=dim Z if w=dim A−dim(S∩A), where Z=S^⊥.
  This assumes the actual intersection dimension by design; it is not
  a proof of the geometric identity T_i∩S=B_i.

Still open in Lean: rank of the descended P velocity (ν+rw−cp), rank of
the corresponding Z motion, support equality when p<c
and exact contact intersection, joint chart upper bounds and nonzero
guards for those geometric data, common record-base/fibre density,
and the final rank contradiction. The tangent X_i and Hessian linear
reads are inputs. The packet does not claim GridSpan, a closed parameter
branch, or official H3. No repository writes.

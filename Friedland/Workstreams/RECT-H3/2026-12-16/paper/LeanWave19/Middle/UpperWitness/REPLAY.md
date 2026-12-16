# EXCEPTIONAL_COLUMNS §1: literal crossed-center witness

Compile after UpperColumnSchedule on Lean 4.33.1 with Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. One thread and warnings as errors. No matrix elimination or numerical verification needed.

Input: k≤A, 0<k, q_j≤A, sum_j min(q_j,k)≥k², and distinct scalar nodes z_j. Construct the actual coordinate-selection quotient F_j, with each full row list injective in A coordinates, hence F_j surjective. Marked second factors are the simultaneous monomial evaluations z_j^i. For each marked row, the previously certified k different columns give a literal square Vandermonde interpolation. Thus the quotient map of the crossed central cells is injective. The theorem center_detects is uniform in k, A, B, and height profile, over any field with enough distinct nodes; no interval or contact-rank hypothesis is inserted. It is a genuine common-frame witness, not an assertion of terminal tangent spanning for those dimensions.

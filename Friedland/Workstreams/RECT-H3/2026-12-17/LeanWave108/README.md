# Rectangular H3: verified geometric bridges

Base: e6c1d71d1807d9b320075e1ccbbe36fc26d25e5e. The target remains Left to Solve's strict rectangular H3 with integer grid bound 2abc+1 and all marks chosen before the tensor. New files only; older checked sources are unchanged.

## M: actual addition Jacobian and mixed Hessian

[FortyEightConormal/ADDENDUM.md](FortyEightConormal/ADDENDUM.md) gives the precise Lean declarations, dependency hashes and replay. At a point of maximum Jacobian rank, pair the actual infinitesimal dependence with a conormal. For each label t the resulting true pair velocity is in ker D_t and in the radical of H_t restricted to ker D_t. This is a necessary condition for a true relation, not a converse for the global Jacobian. The local block calculation uses the actual addition Jacobian, not an assumed abstract rank. A separate theorem gives a label-invariant polynomial conormal preserving finitely many selected open conditions.

## C: incremental verification

Three new modules: Lean 12.276 s, maximum RSS 2,458,224 KiB; leanchecker replay 7.010 s, maximum RSS 2,134,772 KiB. No axiom beyond propext, Classical.choice, Quot.sound. These figures do not include unchanged dependencies; kernel replay is not the hosted checker.

## O: not yet closed

Projective scaling and equality with the global contact-space construction are not claimed by this packet; neither are the STATIONARY_FOURIER assumptions, remaining FORTYEIGHT dimension exits, or the whole largeFirst field. Full named PaperInputs fields remain 3/13; exact strict H3 is not complete and no submission was made.

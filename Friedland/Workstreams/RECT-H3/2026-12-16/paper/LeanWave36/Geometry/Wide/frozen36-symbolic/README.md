# Exact symbolic witnesses of unbounded reduced denominator

This module depends on WideGeneral36.lean. For A≥3 and Q≥2 let a=A+1,
b=(Q+2)(QA+1), c=(Q+1) QA² and R=(Q+2) QA². ExactRates.arbitrary_rate proves Strict,
R=expected, no positive r<Q+1 has c|rR, and GridSpan a b c R using
simple_excess. The expected rank is integral before rounding (see exact_rank).
This family only witnesses that the unbounded-denominator theorem is not vacuous;
it does not cover all rational rates. See also the adjacent Lean build and axiom log.

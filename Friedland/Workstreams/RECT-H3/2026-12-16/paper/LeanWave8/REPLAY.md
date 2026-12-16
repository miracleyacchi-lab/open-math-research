# Replay

Lean 4.33.1; Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Compile under one thread with the pinned prior imports. Each snapshot
has its own proof order, exact scope and compiler logs.

- Finite/Middle9 includes the exact compact capsule and its arithmetic scope.
- Finite/Exception: run python3 mix_render.py 6-11-43 and verify
  SHA256SUMS. Compile PackedReduced, ReducedSound, FactoredMix and the
  generated MixGF2Data6_11_43. Compile OddException, then OddSecondChecked
  after Checked/Odd and Research/OddLate7. The already checked OddNear
  is in LeanWave5OddNear. The monolithic alternative is not relied on.
- Checked/Packets follows the checked normalized rank, Tangent/Full
  and raw star in LeanWave7 and Research/PacketLate7. The additional
  BandBounds/Band files follow Uniform. These do not need a finite atlas.
- SubmissionWave8 receives the separately verified finite, odd and
  uniform certificates. The remaining universal route is not asserted.

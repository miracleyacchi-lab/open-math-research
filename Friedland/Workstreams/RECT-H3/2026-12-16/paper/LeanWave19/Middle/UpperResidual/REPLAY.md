# EXCEPTIONAL_COLUMNS §3: simultaneous residual vanishing

Compile UpperColumnResidual.lean with Lean 4.33.1 and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474, one thread, warnings as errors. No earlier H3 proof imports.

When ordinary output components have been annihilated, one exceptional output needs no extra rank certificate: the genuine first-factor variation spans that output through a surjective frame and a nonzero marked second coordinate. This kills every private coefficient; after that the central injection kills the residual. For multiple exceptional outputs, joint_private_then_center uses the single private-list test in the quotient by the literal central image, without any assertion that individual output ranks add. Its joint kernel test is still a hypothesis to be certified. This is not a new H3 parameter closure.

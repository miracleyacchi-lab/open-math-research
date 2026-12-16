# Exact modulo arithmetic to local field surjectivity

Compile the pinned Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474 inputs first. PrototypeSolve24 uses arbitrary finite row/slot counts over a commutative semiring and only a matrix right-inverse identity. The individual OrbitField modules use the published exact integer right inverse, show the row index is injective, interpret every entry by casting the verified Nat modular identity into ZMod, then apply the generic theorem.

The (9,63,65) 405-row input is the Wave23 OrbitDirect archive. The (9,85,88) 360-row input is this wave's GF(1123) transplant, because the prior F101 determinant certificate need not contain primitive roots of orders 17 and 11. The matrix retains shared exponents. The primitive roots and primes are checked separately in CyclicRootFacts24.

Replay arithmetic modules in their archive ORDER with a memory cap around 1250 MiB; compile the field interpretation standalone with 1900 MiB. Use the cyclic bridge and MultiBlockGrid24 only afterward. Do not run a large monolithic expanded Jacobian.

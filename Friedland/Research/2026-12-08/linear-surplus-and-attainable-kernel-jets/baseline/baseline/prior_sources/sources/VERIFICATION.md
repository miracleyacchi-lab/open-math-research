# Lean verification

This is a lightweight research verifier, not a replacement for the official Left to Solve checker.

- Lean: `leanprover/lean4:v4.33.1`.
- Formal Conjectures: `9097e2f90e66d2f6244209cb1c07f7120d17ec53`.
- Mathlib: `0df444a360eaa60ab8c11dca51a86af692955474`.
- Use `ResearchVerification/` for active verification modules. Import each active module from `ResearchVerification.lean`; use the `ResearchVerification` namespace for audited declarations. Keep archived, conflicting, incomplete or unported snapshots under their original research directories, outside the verification target. An imported archive must be deliberately ported and audited before it can count as a verified proof.
- The initial smoke theorem is only a test of the infrastructure. It proves no open conjecture. A successful workflow refers only to its commit and the active imported modules. It does not certify every archived file.
- The Lean action checks the build, rechecks compiled root modules, and audits declarations in the ResearchVerification namespace against the allowed axioms. Declarations outside that namespace are not covered by the namespace audit; verify each actual submission theorem's dependencies and exact statement separately, including the official checker.
- Automatic and manual jobs are deliberately skipped while the repository is private, to avoid hosted-runner charges. Once the repository is public, manually dispatch the workflow once to initialize the test. Standard public hosted runners are used, with read-only token permissions and no deployment or submission side effects.
- GitHub cache is enabled for Lake build products and Mathlib dependencies. Do not commit cache files.
- Run locally with `lake exe cache get` then `lake build --wfail`; use `lake env leanchecker ResearchVerification` for the separate environment check. Keep research and official validation results distinct.

The environment smoke test passed in [run 47010898739](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/47010898739). The first research batch passed in [run 47012643505](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/47012643505) at commit `394fa1556a4ea42b776148da89e6d0c627aa46e5`: 20 research theorem declarations in six files and 26 audited declarations (including other generated/supporting declarations), all within the three-axiom allowlist. This is not official acceptance. Archive-only source changes do not trigger a build; active verification modules and environment/workflow changes do.

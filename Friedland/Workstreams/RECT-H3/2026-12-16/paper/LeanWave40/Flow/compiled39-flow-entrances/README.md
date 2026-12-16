# Adjacent positive-packet entrances: j=2, axes 6, 7, 9, 10, 11, 12

Theorem scope: each A*J*Q*.checked is an unconditional Lean proof of the explicit Raster.Ticket predicate for the indicated dimensions. Dependencies: EchoForestTicket39 (and their imports), Lean 4.33.1. The inverse is over the 65537 residue ring, not floating point. In particular the conclusion includes the actual sheet data, geometric contacts, validity of the integer row recipes, invertible augmented matrix and all responses. The logs are warning-as-error compiler passes including #print axioms; these individual natural-number certificates have no axiom dependencies. This is not an independent replay of all imports, a stand-alone H3 proof or a Left to Solve acceptance. The separate Flow adapters consume two adjacent tickets using Ticket.redeem, the two-seam extension and exact budget/grid lemmas.

Regeneration is optional and not in the trust base. In a clean copy of generator/ run (CPython 3, standard library, fixed deterministic search seeds):
```sh
python3 -B generate.py 6 2 29
python3 -B generate.py 7 2 22
python3 -B generate.py 9 2 22
python3 -B generate.py 10 2 22
python3 -B generate.py 11 2 24
python3 -B generate.py 12 2 26

```
Compare the resulting WideForest*.lean files byte for byte. The stored seed JSONs pin the selected integer inputs. To check the certificates directly, use the project import environment with their above dependencies available, one at a time:
```sh
for f in WideForest*.lean; do lean -j1 -M4600 -DwarningAsError=true --root="$PWD" -o "${f%.lean}.olean" "$f" || exit 1; done
```

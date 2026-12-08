# Candidate workflow runner compatibility

Run 48056510930 failed at setup-python, before reading any candidate: ubuntu-latest resolved to ubuntu-26.04.1, and the action reported Python 3.13.5 x64 unavailable for Ubuntu 26.04. No artifact was uploaded and no Lean check ran. Source candidates remain unchanged.

Repair: pin both jobs to Ubuntu 24.04 and request Python 3.13 (supported patch version), keep NumPy 2.3.5, and log the actual interpreter version. The exact historical s28 matrix/inverse hashes, archived seven blob hashes and all candidate integrity checks remain required. Recover the first-seven artifact with system Python before setup-python, so recovery is independent of the numerical Python setup. No generated files, caches, archives, or official fork history are added. The repair triggers a new read-only assembly/diagnostic run; no official acceptance or PR creation is implied.

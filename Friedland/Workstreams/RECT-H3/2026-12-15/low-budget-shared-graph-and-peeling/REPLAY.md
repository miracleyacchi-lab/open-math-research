# Reproduce exact arithmetic
Python 3, standard library only.
Run in this directory:
    python check.py > verification.log
    python thresholds.py > thresholds.log
    python negative_check.py > negative_check.log
    sha256sum -c SHA256SUMS
check.py exhausts exact progression classes in stated small-t, small-a ranges and verifies a subset witness over each entire ray; thresholds.py computes affine limits with Fraction and integer ceilings, not a finite dimension sample. It imports check.py, hence its log includes the coefficient enumeration again. The JSON files are the deterministic witnesses and tail starts. The four negative examples verify strictness and the new arithmetic gate, not tensor ranks. Proof of general geometric theorems is PROOF.md relative to DEPENDENCIES.md. No new full tensor rank computation or Lean run.

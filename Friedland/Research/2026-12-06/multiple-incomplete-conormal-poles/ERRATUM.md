# Reproduction of corrected prior sharp.py
The preceding sharp-multidimensional-poles/PROOF.md sections 2 and 4 omitted the term eta*a_k*(t_i-t_k)*z_i(1) in the selected-pole equation. The corrected formula and proof are in this directory PROOF.md sections 2 and 5. This correction preserves the earlier theorem, not a claim of complete verification of every archived result.

To reproduce the corrected prior run, copy ../sharp-multidimensional-poles/sharp.py to a temporary file in the same directory as that source, and replace its exact line
```python
            w=(-Zi@C-(ak-ai)*(Zi@Y[1])[:,None]*pow(int((ts[i]-ts[k])%p),-1,p)*ev(ts[i],u,p))%p
```
with
```python
            w=(-Zi@C-((ak-ai)*(Zi@Y[1])*pow(int((ts[i]-ts[k])%p),-1,p)+ak*Zi[:,0])[:,None]*ev(ts[i],u,p))%p
```
Run with OPENBLAS_NUM_THREADS=1 python -u <temporary script>. The locally executed copy used an explicit sibling import path, otherwise exactly this replacement; SHA256 7192b9d3eaf440228d1784373db4a3fba8b50a9139632d9a2eb9160084f6b769. Output SHA256 cd2e88ef7ecff5669ae1101d7056aa29705938b617b8bf2be5b8b1705a1362ad and Git blob 7f062b8eb1f8ecd97b49379ffb9af01946d86e65, identical to previous saved sharp.log. In the corrected mathematical proof low-line choices are generic, as described in PROOF.md; finite replay checks actual full minors at its concrete selected lines. The previous literal witnesses remain valid.

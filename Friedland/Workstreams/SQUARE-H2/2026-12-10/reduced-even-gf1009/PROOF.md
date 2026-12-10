# Exact reduced certificate bridge and original 8 x 10 x 10

EvenReducedCertificate derives the literal marked diagonal and long-arm equations from actual integer columns, then removes only the forced-zero and dependent coordinates. In marked cells F(0,j,k)=-t F(1,j,k); in unmarked cells both coordinates remain. The selected minor is formed by these exact linear combinations, not free matrix entries. Coverage and injectivity of the active coordinate enumeration are checked, the complex lift uses the existing GF1009 checker, and the local matrix is assembled in the original common parameter space.

Replayed original reduced.py with NumPy 2.3.5 (r=31; k=7,8,8,8; outgoing groups (3,3),(2,2,2),(),()). Original ranks and data hashes:
- 60 x 60, rank 60: ef2c4464743fe6bd19923684ff3308859bd90d5f7a993d986d3d5b6ec8ddd1c2
- 52 x 52, rank 52: ddcde4d40168619fca50af240730612c5810cfdce08b11425c235af459c6c044
- 46 x 46, rank 46: 75d38809e64f7e6ffae066f35e2c19dd20a0f392a3836dda41b1d1b7fc9d4e55
- 46 x 40, rank 40: 9886f8c0ff4fa0009e33bcbffab5c6887cc0a74fba9f13152d6d5d36a1bc7617

Independently reconstructed original coefficients and checked their per-block integer checksums. Selected actual reduced minors and verified their fraction-free modular elimination traces in JS. All four passed; outgoing differences include the original nonzero sender-scale differences. No dense inverse data. Source candidates uncompiled.

Round14 job 148943679784 strictly compiled PairPartialAmbient and PairCorankTotalBudget. Job 148943679931 exposed ScheduleLabelRealization errors; repaired slope equality, empty fiber instance, dependent pair equality, cardinality simplification, explicit partition inverse branches. Repairs await verification. Other failures remain. The prior attempted main update detected a concurrent Erdős-only commit; this change preserves that exact parent and its data. No full root, kernel, official checker, or submission claimed. 2/47 literal even formats have source candidates; 45 remain.

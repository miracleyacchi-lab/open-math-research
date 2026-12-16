# Fixed input and limits

Repository: miracleyacchi-lab/open-math-research. All paths below the date prefix Friedland/Workstreams/RECT-H3/2026-12-16/.

* 406860f29b06ae98dba887dbedf753496ea0803d: complete-rectangular-h3/DEPENDENCIES.md and integration context.
* 58927f725f961e631b70391e5c009c50cb93fe14: fortyeight-and-hall-windows/{FORTYEIGHT,HALL_WINDOW,DEPENDENCIES}.md; **fortyeight.py** SHA256 fd8a6ef0d6e18dd92fbf3fbf1cf443dee4e7b0008155200a15e9b48856486a4b, also checked byte-identical at 406860f29b06ae98dba887dbedf753496ea0803d. The arithmetic conditions and construction formulas are retained, but exact.py changes the evaluation of every ordinary division to Fraction(n,d) for int or Fraction arguments. The historical execution was not strictly rational.
* For the surrounding paper only, the FORTYEIGHT manifest cites SIXTYFIVE at 1660eff1a996e3ec08a68beabc19a621409667b0, HUNDRED at 43bae3607abe7242e4c23cc53e7fd4f7fe8072a9, BALANCED_HESSIAN at 141001c10a68f0a6627a01fb447b7a6a893048dd and earlier inputs. The replay does not itself certify any of their geometric conclusions. CROSS_COST/CROSS_LIFTS for UPPER47 are not prerequisites of these interval comparisons.


* boxes.tsv: byte-identical direct witness from slim-cover64, SHA256 b0fadde7d6c9a3597f1df0e0b1d41a82acf825ae9017775f800b2b163b1b37ad.
* cuts.tsv: byte-identical replacement table from plain-cover63, SHA256 e18a7fa124ab1e09db3f79101d32d076e6e27a90aa6b8d85966c4cb086659932.
* Both inputs are included here. Neither previous packet is needed to run the checks. No geometric lemma is invoked by the code.
* rational.diff is a minimal proposed fix to the pinned file (patched SHA256 48f766f167fbf5fa3ee6b2feef32c4eee2727d04c834bbaf7c971955aa9e0c0a), not an edit of the original commit. The certificate uses the stricter all-division transformation, independently of this suggestion.

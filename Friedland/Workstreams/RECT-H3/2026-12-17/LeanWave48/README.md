# Rectangular H3: axis 26 unit layer and reduced proof dependencies

- **Lean:** `Splice.unit_pair` and `unit_pair_span` certify the exact bounded grid and span for all strict formats with a=25 or 26 and E=2L+1. The a=25 part was already covered; a=26 is new. The q38 entrance that previously hit the memory limit was verified as two modules at unchanged limits. Maximum compiler RSS for either module was 1,081,900 KiB, versus 1,496,144 KiB for the old failed monolithic attempt. This describes entrance verification, not the RSS of the whole project.
- **Lean:** the 983 previously certified fee formats now have an alternative checked proof with a 334-module local dependency closure (previously 1,008). No additional grid formats are counted for this refactor. No peak-RSS reduction is claimed for this separate change.
- **C bookkeeping:** relative to the specified middle-wing gate after excluding matching earlier Fleet witnesses, the tracked remainder is 14,429 keys / 80,755 formats. This is not the global unknown set.
- **Not Lean-verified:** the A13 odd-width entry and finite-field certificate have been archived separately. Their unbounded extension and application to the fee branch are research manuscript arguments, not formal theorems.

Ordinary Lean verification of the listed theorems is distinct from full independent replay or Left to Solve acceptance. Unrestricted H3 remains open.

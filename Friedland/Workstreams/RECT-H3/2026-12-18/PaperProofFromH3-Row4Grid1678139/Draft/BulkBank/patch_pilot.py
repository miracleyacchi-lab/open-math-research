"""Create a fresh copy of the terminal pilot bundle using bulk tag replay."""
from pathlib import Path
import re,sys
source,dest=map(Path,sys.argv[1:])
assert source.resolve()!=dest.resolve()
s=source.read_text()
s='import PairedCatalogBankBulk189\n'+s
old=r'''set_option maxHeartbeats 1500000 in
theorem tagCheck \(i : Fin (\d+)\) :
    ∀ u : BankIndex \(spec i\), rawTag i \(receipt i\)\[bankCanonicalIndex u\]! = bankCanonicalTag u := by
  fin_cases i <;> decide \+kernel'''
def replacement(m):
 n=m.group(1)
 return f'''set_option maxHeartbeats 1500000 in
private theorem tagBulkCheck (i : Fin {n}) :
    (receipt i).map (rawTag i) = bankCanonicalTags (spec i) := by
  fin_cases i <;> decide +kernel

theorem tagCheck (i : Fin {n}) :
    ∀ u : BankIndex (spec i), rawTag i (receipt i)[bankCanonicalIndex u]! = bankCanonicalTag u :=
  bankTag_of_bulk (rawTag i) (receipt i) (tagBulkCheck i)'''
s,n=re.subn(old,replacement,s)
assert n==1,n
dest.write_text(s)

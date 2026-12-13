"""Remove exactly the discharged unit obligations from the final implication."""
from pathlib import Path
import sys

def generate(out,done):
    if not done or len(set(done))!=len(done) or any(i not in range(12) for i in done):
        raise ValueError('need distinct indices between 0 and 11')
    remain=[i for i in range(12) if i not in done]
    body=(out/'Cards.lean').read_text().split('def UnitObligations : Prop :=',1)[1].split('theorem ordinary_provider',1)[0].strip()
    parts=[x.strip() for x in body.split('∧')]
    for i,item in enumerate(parts):
        assert 'directMinor data'+str(i)+' sel'+str(i)+')' in item
    assert len(parts)==12
    ns='ResearchVerification.Friedland.SquareH2.DiagonalStack'
    imports='import SeedData\n'+''.join('import Unit'+str(i)+'\n' for i in sorted(done))
    names=['AllJetUnits.unit'+str(i) if i in done else 'h'+str(i) for i in range(12)]
    args='\n'.join('    (h'+str(i)+' : '+parts[i]+')' for i in remain)
    text=imports+'\nnamespace '+ns+'\n\nopen Matrix RestrictedDirectJet\n\n'
    text+='theorem exact_of_certificates (L : Frozen.Remaining)\n'+args+' :\n    H2AnchorEquivalence.H2Exact :=\n'
    text+='  exact_of_units (Frozen.entries L) ⟨'+','.join(names)+'⟩\n\nend '+ns+'\n'
    (out/'Rest.lean').write_text(text)
    (out/'RestCheck.lean').write_text('import Rest\nopen '+ns+'\n#print axioms exact_of_certificates\n#check exact_of_certificates\n')

if __name__=='__main__':
    generate(Path('.'),[int(x) for x in sys.argv[1:]])

"""Small deterministic tests for the case joining code, independent of Lean."""
import unittest
from pathlib import Path
from unittest.mock import patch
from tempfile import TemporaryDirectory
import group_cases as g
from unit_names import unit_name

class Groups(unittest.TestCase):
    def test_catalog(self):
        keys,rows=g.formats()
        self.assertEqual(len(set(keys)),61)
        self.assertEqual(keys[37],'8_33')
        self.assertEqual(rows[37],(8,33,15,3,1,2,4,20342434))
        self.assertEqual(unit_name('13_27','b0'),'CheckUnit13_27_b0')
        self.assertEqual(unit_name('13_27','last'),'CheckUnit13_27_last')
        self.assertEqual(unit_name('13_23','last'),'Unit13_23_last')
    def test_template_split(self):
        import json
        data=json.loads((g.HERE.parent/'records/integration/square_groups/seed_sources.json').read_bytes())
        keys,table=g.formats()
        self.assertEqual(sum(s[5]==1 for s in table),26)
        for k,r in zip(keys,table,strict=True):
            self.assertEqual(data['cases'][k]['parameters'],list(r))
    def test_shared(self):
        def emit(d,k,w):
            return 'import PanelSound\nimport CommonRows\nimport Input'+k+'\n\nSAME\n\nProof'+k+'\n'
        with patch.object(g,'shared',return_value='\nSAME\n'), patch.object(g,'bundle',side_effect=emit):
            self.assertEqual(g.grouped(None,None,['A','B']),
                'import Bundle8_33\nimport CommonRows\nimport InputA\nimport InputB\n\nProofA\n\nProofB\n')
            for invalid in [[],['A','A'],[g.ANCHOR]]:
                self.assertRaises(ValueError,g.grouped,None,None,invalid)
    def test_stale(self):
        with TemporaryDirectory() as wd:
            d=Path(wd)
            w=d/'numbers'
            w.mkdir()
            for ext in ('lean','olean','log','kernel'):
                (w/('X.'+ext)).write_text('data')
            self.assertRaises(ValueError,g.closure,d,w,'import X\n')
            self.assertRaises(ValueError,g.closure,d,w,'import PanelBase\n')
            paths=[w/('X.'+ext) for ext in ('lean','olean','log')]
            (w/'X.ok').write_text(''.join(g.hashed(p)+'  '+p.name+'\n' for p in paths))
            self.assertEqual(list(g.closure(d,w,'import X\n')),['X'])
            paths[1].write_text('different')
            self.assertRaises(ValueError,g.closure,d,w,'import X\n')
if __name__=='__main__':unittest.main()

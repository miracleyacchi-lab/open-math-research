"""Exercise exact-base binding and count each target once across proof variants."""
import json,unittest
from band_union import select,HERE,hashed

class Variant(unittest.TestCase):
    def setUp(self):
        self.catalog=HERE.parent/'records/integration/square_groups'
        self.orig=json.loads((self.catalog/'number_sources.json').read_bytes())
        self.checked=json.loads((self.catalog/'number_receipts.json').read_bytes())
        self.alt=json.loads((self.catalog/'band_receipts.json').read_bytes())
    def test_counts(self):
        keys=select(self.orig,self.checked,self.alt)
        self.assertEqual(self.alt['base'],hashed(self.catalog/'number_sources.json'))
        count=json.loads((self.catalog/'combined.json').read_bytes())
        self.assertEqual(sorted(keys),count['selected'])
        self.assertEqual(len(self.checked['verified'])+len(keys),count['verified'])
        self.assertEqual(set(self.checked['pending'])-set(keys),set(count['pending']))
        self.assertEqual(count['verified']+len(count['pending']),641)
    def test_no_duplicate(self):
        name=next(iter(self.alt['modules']))
        if name in self.checked['pending']:
            self.checked['pending'].remove(name)
            self.checked['verified'][name]={}
        self.assertNotIn(name,select(self.orig,self.checked,self.alt))
    def test_stale(self):
        name=next(iter(self.alt['modules']))
        self.alt['modules'][name]['original']['source']='edited'
        self.assertRaises(ValueError,select,self.orig,self.checked,self.alt)
    def test_incomplete(self):
        name=next(iter(self.alt['modules']))
        self.alt['modules'][name]['leanchecker']=False
        self.assertRaises(ValueError,select,self.orig,self.checked,self.alt)

if __name__=='__main__':unittest.main()

"""Check that readiness and proof status cannot be confused."""
import json,unittest
from ready_cases import classify,ANCHOR,BASE,HERE

class Ready(unittest.TestCase):
    def setUp(self):
        self.ix={'imports':['PanelSound','A','B'],'cases':{
             ANCHOR:{'imports':['PanelSound','A'],'index':37},
             'k':{'imports':[BASE,'B'],'index':1}}}
        self.n={'pending':['B'],'verified':{'A':{}}}
    def test_nonempty(self):
        self.assertEqual(classify(self.ix,self.n,{})[ANCHOR]['status'],'ready')
        self.assertEqual(classify(self.ix,self.n,{ANCHOR})['k']['status'],'pending')
        self.assertRaises(ValueError,classify,self.ix,self.n,{'k'})
    def test_bad_parent(self):
        self.ix['cases']['k']['imports']=['PanelSound','B']
        self.assertRaises(ValueError,classify,self.ix,self.n,set())
    def test_missing(self):
        for bad in [[],['A','B'],['C','B']]:
            self.n['pending']=bad
            self.assertRaises(ValueError,classify,self.ix,self.n,set())
    def test_catalog(self):
        r=HERE.parent/'records/integration/square_groups'
        ix=json.loads((r/'seed_sources.json').read_bytes())
        numbers=json.loads((r/'number_receipts.json').read_bytes())
        self.assertEqual(len(classify(ix,numbers,{ANCHOR})),61)
        all_done={'pending':[],'verified':dict.fromkeys(set(ix['imports'])-{'PanelSound'})}
        expected=classify(ix,all_done,set(ix['cases']))
        self.assertTrue(all(v['status']=='joined' for v in expected.values()))

if __name__=='__main__':unittest.main()

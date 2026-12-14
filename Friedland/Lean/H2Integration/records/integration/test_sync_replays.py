from sync_replays import record_targets,here,hashlib,json
import sys
# Avoid shadowing Python inspect with the local source inventory.
if str(here) in sys.path:sys.path.remove(str(here))
import unittest
class KernelReceipts(unittest.TestCase):
    def setUp(self):
        self.db=json.loads((here/'checked.json').read_bytes())
        path=next(p for p in here.glob('replay_*.json') if 'replaying Fold\n' in json.loads(p.read_bytes())['output'])
        self.log=json.loads(path.read_bytes())
        self.tree={'Fold':['Engine'],'Engine':['Digits'],'Digits':['Binary'],'Binary':[]}
        self.digest=path.stem.removeprefix('replay_')
    def check(self,record):
        key=hashlib.sha256(json.dumps(record,sort_keys=True).encode()).hexdigest()
        return record_targets(record,self.db,self.tree.__getitem__,key)
    def test_replay(self):
        self.assertEqual(record_targets(self.log,self.db,self.tree.__getitem__,self.digest),['Fold'])
    def test_missing_input(self):
        del self.log['inputs']['Binary']
        self.assertRaises(ValueError,self.check,self.log)
    def test_wrong_target(self):
        self.log['output']='replaying Engine\n'
        self.assertRaises(ValueError,self.check,self.log)
    def test_bad_exit(self):
        self.log['returncode']=137
        self.assertRaises(ValueError,self.check,self.log)
    def test_wrong_object(self):
        self.log['inputs']['Engine'][1]='0'*64
        self.assertRaises(ValueError,self.check,self.log)
if __name__=='__main__':unittest.main()

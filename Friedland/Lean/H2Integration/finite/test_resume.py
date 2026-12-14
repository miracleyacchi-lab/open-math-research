"""An interrupted replay must not cause a fresh build or imply a verified case."""
import json,unittest,subprocess,tempfile
from pathlib import Path
from unittest.mock import patch
import group_cases as g

class Interrupted(unittest.TestCase):
    def test_kernel_retry(self):
        with tempfile.TemporaryDirectory() as root:
            d=Path(root)
            starts=[]
            def run(args,**kw):
                if args[0]=='lean':
                    starts.append('build')
                    (d/'Test.olean').write_bytes(b'object')
                    kw['stdout'].write('audit report')
                if args[0]=='leanchecker':
                    starts.append('replay')
                    if len(starts)==2:raise subprocess.CalledProcessError(137,args)
            def invoke():
                return g.receipt(d,d,'Test','theorem test : True := True.intro\n',['11_45'],{},'fixture')
            with patch.object(g.subprocess,'run',side_effect=run):
                self.assertRaises(subprocess.CalledProcessError,invoke)
                self.assertFalse((d/'Test.group.json').exists())
                partial=json.loads((d/'Test.elaborated.json').read_bytes())
                self.assertNotIn('leanchecker',partial)
                for key,data in [('olean',b'object'),('log',b'audit report')]:
                    path=d/('Test.'+key)
                    path.write_bytes(b'corrupted')
                    self.assertRaises(ValueError,invoke)
                    path.write_bytes(data)
                invoke()
                invoke()
                self.assertEqual(starts,['build','replay','replay'])
                self.assertTrue(json.loads((d/'Test.group.json').read_bytes())['leanchecker'])

if __name__=='__main__':unittest.main()

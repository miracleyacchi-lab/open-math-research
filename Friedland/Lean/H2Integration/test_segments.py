"""Check the original witness bytes and endpoints of every segmented sweep."""
import re,sys,unittest,tempfile,subprocess
from pathlib import Path

ROOT=Path(__file__).resolve().parent

class CertificateTest(unittest.TestCase):
    def test_chains(self):
        with tempfile.TemporaryDirectory() as d:
            out=Path(d)
            subprocess.run([sys.executable,'-B',str(ROOT/'assemble.py'),d],check=True)
            def source(k):return (out/(k+'.lean')).read_text()
            def inputs(s):
                return re.findall(r'^def (?:P|tail|ops|sel) : .*$',s,re.M)
            def target(s):
                return re.search(r'^theorem check : (.+?) := by',s,re.M)[1]
            for base,split,w,n in [
                ('CheckClip','PartCheckClip',2640,2170),
                ('ArchivedDiag2548','PartArchivedDiag2548',2548,2153),
                ('ArchivedDiag2560','PartArchivedDiag2560',2560,2267),
                ('ArchivedMinor2744','PartArchivedMinor2744',2744,2184),
                ('Old4212','Wide4212',4212,3604)]:
                with self.subTest(module=base):
                    before,after=source(base),source(split)
                    self.assertEqual(inputs(before),inputs(after))
                    self.assertGreaterEqual(len(inputs(after)),3)
                    self.assertEqual(target(before),target(after))
                    self.assertNotIn('import '+base+'\n',source('SegmentedProofs'))
                    self.assertIn('import '+split+'\n',source('SegmentedProofs'))
                    steps=re.findall(r'^theorem step(\d+) : advance (\d+) mask (\d+) z(\d+)=some z(\d+) := by decide \+kernel$',after,re.M)
                    self.assertGreater(len(steps),0)
                    todo=n
                    for j,row in enumerate(steps):
                        i,width,k,start,stop=map(int,row)
                        self.assertEqual((i,width,start,stop),(j,w,j,j+1))
                        self.assertGreater(k,0)
                        todo-=k
                        self.assertIn(f'append {w} mask {k} {todo} z{j} z{j+1} step{j} ',after)
                    self.assertGreater(todo,0)
                    self.assertIn(f'theorem lastStep : pass {w} mask {todo} z{len(steps)}=true := by decide +kernel',after)
            self.assertEqual(source('Unbalanced'),(ROOT/'combined/Unbalanced.lean').read_text())
            self.assertEqual(source('RectAll'),(ROOT/'combined/RectAll.lean').read_text())
if __name__=='__main__':unittest.main()

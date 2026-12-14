"""Reconstruct the cell factors and check the 63- and 61-row inventories.
The equality of the packed products themselves is proved by Lean.
"""
import csv
from pathlib import Path
import re
import tempfile
import sys
import unittest

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE / "finite"))
from sparse_grid import emit


def rows(count):
    with (HERE / "finite" / f"pending{count}.csv").open() as f:
        return list(csv.DictReader(f))


class GridCells(unittest.TestCase):
    def test_remaining_cases(self):
        old, new = rows(66), rows(63)
        self.assertEqual((len(old),len(new)),(66,63))
        keep = [int(t["index66"]) for t in new]
        self.assertEqual(keep,[i for i in range(66) if i not in {39,50,57}])
        self.assertEqual([int(t["index63"]) for t in new],list(range(63)))
        for t,i in zip(new,keep):
            for key in ("original_index","a","m","r","dimension"):
                self.assertEqual(t[key],old[i][key])
        with (HERE/"current"/"Coverage.lean").open() as f:
            table = re.search(r'def smallList .*? := #\[([^\]]+)\]', f.read())
        small = list(map(int,table.group(1).split(',')))
        self.assertEqual([small[i] for i in (18,29,36)], [39,50,57])
        self.assertEqual([(int(old[i]["a"]),int(old[i]["m"])) for i in (39,50,57)],
                         [(9,217),(13,781),(11,441)])

    def test_pure_coordinates(self):
        old,new=rows(63),rows(61)
        self.assertEqual(len(new),61)
        self.assertEqual([(i,int(t['index63'])) for i,t in enumerate(new)],
                         [(i,j) for i,j in enumerate(x for x in range(63) if x not in (52,59))])
        for i,t in enumerate(new):
            self.assertEqual(int(t['index61']),i)
            self.assertEqual({k:t[k] for k in old[0]},old[int(t['index63'])])
        self.assertEqual([int(old[i]["index66"]) for i in (52,59)],[54,62])
        for j,a,m,h,q in ((52,11,36,4,16),(59,13,55,5,25)):
            self.assertEqual(tuple(int(old[j][k]) for k in ('a','m','r')),(a,m,a*q))
            self.assertEqual((a*m*m+a+2*m-3)//(a+2*m-2),a*q)
            self.assertEqual((q,h*2+3,2*q+h),(h*h,a,m))
            labels=set()
            for b in range(q):
                first,second=h+2*b,h+2*b+1
                local=[first,second,*range(h)]
                labels.update((first,u) for u in local)
                labels.update((u,first) for u in local)
                labels.add((second,second))
                labels.update((u,second) for u in range(h))
                labels.update((second,u) for u in range(h))
                labels.add(divmod(b,h))
            self.assertEqual(labels,{(u,v) for u in range(m) for v in range(m)
                if u<h or v<h or (u-h)//2==(v-h)//2})

    def test_data(self):
        with tempfile.TemporaryDirectory() as tmp:
            for d,g in [(7,31),(9,49),(11,71)]:
                n = (d+2)*d*d
                emit(Path(tmp),d,g)
                raw = (HERE / "combined" / f"Grid{d}.lean").read_text()
                data = (Path(tmp) / f"SparseData{d}.lean").read_text()
                for key in ["xr","xc","y","z"]:
                    before = re.search(r'def '+key+r'Data .*? := #\[(.*?)\]',raw,re.S)
                    original = list(map(int,before.group(1).split(',')))
                    after = re.search(r'def '+key+r' .*? := \((0x[0-9a-f]+) >>>',data)
                    packed = int(after.group(1),16)
                    self.assertEqual(original,[(packed>>(10*i)) & 1023 for i in range(len(original))])
                checks=(Path(tmp)/f"SparseChecks{d}.lean").read_text()
                parts=re.findall(r'theorem part(\d+) : ∀ j : Fin (\d+),address \(\((\d+)\*(\d+)\+j.val\)%(\d+)\)',checks)
                covered=set()
                for no,step,b,k,size in parts:
                    self.assertEqual((no,step,int(size)),(b,k,n))
                    covered.update((int(b)*int(k)+i)%n for i in range(int(step)))
                self.assertEqual(covered,set(range(n)))


if __name__=="__main__":
    unittest.main()

"""Reconstruct the cell factors and check the new 63-row inventory.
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

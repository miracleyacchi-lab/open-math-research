"""Check generated obligations and coverage. No assumptions about Lean acceptance."""
import re
import unittest
from finite.head_columns import generate


class Columns(unittest.TestCase):
    def test_indices(self):
        files = generate()
        last = files.pop('Head13Complete')
        self.assertEqual(len(files), 25)
        self.assertIn('import Trial13\n', files['Head13ColumnsU0'])
        columns = []
        for name, text in files.items():
            self.assertIn(f'import {name}\n', last)
            tag = name.removeprefix('Head13Columns')
            self.assertEqual(len(re.findall(rf'\bdone{tag}\b',last)),1)
            for prefix,b,kind,i,n,m in re.findall(
                r'theorem col(\w+)_(\d+) : ∀ j : Fin 13, test([UVRZ]) concreteWords( \d+)? '
                r'\(finProdFinEquiv \(\((\d+) : Fin (32|49)\),j\)\)=true := by',text):
                self.assertEqual(tag,prefix)
                self.assertEqual(prefix,kind+i.strip())
                self.assertEqual(b,n)
                self.assertLess(int(n),int(m))
                self.assertIn(f'· exact col{tag}_{b}\n', text)
                for j in range(13):
                    index = int(n)*13+j
                    proof = 'trialU' if tag=='U0' and not index else 'by decide +kernel'
                    needle = f'theorem unit{tag}_{index} : test{kind} concreteWords{i} {index}=true := {proof}'
                    self.assertEqual(text.count(needle),1)
                    self.assertIn(f'· exact unit{tag}_{index}\n', text)
                    columns.append((tag,index))
        expected = {(k+str(i), j) for k in 'UVR' for i in range(8)
                    for j in range(637 if k=='R' else 416)} | {('Z',j) for j in range(637)}
        self.assertEqual(len(columns),12389)
        self.assertEqual(set(columns),expected)


if __name__ == '__main__':
    unittest.main()

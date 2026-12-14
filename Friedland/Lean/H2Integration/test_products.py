"""Check the generation of the archived (13,23) local matrices with
the point, equation and column orders used by HeadCoreFactorPort.lean."""
import hashlib
import json
import sys
import unittest
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE / 'finite'))
from local_products import blocks, factors, generate


class HeadProducts(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.path = Path(sys.argv[1]) / 'ReuseHeadCoreAnchor13_23Input.lean'
        cls.marks, cls.pure = factors(cls.path)
        cls.center, cls.local = blocks(cls.marks, cls.pure)
        cls.stored = json.loads((HERE/'records/integration/local_products.json').read_text())

    def test_fingerprint(self):
        self.assertEqual(self.stored['input_sha256'],hashlib.sha256(self.path.read_bytes()).hexdigest())
        for key, arr in generate(self.path).items():
            self.assertEqual(list(arr.shape),self.stored[key]['shape'])
            digest=hashlib.sha256(arr.astype('<u2').tobytes()).hexdigest()
            self.assertEqual(digest,self.stored[key]['sha256_le16'])

    def test_indexing(self):
        # Explicitly enumerate the images of CR, BR and LE, independently of
        # the flattening and slicing used to generate the matrix products.
        cr=[(i,j,k) for i in range(13) for j in range(7) for k in range(7)]
        br=[(i,j,k) for i in range(13) for j in range(9) for k in range(9) if min(j,k)<2]
        lr=br+[(i,j+2,k+2) for i,j,k in cr]
        self.assertEqual((len(cr),len(br),len(lr)),(637,416,1053))
        def check(pts,coords,h,mat):
            i,j,k=np.array(coords).T
            for t,pt in enumerate(pts):
                x,y,z=pt[:13],pt[13:13+h],pt[13+h:]
                for eq in range(len(pt)):
                    if eq<13:
                        col=(i==eq)*y[j]*z[k]
                    elif eq<13+h:
                        col=(j==eq-13)*x[i]*z[k]
                    else:
                        col=(k==eq-13-h)*x[i]*y[j]
                    self.assertTrue(np.array_equal(col%1009,mat[t*len(pt)+eq]))
        check(self.marks,cr,7,self.center)
        i,j,k=np.array(lr).T
        for b,matrix in enumerate(self.local):
            check(self.pure[b],lr,9,matrix)
            for t,pt in enumerate(self.marks):
                x=pt[:13]
                y=np.r_[0,0,pt[13:20]]
                z=np.r_[0,0,pt[20:]]
                for u in range(2):
                    self.assertTrue(np.array_equal(matrix[403+4*t+u],(j==u)*x[i]*z[k]%1009))
                    self.assertTrue(np.array_equal(matrix[405+4*t+u],(k==u)*x[i]*y[j]%1009))


if __name__=='__main__':
    unittest.main(argv=sys.argv[:1])

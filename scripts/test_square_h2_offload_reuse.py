"""Offline tests for the receipt index filter; no proof or network oracle."""
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch
import square_h2_offload as m

class ReuseIndexTests(unittest.TestCase):
    def setUp(self):
        self.tmp=tempfile.TemporaryDirectory()
        self.root=Path(self.tmp.name)
        self.index=self.root/'index.json'
        self.blob='a'*40
        self.entries=[dict(module='EvenSeeded10_76Shape0',source_blob=self.blob,
                           run_id=11,attempt=1,job_id=12,artifact_id=13)]
    def tearDown(self):
        self.tmp.cleanup()
    def write(self):
        self.index.write_text(json.dumps({'schema':'square-h2-reuse-index-v1','entries':self.entries}))
    def test_only_current_dependency(self):
        self.write()
        with patch.object(m,'source_closure',return_value={'modules':{m.PREFIX+self.entries[0]['module']:self.blob}}):
            self.assertEqual(m.receipt_candidates(self.root,self.index,'EvenSeeded10_76Rank0'),self.entries)
    def test_stale_dependency(self):
        self.write()
        with patch.object(m,'source_closure',return_value={'modules':{m.PREFIX+self.entries[0]['module']:'b'*40}}):
            self.assertEqual(m.receipt_candidates(self.root,self.index,'EvenSeeded10_76Rank0'),[])
    def test_never_import_target(self):
        self.write()
        with patch.object(m,'source_closure',return_value={'modules':{m.PREFIX+self.entries[0]['module']:self.blob}}):
            self.assertEqual(m.receipt_candidates(self.root,self.index,self.entries[0]['module']),[])
    def test_duplicate_rejected(self):
        self.entries*=2
        self.write()
        with patch.object(m,'source_closure',return_value={'modules':{}}):
            with self.assertRaises(ValueError):
                m.receipt_candidates(self.root,self.index,'EvenSeeded10_76Rank0')
    def test_zero_deferred(self):
        self.assertEqual(m.deferred_names({'counts':{'kernel_checked':888},'status_groups':{}}),[])

if __name__=='__main__':
    unittest.main()

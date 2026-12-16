from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from step_preflight import ID, IMPORT, TARGET, CAP, static_step

class Packaging(unittest.TestCase):
    def file(self, src):
        with TemporaryDirectory() as t:
            p=Path(t)/'proofs'/(ID+'.lean')
            p.parent.mkdir()
            p.write_text(src,encoding='utf-8')
            return static_step(p)
    @staticmethod
    def fixture(before='',after=''):
        return f'import {IMPORT}\n'+before+f'\ntheorem OMA.solution : {TARGET} := by trivial\n'+after
    def test_matches_exact_header_and_first_import(self):
        self.assertTrue(self.file(self.fixture())['ok'])
        self.assertFalse(self.file(self.fixture().replace(TARGET,'type_of% @'+TARGET))['ok'])
        self.assertFalse(self.file('import Mathlib\n'+self.fixture())['ok'])
    def test_multibyte_strict_cap_and_comments(self):
        s=self.fixture(after='/- 日本語 /- #print -/ -/\n')
        self.assertTrue(self.file(s)['ok'])
        base=self.fixture(after='/- -/\n')
        self.assertTrue(self.file(base.replace('/- -/','/-'+' '*(CAP-len(base.encode())+1)+'-/'))['ok'])
        r=self.file(s+'/-'+'界'*(CAP//3)+'-/')
        self.assertIn('raw byte cap exceeded',r['errors'])
    def test_rejects_research_import_and_global_setting(self):
        self.assertFalse(self.file(self.fixture('import ResearchVerification.Target'))['ok'])
        self.assertFalse(self.file(self.fixture('set_option maxHeartbeats 100000'))['ok'])
        self.assertTrue(self.file(self.fixture('set_option maxHeartbeats 100000 in'))['ok'])
    def test_mask_does_not_ignore_real_directive(self):
        self.assertFalse(self.file(self.fixture(after='#print axioms OMA.solution'))['ok'])

if __name__=='__main__':unittest.main(verbosity=2)

"""Tests for dependency failure accounting. These are not proof checks."""
import contextlib, io, json, subprocess, sys, tempfile, unittest
from pathlib import Path
from unittest.mock import patch
import verify

class DependencyTest(unittest.TestCase):
    def test_keep_independent(self):
        with tempfile.TemporaryDirectory() as d:
            root=Path(d)
            src=root/'base'
            src.mkdir()
            (src/'Accounting.lean').write_text('import FailedInput\nimport SecondInput\n')
            (src/'FailedInput.lean').write_text('')
            (src/'SecondInput.lean').write_text('')
            (src/'JoinedReceivers.lean').write_text('import SecondInput\n')
            # Every attempted build is made to fail. Verify independent
            # branches are attempted and dependents are never run.
            attempts=[]
            def fail(args,**kw):
                if args[0]==sys.executable:return
                attempts.append(args[-1])
                raise subprocess.CalledProcessError(1,args)
            out=root/'run'
            with patch.object(verify,'ROOT',root),patch.object(verify,'run',side_effect=fail), \
                 patch.object(subprocess,'check_output',return_value='Lean (version 4.33.1, test)'), \
                 patch.object(sys,'argv',['verify.py','accounts','--keep-going','--build',str(out)]), \
                 patch.dict(verify.os.environ,{}),contextlib.redirect_stdout(io.StringIO()):
                with self.assertRaises(SystemExit) as result:verify.main()
                self.assertNotEqual(result.exception.code,0)
            self.assertEqual(attempts,['FailedInput.lean','SecondInput.lean'])
            report=json.loads((out/'accounts.report.json').read_text())
            self.assertEqual(report['passed'],[])
            self.assertEqual(set(report['failed']),{'FailedInput','SecondInput'})
            self.assertEqual(report['blocked'],{'Accounting':['FailedInput','SecondInput'],
                                                'JoinedReceivers':['SecondInput']})
if __name__=='__main__':unittest.main()

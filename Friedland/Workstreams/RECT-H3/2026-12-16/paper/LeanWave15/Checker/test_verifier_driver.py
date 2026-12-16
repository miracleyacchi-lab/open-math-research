"""Control-flow regression only: Lake subprocesses are deliberately mocked."""
import contextlib, importlib.util, io, json, pathlib, tempfile, unittest
from unittest.mock import patch

file = pathlib.Path(__file__).with_name('verify_rect_h3_foundations.py')
spec = importlib.util.spec_from_file_location('verifier', file)
v = importlib.util.module_from_spec(spec)
spec.loader.exec_module(v)

class DriverTest(unittest.TestCase):
    def check_cli(self, names, audit_axiom='propext'):
        with tempfile.TemporaryDirectory() as d:
            root = pathlib.Path(d)
            ns = 'Scratch.Verifier'
            selected = names or list(v.MODULES)
            for name in selected:
                m = v.PREFIX + '.' + name
                f = root / pathlib.Path(*m.split('.')).with_suffix('.lean')
                f.parent.mkdir(parents=True, exist_ok=True)
                f.write_text('namespace '+ns+'\n#print axioms checked\nend '+ns+'\n')
            args = ['verify', '--output', str(root / 'evidence')]
            for name in names:
                args += ['--module', name]
            calls = []
            def fake_run(cmd, out):
                calls.append(list(cmd))
                out.write_text(f"'{ns}.checked' depends on axioms: [{audit_axiom}]\n"
                               if cmd[:3] == ['lake','env','lean'] else '')
            with patch.object(v, 'ROOT', root), patch.object(v.sys,'argv',args), \
                 patch.object(v.subprocess,'check_output',return_value='local-test\n'), \
                 patch.object(v,'run',side_effect=fake_run), contextlib.redirect_stderr(io.StringIO()):
                rc = v.main()
            report=json.loads((root/'evidence'/'report.json').read_text())
            return selected, calls, rc, report
    def test_focused(self):
        names, calls, rc, rep = self.check_cli(['PlateauProjection','PaperAssembly'])
        self.assertEqual(rc,0)
        self.assertEqual(rep['selected'],names)
        self.assertEqual(calls[0],['lake','build','--wfail','+'+v.PREFIX+'.PlateauProjection'])
        self.assertEqual(calls[1],['lake','env','leanchecker',v.PREFIX+'.PlateauProjection'])
        self.assertEqual(len(calls),6)
    def test_default(self):
        names,calls,rc,rep = self.check_cli([])
        self.assertEqual(rc,0)
        self.assertEqual(rep['selected'],list(v.MODULES))
        self.assertEqual(len(calls),3*len(names))
    def test_disallowed_axiom(self):
        names,calls,rc,rep = self.check_cli(['ExactTarget'],'unexpectedAx')
        self.assertEqual(rc,1)
        self.assertEqual(rep['status'],'FAILED_OR_INCOMPLETE')
        self.assertIn('unexpected axiom',rep['error'])

if __name__=='__main__':
    unittest.main(verbosity=2)

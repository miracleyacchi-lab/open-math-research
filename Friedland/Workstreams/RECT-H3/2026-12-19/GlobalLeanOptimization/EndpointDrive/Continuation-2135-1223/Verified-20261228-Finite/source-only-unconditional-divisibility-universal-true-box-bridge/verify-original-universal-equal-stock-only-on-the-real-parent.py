from pathlib import Path as P
import shutil,re,sys,fcntl,time,json,os,subprocess as S,hashlib,resource
D=P(__file__).resolve().parent;w=D.parents[2];B=w/'restored-h3-1227';n='TheSameZeroBillPhysicalConstructionPaysEveryAdmissibleEqualStockAndTwoPreviouslyUnlistedOriginalJ81Endpoints225And318Dec28';s=D/(n+'.lean');H=lambda b:hashlib.sha256(b).hexdigest();tag=H(s.read_bytes())[:14];v=D/('check-'+tag);assert not v.exists(),'no duplicate proof attempt';qp=D/'ticket-one-original-roster.lock'
with qp.open('ab')as unique:
 fcntl.flock(unique,fcntl.LOCK_EX|fcntl.LOCK_NB)
 pp=P('/workspace/scratch/2ad3bf610b58/finite-high-1227/dec28-fa143-external-physical-intake/exact-284e7c5b-fa212-fa143/cold/physical.path').read_text().strip().split(':');phase=json.loads((D.parent/'accepted.json').read_bytes());dep=next(x.parent for x in D.parent.glob('check-*/*.olean') if x.stem==phase['module'] and H(x.read_bytes())==phase['raw']);pp=[str(v),str(dep)]+[p for p in pp if not (P(p)/(n+'.olean')).is_file()];env=dict(os.environ,PATH=str(B/'toolchain/lean-4.33.1-linux/bin')+':'+os.environ['PATH'],LEAN_PATH=':'.join(pp),LEAN_KERNEL_PATH=':'.join(pp));decls=['every_numerically_sufficient_equal_stock_hits_the_original_two_bill_table','the_ordinary_unrounded_ceiling_alone_pays_every_equal_stock_with_no_receiver_bills','on_every_ordered_rectangular_format_divisibility_of_the_native_critical_rank_by_the_last_axis_is_already_a_true_two_bill_hit','every_ordered_rectangular_format_whose_critical_rank_is_divisible_by_its_last_axis_has_its_true_original_grid','original_two_bill_table_hits_the_true_current_G_on_absolutely_every_format','any_actual_ordered_rectangular_residual_outside_the_current_original_roster_has_nondivisible_critical_rank','every_finite_box_on_the_true_adopted_roster_can_be_read_only_on_nondivisible_original_critical_ends','new_j81_points_225_and_318_have_original_critical_grids_and_were_already_inside_the_true_finite_roster'];ns='RectangularH3.Backwards107.YearEnd.ExactEqualStockHitDec28.'
 with(B/'lean.lock').open('ab')as lk:
  while True:
   fcntl.flock(lk,fcntl.LOCK_EX)
   if int(re.search(r'MemAvailable:\s*(\d+)',P('/proc/meminfo').read_text())[1])>=7500000 and shutil.disk_usage(D).free>=800*1048576:break
   fcntl.flock(lk,fcntl.LOCK_UN);time.sleep(11)
  v.mkdir();(v/'physical.path').write_text(':'.join(pp)+'\n');a=v/'CheckActualBothBanksAtJ81.lean';a.write_text('import '+n+'\n'+'\n'.join('#check @'+ns+k+'\n#print axioms '+ns+k for k in decls)+'\n');obj=v/(n+'.olean');le=['lean','-j1','-M5200','-DwarningAsError=true','-Ddebug.skipKernelTC=false'];out={};resource.setrlimit(resource.RLIMIT_FSIZE,(67108864,67108864))
  for key,cmd in [('strict',le+['-o',str(obj),s.name]),('type-3axioms',le+[str(a)]),('independentK',['leanchecker','-v',n])]:
   ts=time.monotonic();f=v/(key+'.log');
   with f.open('xb')as h:z=S.run(['timeout','240',*cmd],cwd=D,env=env,stdout=h,stderr=S.STDOUT)
   bb=f.read_bytes();out[key]={'seconds':round(time.monotonic()-ts,3),'exit':z.returncode,'sha256':H(bb)};(v/'checks.json').write_text(json.dumps(out,indent=2)+'\n');print(key,out[key],flush=True)
   if z.returncode:print(bb[-2200:].decode(),flush=True);sys.exit(z.returncode)
   assert not any(k in bb for k in [b'sorryAx',b'error:',b'PANIC']);
   if key=='type-3axioms': assert all((ns+z).encode()in bb for z in decls);assert {x.strip()for t in re.findall(r'depends on axioms:\s*\[([^\]]*)\]',bb.decode())for x in t.split(',')}<={'propext','Classical.choice','Quot.sound'}
   if key=='independentK':assert ('replaying '+n).encode()in bb
  z=dict(module=n,checks=out,source=H(s.read_bytes()),raw=H(obj.read_bytes()),decls=[ns+x for x in decls],new_global_input=False,full_offline=False);(D/'accepted.json').write_text(json.dumps(z,indent=2)+'\n')

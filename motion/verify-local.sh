#!/bin/bash
set -eu
cd "$(dirname "$0")/src"
[ ! -e ../obj ] || { echo "Use an empty extraction"; exit 1; }
mkdir ../obj ../log
[ "$#" -gt 0 ] || set -- ErdosGeometry101
lean --version | grep -F "4.33.1"
export LEAN_PATH="$(realpath ../obj):$(find "$PWD/../pins/.lake/packages" -type d -path "*/.lake/build/lib/lean" | paste -sd:)"
python3 -u - "$@" <<'PY'
import pathlib,re,sys,subprocess
P=pathlib.Path
todo=set()
def locate(m):
 f=P(*(m+'.lean').split('.')[:-1]).with_suffix('.lean')
 o=P('../obj',*m.split('.')).with_suffix('.olean')
 if '.' in m:
  orig=f;assert orig.is_file()
  if not f.exists():
   f.parent.mkdir(parents=True,exist_ok=True)
   f.write_bytes(orig.read_bytes())
  assert orig.read_bytes()==f.read_bytes()
  o.parent.mkdir(parents=True,exist_ok=True)
 return f,o
def build(m):
 if m in todo:return
 todo.add(m)
 f,o=locate(m)
 if not f.exists():
  print('missing',m);sys.exit(2)
 names=[x.replace('«','').replace('»','') for x in re.findall(r'^(?:public )?import\s+(\S+)',f.read_text(),re.M) if x.split('.')[0] not in ['Mathlib','Std','Init','Lean','Batteries']]
 for k in names: build(k)
 if o.exists() and P('../log',f.stem+'.txt').exists() and b'error:' not in P('../log',f.stem+'.txt').read_bytes() and o.stat().st_mtime>max([f.stat().st_mtime]+[locate(k)[1].stat().st_mtime for k in names]):return
 print('building',m)
 r=subprocess.run(['lean','-j1','-DwarningAsError=true','-o',str(o),str(f)],stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
 P('../log',f.stem+'.txt').write_bytes(r.stdout)
 if r.returncode:
  print(r.stdout.decode()[:3500]);sys.exit(r.returncode)
for m in sys.argv[1:]: build(m)
print("strict finished",len(todo),"names",sys.argv[1:])
PY



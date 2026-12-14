from pathlib import Path as P
import hashlib,re
src=P('src')
obj=P('obj')
def sha(p):
 return hashlib.sha256(p.read_bytes()).hexdigest()
def imports(p):
 return [i.replace('«','').replace('»','') for i in re.findall(r'^(?:public )?import\s+(\S+)',p.read_text(),re.M) if i.split('.')[0] not in ('Std','Init','Lean','Batteries','Mathlib')]
done={}
order=[]
def add(m):
 if m in done:return
 f=P(src,*m.split('.')).with_suffix('.lean')
 o=P(obj,*m.split('.')).with_suffix('.olean')
 log=P('log',f.stem+'.txt')
 assert o.stat().st_mtime_ns >= f.stat().st_mtime_ns and b'error:' not in log.read_bytes(), (f,o)
 for k in imports(f):
  add(k)
  assert o.stat().st_mtime_ns>=done[k], (m,k)
 done[m]=o.stat().st_mtime_ns
 order.append((m,sha(f),sha(o),sha(log)))
add('ErdosGeometry101')
assert order[-1][0]=='ErdosGeometry101'
P('audit/current.tsv').write_text('module\tsource_sha256\tobject_sha256\tdiagnostics_sha256\n'+''.join('\t'.join(r)+'\n' for r in order))
P('audit/order.txt').write_text(''.join(k+'\n' for k in done))
print('checked source and object freshness',len(done),sha(P('audit/current.tsv')))

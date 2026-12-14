from pathlib import Path as P
import re,hashlib,sys
def hash(p):return hashlib.sha256(p.read_bytes()).hexdigest()
root=P('src')
pin=P(sys.argv[1] if len(sys.argv)>1 else 'mathlock')
source=pin/'FormalConjectures/ErdosProblems/101.lean'
assert hash(source)=='1b7c8c49cb8dc15756ab15a59bda45f9b13e11befa3162e47b41126238b0dc25'
spec=(root/'EntrySpec101.lean').read_text()
end=(root/'ErdosGeometry101.lean').read_text()
defn=spec[spec.index('namespace Erdos101'):spec.rindex('end Erdos101')].strip()
statement=end[end.index('theorem erdos_101'):end.index(':=')].strip()
assert source.read_text().count(defn)==1
assert source.read_text().count(statement+' :=')==1
assert end.count('namespace Erdos101')==1
print('FormalConjectures 9097e2f90e66d2f6244209cb1c07f7120d17ec53')
print(hash(source),'FormalConjectures/ErdosProblems/101.lean')
print('literal match for definition and exact statement, modulo theorem attributes')
print(defn)
print(statement)
for mod in ['Data/Set/Triplewise','Data/Sym/Sym2','Geometry/2d','Geometry/Metric','Logic/Equiv/Fin/Rotate']:
 path=P('FormalConjecturesForMathlib')/(mod+'.lean')
 f=root/path
 if not f.exists():f=root/f.name
 assert f.read_bytes()==(pin/path).read_bytes(),path
 print(hash(f),path)

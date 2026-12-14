import SpurBox101
namespace Array101.Spur
open Classical Lean.Grind Array101.Hol Array101.OrderCut Array101.Band
open Array101.Abel (cntSplit selected)
noncomputable section
set_option maxHeartbeats 1100000
variable {V E K I:Type} [Field K] {s:List V} {t l:List E} {a b c:E→V}
  {x y:V→K} {R:K} {n d k M N:Nat} {r:List I} {u v w:I→K}
  {f g:E→I→K} {F G:V→I→K}
open Aperture101.Motion Aperture101.Meridian
open CapAD101 (Quad)
open Array101.Sail (pick)
variable {u₀ v₀ x₀ y₀:K} {A B:Jet K}

inductive Power | I | X | Y | XX | XY | YY
inductive Part | I | U | V | M | N | UU | UV | VV

abbrev Key := Part × Power

def powers:List Power:=[.I,.X,.Y,.XX,.XY,.YY]
def atoms:List Part:=[.I,.U,.V,.M,.N,.UU,.UV,.VV]
def keys := Abel.box atoms powers

theorem all_keys (p:Key):p∈keys:=by
  rcases p with ⟨i,j⟩
  apply Abel.mem_box.mpr
  exact ⟨by cases i <;> simp [atoms],by cases j <;> simp [powers]⟩

theorem key_count:keys.length=48:=rfl

def block (x y:K):Power→K
  | .I=>1 | .X=>x | .Y=>y | .XX=>x*x | .XY=>x*y | .YY=>y*y

def node (J:Jet K):Part→K
  | .I=>1 | .U=>J.dx | .V=>J.dy | .M=>J.ax | .N=>J.ay
  | .UU=>J.dx*J.dx | .UV=>J.dx*J.dy | .VV=>J.dy*J.dy

def mon (x y:K) (J:Jet K) (i:Key):=node J i.1*block x y i.2

def rX (x:K):Power→K
  | .I=>x | .X=> -1 | _=>0

def sY (y:K):Power→K
  | .I=>y | .Y=> -1 | _=>0

def rr (x:K):Power→K
  | .I=>x*x | .X=> -2*x | .XX=>1 | _=>0

def ss (y:K):Power→K
  | .I=>y*y | .Y=> -2*y | .YY=>1 | _=>0

def rs (x y:K):Power→K
  | .I=>x*y | .X=> -y | .Y=> -x | .XY=>1 | _=>0

def dual (x y:K) (J:Jet K) (p:Key):K :=
  let i:=p.2
  match p.1 with
  | .I=>0
  | .U=>ss y i*J.ax-rs x y i*J.ay+2*J.dy*(rX x i*J.dy-sY y i*J.dx)
  | .V=>rr x i*J.ay-rs x y i*J.ax-2*J.dx*(rX x i*J.dy-sY y i*J.dx)
  | .M=>rs x y i*J.dy-ss y i*J.dx
  | .N=>rs x y i*J.dx-rr x i*J.dy
  | .UU=>2*sY y i*J.dy
  | .UV=> -2*(rX x i*J.dy+sY y i*J.dx)
  | .VV=>2*rX x i*J.dx

theorem pair_left (x y:K) (A:Jet K) (z w:K) (B:Jet K):
    pair x y A z w B=dot keys (dual z w B) (mon x y A):=by
  simp only [keys,Abel.box,atoms,powers,List.flatMap_cons,List.flatMap_nil,List.map_cons,List.map_nil,
    List.cons_append,List.nil_append,dot,dual,mon,node,block,rX,sY,rr,ss,rs,pair,cross]
  grind

theorem swap (x y:K) (A:Jet K) (z w:K) (B:Jet K):
    pair x y A z w B= -pair z w B x y A:=by
  unfold pair cross;grind

theorem neg (l:List I) (f g:I→K):dot l (fun i=> -f i) g= -dot l f g:=by
  induction l with
  | nil=>rw [dot,dot];grind
  | cons a l ih=>rw [dot,dot,ih];grind

theorem pair_right (x y:K) (A:Jet K) (z w:K) (B:Jet K):
    pair x y A z w B=dot keys (fun i=> -dual x y A i) (mon z w B):=by
  rw [swap,pair_left,neg]

end
end Array101.Spur
#print axioms Array101.Spur.pair_left
#print axioms Array101.Spur.pair_right

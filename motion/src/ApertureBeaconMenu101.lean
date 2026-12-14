import ApertureBeaconCloud101
/- A single finite algebraic dictionary works on all fully unrolled subpatterns of an arbitrary fixed finite register. -/
namespace Aperture101.Motion
open Lean.Grind Classical Germ Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {K V I : Type} [Field K] {S T U : K→Prop} {x y z w a b c d e u v i j : K}
  {l r : List K} {k m n : Nat}

namespace Beacon
open Ridge Ridge.Hull Meridian
open Ridge.Compression (Mode Fits)
open Array101.Swift (Pen Know)
open CapAD101 (Quad)
open Array101.Harp (Scalar)
open Net (Shines)
variable {s:List V} {t:List (Quad V)} {X Y Z:V→K} {W:Quad V→K×K} {p q f:V} {e:Quad V}
variable {P Q:Pen K} {G:Pen K→V→K} {A:Ultra}

variable {XX YY ZZ UU VV:Nat→V→K} {WW SS:Nat→Quad V→K×K}
open Array101.Reed (compatible)


variable {T₀:Nat→List (Quad V)} {t':List (Quad V)} {f₀:Nat→K} {L:Nat→List K}

def shelf (L:Nat→List K) (n:Nat):List K:=
  ((List.range (n+1)).flatMap L).filter (fun i=>decide (Algebraic K i))

def PricedBy (l:List K) (t:List (Quad V)) (X:V→K):Prop:=
  ∃Z,Tagged t X Z (fun x=>x∈l)

theorem listed (ch:Unramified K) (h:Library S) (p:Listed S L)
    (a:Algebraic (Cloud free K) (mk free f₀)):
    free.p (fun n=>f₀ n∈shelf L n):=by
  obtain ⟨x,v,b⟩:=grounded a
  obtain ⟨k,u⟩:=p (in_library ch h v)
  have q:free.p (fun n=>k≤n):=free.tails ⟨k,fun _ m=>m⟩
  apply free.more (free.both b q)
  intro n m
  rw [m.1]
  exact List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨k,List.mem_range.mpr
    (Nat.lt_succ_of_le m.2),u⟩,decide_eq_true v⟩

theorem collected (ch:Unramified K) (h:Library S) (p:Listed S L)
    (g:free.p (fun n=>Shines t (XX n) (YY n) (WW n)))
    (z:free.p (fun n=>Hull.Full t (XX n) (YY n) (WW n))):
    free.p (fun n=>PricedBy (shelf L n) t (XX n)):=by
  obtain ⟨a,b,u⟩:=universal ch g z
  have m:free.p (fun n=>∀e∈t,∀i j k:Role,
      charge (XX n) (a n) (name i e) (name j e) (name k e)∈shelf L n):=by
    apply every t
    intro e d
    apply role_all;intro i;apply role_all;intro j;apply role_all;intro k
    exact listed ch h p (f₀:=fun n=>charge (XX n) (a n) (name i e) (name j e) (name k e))
      (u.2 e d i j k)
  exact free.more m (fun n f=>⟨a n,b n,f⟩)

omit [Field K] in
theorem freeze (l:List I) (z:Nat→List I) (q:∀n,z n⊆l):
    ∃f:List I,free.p (fun n=>z n⊆f ∧ f⊆z n):=by
  let f:=l.filter (fun i=>decide (free.p (fun n=>i∈z n)))
  have e:free.p (fun n=>∀i∈l,i∈z n↔i∈f):=by
    apply every
    intro i m
    rcases free.side (fun n=>i∈z n) with a|a
    · have p:i∈f:=List.mem_filter.mpr ⟨m,decide_eq_true a⟩
      exact free.more a (fun _ k=>⟨fun _=>p,fun _=>k⟩)
    have p:i∉f:=by
      intro j
      have b:free.p (fun n=>i∈z n):=of_decide_eq_true (List.mem_filter.mp j).2
      exact free.no (free.more (free.both a b) (fun _ y=>y.1 y.2))
    exact free.more a (fun _ k=>⟨fun u=>False.elim (k u),fun u=>False.elim (p u)⟩)
  exact ⟨f,free.more e (fun n h=>⟨fun i m=>(h i (q n m)).mp m,
    fun i m=>(h i (List.mem_filter.mp m).1).mpr m⟩)⟩

theorem restrict_scalar (p:t'⊆t) (q:Scalar t X Z):Scalar t' X Z:=by
  obtain ⟨a,b,h⟩:=q
  exact ⟨a,b,fun _ m=>h _ (p m)⟩

theorem insensitive (p:t'⊆t) (j:t⊆t') (q:Hull.Full t X Y W):Hull.Full t' X Y W:=by
  rintro r ⟨a,w⟩
  obtain ⟨Z,h,s,z⟩:=q r ⟨a,fun _ m=>w _ (j m)⟩
  exact ⟨Z,restrict_scalar p h,restrict_scalar p s,restrict_scalar p z⟩

theorem shared (ch:Unramified K) (h:Library S) (p:Listed S L) (q:∀n,T₀ n⊆t)
    (g:∀n,Shines (T₀ n) (XX n) (YY n) (WW n))
    (z:∀n,Hull.Full (T₀ n) (XX n) (YY n) (WW n)):
    ∃n,PricedBy (shelf L n) (T₀ n) (XX n):=by
  obtain ⟨u,e⟩:=freeze _ T₀ q
  have m:=collected (XX:=XX) (YY:=YY) (WW:=WW) (t:=u) ch h p
    (free.more e (fun n a _ j=>g n _ (a.2 j)))
    (free.more e (fun n a=>insensitive a.2 a.1 (z n)))
  obtain ⟨n,a,f,b,c⟩:=Ultra.exists_at (free.both e m)
  exact ⟨n,f,b,fun i j=>c i (a.1 j)⟩

theorem pool [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
    (cp:Supremum K) (t:List (Quad V)):
    ∃l:List K, (∀x∈l,Algebraic K x) ∧
      ∀t'⊆t,∀X Y W,Shines t' X Y W→Hull.Full t' X Y W→PricedBy l t' X:=by
  obtain ⟨S,h,_⟩:=inventory cp free (fun _=>[])
  obtain ⟨L,p⟩:=h.2.2
  apply Classical.byContradiction;intro no
  have m:∀n,∃u:List (Quad V),∃X Y W, u⊆t ∧ Shines u X Y W ∧
      Hull.Full u X Y W ∧ ¬PricedBy (shelf L n) u X:=by
    intro n;apply Classical.byContradiction;intro w
    refine no ⟨shelf L n,fun _ k=>of_decide_eq_true (List.mem_filter.mp k).2,?_⟩
    intro u a x y z g b
    exact Classical.byContradiction (fun l=>w ⟨u,x,y,z,a,g,b,l⟩)
  let T:=fun n=>choose (m n)
  let X:=fun n=>choose (choose_spec (m n))
  let Y:=fun n=>choose (choose_spec (choose_spec (m n)))
  let W:=fun n=>choose (choose_spec (choose_spec (choose_spec (m n))))
  have d:=fun n=>choose_spec (choose_spec (choose_spec (choose_spec (m n))))
  obtain ⟨n,k⟩:=shared (t:=t) (T₀:=T) (XX:=X) (YY:=Y) (WW:=W) (characteristic K) h p
    (fun n=>(d n).1) (fun n=>(d n).2.1) (fun n=>(d n).2.2.1)
  exact (d n).2.2.2 k

end Beacon
end
end Aperture101.Motion

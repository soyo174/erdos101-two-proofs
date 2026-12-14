import HeronSpan101
namespace Array101.Heron
open Array101.Wave Array101.Bird
open Array101.Abel (charge box mem_box box_length selected)
open Array101.Sail Array101.Affinity
open Lean.Grind Classical Array101.Hol Array101.Band
open CapAD101 (Quad)
open Aperture101 Aperture101.Germ Aperture101.Meridian Aperture101.Glint
open Array101.Hol.Physical (Barrier Cages sides)
open CapVal101 CapViewAD101
open Aperture101.Net (dots)
open Aperture101.Motion
open Aperture101.Trace Aperture101.Drift Array101.Swift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1200000
variable {V K : Type} [Field K]
  {s : List V} {t l : List (Quad V)} {a b c : Quad V → V} {x y : V → K}
  {w : Quad V → K×K} {R : K} {n d k I J B : Nat}
  {A:Ultra} {X Y:Nat→V→K} {W:Nat→Quad V→K×K}
  {e f:Quad V} {i j:Role} {p q r:V}
  {S:K→Prop} {D P:Pen K}


def Secant (S:K→Prop) (D:Pen K) (w:Quad V→K×K) (e:Quad V):Prop :=
  ∃α β:K,(α≠0∨β≠0) ∧
    ∀P:Pen K,P.quiet S→ α*P (D (w e).1)+β*P (D (w e).2)=0

def Leads (S:K→Prop) (D:Pen K) (x:V→K) (w:Quad V→K×K) (e:Quad V) (i:Role):Prop:=
  ∀P:Pen K,P.quiet S→P (D (w e).1)*x (name i e)+P (D (w e).2)=0→
    P (D (w e).1)=0 ∧ P (D (w e).2)=0

def Side (S:K→Prop) (D:Pen K) (x:V→K) (w:Quad V→K×K) (k:Nat) (e:Quad V):Prop:=
  Leads S D x w e (spinRole k .A) ∧ Leads S D x w e (spinRole k .B)

theorem choose_side (m:Secant S D w e) (apart:∀i j:Role,i≠j→x (name i e)≠x (name j e)):
    Side S D x w 0 e ∨ Side S D x w 2 e:=by
  obtain ⟨u,v,h,f⟩:=m
  have g (i:Role) (d:u≠v*x (name i e)):Leads S D x w e i:=by
    intro P q l
    have a:=f _ q
    have b:(u-v*x (name i e))*P (D (w e).1)=0:=by grind
    grind
  have one (a b:Role) (n:a≠b) (m:u=v*x (name a e)):u≠v*x (name b e):=by
    intro k
    have c:=apart a b n
    have j:v*(x (name a e)-x (name b e))=0:=by grind
    grind
  by_cases a:u=v*x (name .A e)
  · exact .inr ⟨g .C (one _ _ (by simp) a),g .D (one _ _ (by simp) a)⟩
  by_cases b:u=v*x (name .B e)
  · exact .inr ⟨g .C (one _ _ (by simp) b),g .D (one _ _ (by simp) b)⟩
  exact .inl ⟨g .A a,g .B b⟩

theorem majority (m:∀e∈t,Secant S D w e)
    (apart:∀e∈t,∀i j:Role,i≠j→x (name i e)≠x (name j e)):
    ∃k:Nat,∃l:List (Quad V),l.Sublist t ∧ t.length≤2*l.length ∧
      ∀e∈l,Side S D x w k e:=by
  let a:=Side S D x w 0
  have v:=Abel.cntSplit t a
  by_cases z:t.length≤2*count t a
  · exact ⟨0,select t a,List.filter_sublist,z,fun _ h=>(select_in h).2⟩
  refine ⟨2,select t (fun e=>¬a e),List.filter_sublist,
    (show t.length≤2*count t (fun e=>¬a e) by omega),?_⟩
  intro e h
  obtain ⟨he,n⟩:=select_in h
  exact (choose_side (m _ he) (apart _ he)).resolve_left n

theorem Wings.of (g:Diagram s t x y w)
    (apart:∀e∈t,∀i j:Role,i≠j→x (name i e)≠x (name j e))
    (own:∀p∈s,S (x p) ∧ S (y p)) (base:Base S) (he:e∈t):
    S (w e).1 ∧ S (w e).2:=by
  obtain ⟨u,a⟩:=g e he .A
  obtain ⟨v,b⟩:=g e he .B
  exact Wren.slope_in base (apart e he .A .B (by simp)) a b
    (own _ u).1 (own _ u).2 (own _ v).1 (own _ v).2

theorem ray {x₀ y₀ s₀ t₀:K} (e:y₀=s₀*x₀+t₀) (dx:P x₀=0) (ds:P s₀=0) :
    P (D y₀)=s₀*P (D x₀)+P (D s₀)*x₀+P (D t₀):=by
  rw [D.along e,P.add,P.add,P.mul,P.mul,dx,ds];grind


structure Window (S:K→Prop) (D:Pen K) (s:List V) (t:List (Quad V))
    (x y:V→K) (w:Quad V→K×K):Prop where
  base:Base S
  diagram:Diagram s t x y w
  own:∀p∈s,S (x p) ∧ S (y p)
  rank:∀e∈t,Secant S D w e
  apart:∀e∈t,∀i j:Role,i≠j→x (name i e)≠x (name j e)
  slope:∀e∈t,∀f∈t,∀r,attends e r→attends f r→e≠f→(w e).1≠(w f).1

theorem Window.ray_at (g:Window S D s t x y w) (q:P.quiet S)
    (he:e∈t) (i:Role):
    P (D (y (name i e)))=(w e).1*P (D (x (name i e)))+P (D (w e).1)*x (name i e)+P (D (w e).2):=
  ray (g.diagram e he i).2 (q (g.own _ (g.diagram e he i).1).1)
    (q (Wings.of g.diagram g.apart g.own g.base he).1)

def vanishes (D P:Pen K) (x y:V→K) (p:V):=P (D (x p))=0 ∧ P (D (y p))=0

theorem Window.cross (g:Window S D s t x y w) (q:P.quiet S)
    (he:e∈t) (k:Leads S D x w e i) (a:vanishes D P x y (name i e)) (j:Role):
    P (D (y (name j e)))=(w e).1*P (D (x (name j e))):=by
  obtain ⟨u,v⟩:=a
  have h:=g.ray_at q he i
  obtain ⟨m,n⟩:=k P q (by grind)
  rw [g.ray_at q he j,m,n];grind

theorem Window.common (g:Window S D s t x y w) (m:l.Sublist t)
    (side:∀e∈l,Side S D x w k e) (_he:e∈l) (quiet:P.quiet S)
    (a:vanishes D P x y (pick k .A e)) (b:vanishes D P x y (pick k .B e))
    (z:shared l (pick k .A) (pick k .B) (pick k .C) e r):vanishes D P x y r:=by
  obtain ⟨u,hu,v,hv,i,j,y₁,y₂,d⟩:=z
  rw [i] at a
  rw [j] at b
  have h:=g.cross quiet (m.subset hu) (side u hu).1 a (spinRole k .C)
  have h':=g.cross quiet (m.subset hv) (side v hv).2 b (spinRole k .C)
  unfold pick at y₁ y₂
  rw [y₁] at h
  rw [y₂] at h'
  have ne:=g.slope u (m.subset hu) v (m.subset hv) r
    (y₁ ▸ chosen (spinRole k .C) u) (y₂ ▸ chosen (spinRole k .C) v) d
  have o:((w u).1-(w v).1)*P (D (x r))=0:=by grind
  unfold vanishes;grind

end
end Array101.Heron

#print axioms Array101.Heron.Window.common
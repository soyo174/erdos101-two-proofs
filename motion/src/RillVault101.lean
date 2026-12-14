import RillWrap101
namespace Array101.Rill
open Array101.Sail
open Lean.Grind Classical Array101.Hol Array101.OrderCut Array101.Band
open CapAD101 (Quad)
open Aperture101 Aperture101.Germ Aperture101.Meridian Aperture101.Glint
open Array101.Hol.Physical (Barrier Cages sides)
open CapVal101 CapViewAD101
open Aperture101.Net (dots)
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1200000
variable {V K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K]
  {s : List V} {t l : List (Quad V)} {a b c j : Quad V → V} {x y : V → K}
  {w : Quad V → K×K} {R δ : K} {n d k I J B : Nat}
  {A:Ultra} {X Y:Nat→V→K} {W:Nat→Quad V→K×K} {H:Signal K}
  {e f:Quad V} {i o:Role}
variable {m M N:Nat}

def Source (V:Type) (R:K) (k d:Nat) (H:Signal K) :=
  ∀I N:Nat,0<I→∃t:List (Quad V),∃x y w X Y W δ,
    N<t.length ∧ Spray Germ.free R H d I t x y w X Y W ∧ ∀e∈t,x (pick k .D e)=δ

def Rescue (V:Type) (R:K) (k D:Nat) (H:Signal K) :=
  ∀m Q:Nat,0<m→∀F:List (K×K)→List K,(∀L,L.length≤D*m→(F L).length≤Q)→
    ∀ε:K,0<ε→∀n:Nat,∃s:List V,∃t:List (Quad V),∃x y w L i δ,
      n≤i ∧ kit k m D R x y w s t L F ∧
      ∀e∈t,Box ε (x (pick k .D e)-δ) ∧ shinesOn H i x w e

theorem vault (law:Abel.NoCode V K) (bar:Barrier V K) (cp:Supremum K)
    (dp:0<d) (src:Source V R k d H): ∃D:Nat,0<D ∧ Rescue V R k D H :=by
  obtain ⟨M,high⟩:=crown law bar cp k R d dp
  refine ⟨width d M,by unfold width;omega,?_⟩
  intro m Q mp F size ε ep n
  let I:=price (span d)+m*m*(peak d*2)+1
  obtain ⟨N,c⟩:=Rill.choice law bar cp k R (d*peak d) Q
  obtain ⟨t,x,y,w,X,Y,W,δ,big,p,fix⟩:=src I (peak d*N) (by unfold I;omega)
  have tp:0<t.length:=by omega
  obtain ⟨s,l,r,l₀,rb,_,sp,nd,g,mem,view⟩:=high p tp (by unfold I;omega)
  have q:t.length≤peak d*l.length:=Nat.le_trans g (by rw [Nat.pow_two];exact view.den)
  have lt:N≤l.length:=Nat.le_of_lt (Nat.lt_of_mul_lt_mul_left (Nat.lt_of_lt_of_le big q))
  have local₀:=c lt ((tide p).cut l₀ q) (δ:=δ) (fun _ h=>fix _ (l₀.subset h))
  have hε:Germ.free.p (fun i=>∀e∈t,Box ε (X i (pick k .D e)-δ)):=by
    refine every _ (fun i e=>Box ε (X i (pick k .D e)-δ)) ?_
    intro e h
    have y:=(tide p).axis _ h (spinRole k .D)
    rw [←fix _ h]
    exact y _ ep
  obtain ⟨i,G,Y₀,⟨s',r',_,L₀⟩,ni⟩:=Ultra.exists_at
    (Germ.free.both local₀ (Germ.free.both hε (Germ.free.both p.native_chart (Germ.free.tails (P:=fun i=>n≤i) ⟨n,fun _ a=>a⟩))))
  let deck:=file l (pick k .D) y m
  have keep (i:Role):known s l (pick k i):=fun _ h=>mem _ _ (l₀.subset h)
  have ax (e) (h:e∈l):x (pick k .D e)=δ:=fix _ (l₀.subset h)
  have pay (v:V):(deck v).length≤M*m:=
    Nat.le_trans (file_size (keep _) view.four ax mp _) (Nat.le_trans
      (Nat.mul_le_mul_left m rb) (Nat.le_of_eq (Nat.mul_comm ..)))
  obtain ⟨U,u,den,ok⟩:=G (fun v=>F ((deck v).map (sky (X i) (Y i)))) (fun v=>size _
    (by rw [List.length_map];exact Nat.le_trans (pay _) (Nat.mul_le_mul_right _ (by unfold width;omega))))
  have small (q):I*(block l w q).length≤s.length^2:=by
    refine Nat.le_trans (Nat.mul_le_mul_left _ ?_) (Nat.le_trans (p.thin q) g)
    refine (nd.sublist (sub.trans l₀)).length_le_of_subset ?_
    exact fun e h=>picked.mpr ⟨l₀.subset (select_in h).1,(select_in h).2⟩
  have apart (r:Role) (q:r≠.D):Sail.split l (pick k r) (pick k .D) x:=
    fun _ h=>disjoint_at p.sample.gap (spin_ne k q) _ (l₀.subset h)
  obtain ⟨Z,z,f⟩:=pages view sp (nd.sublist l₀) (keep _) (keep _) (keep _) (keep _)
    ((chart p k).cut l₀) (apart _ (by simp)) (apart _ (by simp)) ax u den mp rb small (by unfold I;omega)
  have jt:=z.trans (u.trans l₀)
  obtain ⟨s₀,L,jk⟩:=equip (F:=F) r' jt m mp f pay (fun v _ h=>matching v h)
    (fun _ h=>ok _ (z.subset h))
  exact ⟨s₀,Z,_,_,_,L,i,δ,ni,jk,fun e h=>⟨Y₀ _ (jt.subset h),L₀ _ (jt.subset h)⟩⟩

def inclined (V:Type) (k:Nat) (H:Signal K) (δ:K) :=
  ∀(n:Nat) (x:V→K) (w:Quad V→K×K) (e:Quad V),shinesOn H n x w e →
    Box (tiny K n) (x (pick k .D e)-δ)

theorem focused (law:Abel.NoCode V K) (bar:Barrier V K) (cp:Supremum K)
    (src:Flow V R d H) (g:inclined V k H δ):∃D:Nat,0<D ∧ Rescue V R k D H:=by
  obtain ⟨J,jp,r⟩:=Glint.spray cp src
  refine vault law bar cp jp ?_
  intro I N ip
  obtain ⟨t,x,y,w,X,Y,W,z,p⟩:=r I N ip
  refine ⟨t,x,y,w,X,Y,W,δ,z,p,?_⟩
  intro e h
  have v:Follows Germ.free (fun n=>X n (pick k .D e)) δ:=by
    intro ε ep
    refine Germ.free.more (Germ.free.both p.native_chart
      ((tiny_follows (A:=Germ.free) cp) ε ep)) ?_
    rintro i ⟨⟨_,_,_,f⟩,q⟩
    have a:=g i (X i) (W i) e (f _ h)
    unfold Box at *
    grind
  exact same_limit ((tide p).axis _ h _) v rfl

end
end Array101.Rill
#print axioms Array101.Rill.vault
#print axioms Array101.Rill.focused

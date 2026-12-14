import AperturePocket101
/- The two triangular coordinate substitutions preserve polynomial nontriviality, at a fixed degree cost. -/
namespace Aperture101.Motion
open Lean.Grind Classical Germ Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {K V I : Type} [Field K] {S T U : K→Prop} {x y z w a b c d e u v i j : K}
  {l r : List K} {k m n : Nat}

namespace Ridge
open Array101.Sail Meridian
open CapAD101 (Quad)
open Glint
open CapVal101 CapViewAD101
open Array101.OrderCut hiding pick
open Array101.Hol
open Array101.Hol.Physical (Cages Barrier)
open Array101.Abel (NoCode)
open Array101.Reed (Height Distant compatible)
open Array101.Wave (Strong Lift)
open Array101.Harp (Frame Linear toll rent dot unit)
open Net (rad rad_box)
variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
  {s:List V} {t l₁:List (Quad V)} {X Y:V→K} {W:Quad V→K×K} {e₁:Quad V}
  {R L δ ε η:K} {N D B J:Nat} {F G:ChartCoef K}
  {Y₀:V→Fin (m+1)→K} {σ₀ τ₀:Quad V→Fin (m+1)→K}
  {p₀:Fin (m+1)→K} {f₀:(Fin (m+1)→K)→K}
  {ι κ:Type}

variable {W₀:Quad V→K×K} {U₀ V₀:V→K} {ρ:K} {H:Nat}
  {p q:Nat→V} {E L₀:Nat→List (Quad V)} {e f:Nat→Quad V} {o i₀ j₀:Role}
variable {A:Album V K}
variable {r:Tests V K}
open Array101.Reed (tuple debit short)
variable {M:Motor K} {α β γ:K} {ξ:Fin 7→K}


def span7:List (Fin 7):=[0,1,2,3,4,5,6]
theorem seven_mem :∀i:Fin 7,i∈span7:=by decide
theorem seven_nd :span7.Nodup:=by decide
def point7 (x y z c d s t:K) (i:Fin 7):K:=match i.val with
  | 0=>x
  | 1=>y
  | 2=>z
  | 3=>c
  | 4=>d
  | 5=>s
  | _=>t

def degree (n:Nat):Nat:=7*(n*2)+1

def back (a b c α:K) (M:Motor K) (x:Fin 7→K):List K:=
  [x 0,x 1,x 2,c⁻¹*(α⁻¹*x 3+M.m₀ (x 5) (x 6)),c⁻¹*(α⁻¹*x 4+M.b₀ (x 5) (x 6)),
    a+c⁻¹*x 5,b+c⁻¹*x 6]

section
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

theorem tint_speed (M:Motor K) :
    Tint 2 (fun x:Fin 7→K=>M.m₀ (x 5) (x 6)) ∧
    Tint 2 (fun x:Fin 7→K=>M.b₀ (x 5) (x 6)):=by
  have p:=Tint.coord (K:=K) (5:Fin 7)
  have q:=Tint.coord (K:=K) (6:Fin 7)
  have v:Tint 1 (fun x:Fin 7→K=>M.d-x 5*M.b):=
    (Tint.lit _).sub (p.mul (Tint.lit (n:=0) M.b))
  unfold Motor.m₀ Motor.b₀
  exact ⟨((Tint.lit _).sub (p.mul (Tint.lit (n:=1) M.a))).sum (v.mul p) |>.sum
      (q.mul ((Tint.lit _).sum (p.mul (Tint.lit (n:=0) M.j)))),
    ((Tint.lit _).sub (p.mul (Tint.lit (n:=1) M.p))).sum (v.mul q) |>.sum
      ((q.mul (Tint.lit (n:=0) M.j)).mul q)⟩

theorem back_tint (a b c α:K) (M:Motor K) (n:Nat) (F:ChartCoef K):
    Tint (7*(n*2)) (fun x=>script n F (back a b c α M x)):=by
  apply Mast.tint_list n F [fun x:Fin 7→K=>x 0,fun x=>x 1,fun x=>x 2,
    fun x=>c⁻¹*(α⁻¹*x 3+M.m₀ (x 5) (x 6)),fun x=>c⁻¹*(α⁻¹*x 4+M.b₀ (x 5) (x 6)),
    fun x=>a+c⁻¹*x 5,fun x=>b+c⁻¹*x 6]
  intro g h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (Tint.coord _).raise (by decide)
  · exact (Tint.coord _).raise (by decide)
  · exact (Tint.coord _).raise (by decide)
  · exact ((((Tint.coord _).raise (by decide : 1≤2)).scale α⁻¹).sum (tint_speed M).1).scale c⁻¹
  · exact ((((Tint.coord _).raise (by decide : 1≤2)).scale α⁻¹).sum (tint_speed M).2).scale c⁻¹
  all_goals exact (Tint.lit _).sum (((Tint.coord _).raise (by decide : 1≤2)).scale c⁻¹)

def stamp (a b c α:K) (M:Motor K) (x y z u v s t:K):Fin 7→K:=
  point7 x y z (α*(u*c-M.m₀ ((s-a)*c) ((t-b)*c)))
    (α*(v*c-M.b₀ ((s-a)*c) ((t-b)*c))) ((s-a)*c) ((t-b)*c)

theorem bounced (a b:K) (M:Motor K) (cp:c≠0) (ap:α≠0) (x y z u v s t:K):
    back a b c α M (stamp a b c α M x y z u v s t)=[x,y,z,u,v,s,t]:=by
  have l (m:K):c⁻¹*(α⁻¹*(α*(u*c-m))+m)=u:=by
    have p:=Field.inv_mul_cancel cp
    rw [←Semiring.mul_assoc α⁻¹,Field.inv_mul_cancel ap]
    grind
  have g (m:K):c⁻¹*(α⁻¹*(α*(v*c-m))+m)=v:=by
    have p:=Field.inv_mul_cancel cp
    rw [←Semiring.mul_assoc α⁻¹,Field.inv_mul_cancel ap]
    grind
  have p:=Field.inv_mul_cancel cp
  change [x,y,z,c⁻¹*(α⁻¹*(α*(u*c-M.m₀ ((s-a)*c) ((t-b)*c)))+M.m₀ ((s-a)*c) ((t-b)*c)),
    c⁻¹*(α⁻¹*(α*(v*c-M.b₀ ((s-a)*c) ((t-b)*c)))+M.b₀ ((s-a)*c) ((t-b)*c)),
    a+c⁻¹*((s-a)*c),b+c⁻¹*((t-b)*c)]=_
  rw [l,g];congr 1;congr 1;congr 1;congr 1;congr 1;grind
end

theorem adjust (a b:K) (M:Motor K) (cp:c≠0) (ap:α≠0)
    (active:∃i∈ilist n 7,F i≠0):
    ∃G:ChartCoef K,(∃i∈ilist (degree n) 7,G i≠0) ∧
      ∀x y z u v s t:K,ink (degree n) span7 G (stamp a b c α M x y z u v s t)=
        script n F [x,y,z,u,v,s,t]:=by
  obtain ⟨G,h⟩:=(back_tint a b c α M n F).inked seven_mem
  have w (x y z u v s t:K):ink (degree n) span7 G (stamp a b c α M x y z u v s t)=
      script n F [x,y,z,u,v,s,t]:=by
    rw [degree,h,bounced a b M cp ap]
  refine ⟨G,?_,w⟩
  obtain ⟨x,p⟩:=ink_nonzero (n:=n) (f₄:=F) seven_nd active
  apply Classical.byContradiction
  intro no
  apply p
  change script n F [x 0,x 1,x 2,x 3,x 4,x 5,x 6]=0
  rw [← w]
  unfold ink
  apply script_zero
  rw [List.length_map]
  exact fun i m=>Classical.byContradiction (fun e=>no ⟨i,m,e⟩)

def shear (X Y:V→K) (a b c:K) (p:V):K:=(Y p-a*X p-b)*c
def recenter (W:Quad V→K×K) (a b c:K) (e:Quad V):K×K:=(((W e).1-a)*c,((W e).2-b)*c)
def magnify (W:Quad V→K×K) (c:K) (e:Quad V):K×K:=((W e).1*c,(W e).2*c)
def tip (U V₀:V→K) (a c:K) (p:V):K:=(V₀ p-a*U p)*c

def back_motor (M:Motor K) (a b c:K):Motor K:=
  let p:=M.p-M.b*c*b
  let r:=M.a-M.b*c*a-M.j*c*b
  let t:=M.i-M.j*c*a
  let j:=M.j*c
  ⟨p,M.q*c⁻¹-M.d*b+a*p+j*b*b,r,M.b*c,
    M.c*c⁻¹-M.d*a+a*r-b*t+a*j*b,M.d+a*M.b*c-2*b*j,t,j⟩

section
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

theorem restore (M:Motor K) (cp:c≠0) (p:u=M.X x ((y-a*x-b)*c))
    (q:(v-a*u)*c=M.Y x ((y-a*x-b)*c)):
    u=(back_motor M a b c).X x y ∧ v=(back_motor M a b c).Y x y:=by
  have h₂:(v-a*u)=c⁻¹*(M.Y x ((y-a*x-b)*c)):=by
    rw [←q]
    have:=Field.inv_mul_cancel cp;grind
  have e:v=a*u+c⁻¹*(M.Y x ((y-a*x-b)*c)):=by grind
  rw [e,p]
  clear p q e h₂
  unfold Motor.X Motor.Y back_motor Array101.Pearl.xfield Array101.Pearl.yfield
  have:=Field.inv_mul_cancel cp
  grind only

theorem return_display (cp:c≠0)
    (h:Mast.display s X (shear X Y a b c) U₀ (tip U₀ V₀ a c)):
    Mast.display s X Y U₀ V₀:=by
  obtain ⟨M,u⟩:=h
  exact ⟨back_motor M a b c,fun p h=>restore M cp (u p h).1 (u p h).2⟩

theorem compatible_change (a b c:K) (h:compatible t X U₀ V₀ W W₀):
    compatible t X U₀ (tip U₀ V₀ a c) (recenter W a b c) (magnify W₀ c):=by
  intro e m i
  have g:=h e m i
  simp only [tip,recenter,magnify];grind

theorem suited (a b c α:K) (M:Motor K) (k n:Nat) (F:ChartCoef K)
    (X:V→K) (W W₀:Quad V→K×K) (e:Quad V):
    script n F (tuple k X (recenter W a b c) (Array101.Reed.debit (magnify W₀ c) (recenter W a b c) M α) e)=
    ink n span7 F (stamp a b c α M (X (pick k .C e)) (X (pick k .B e)) (X (pick k .A e))
      (W₀ e).1 (W₀ e).2 (W e).1 (W e).2):=rfl
end
end Ridge
end
end Aperture101.Motion

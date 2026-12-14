import LinnetStem101
namespace Array101.Linnet
open Array101.Wave
open Array101.Abel (charge box mem_box box_length selected)
open Array101.Sail Array101.Affinity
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
variable {β μ α z :V→K} {p q r u v : V}
open Aperture101.Motion (avoid_one)
variable {S T : Quad V → K} {u₀ v₀ w₀ C ρ ε h : K}
open Net (rad rad_box)
open Burst (mag_mul mag_nonneg)
variable {L T₁ :List (K×K)} {G:List K} {a₀ b₀ c₀ d₀ : K} {P:V→Prop}

open Array101.Glass

variable {E:Type} {A₀:E→V→K×K} {F:E→Prop} {q₀:Role} {s₁ s₂:List V}
 {W₀ W₁:List (Quad V)} {d₀ d₁ k₀ k₁ b₀ b₁ c₀ c₁ g₀ q₁ D:Nat}

variable {𝔬:List E} {h₀:E} {X₀ Y₀:E→V→K} {W:E→Quad V→K×K} {𝔨:Nat→Nat}
variable {𝔣:List E} {z₀ z₁:E} {t₀ t₁:Nat}

open Array101.Lark Array101.Bird
open Aperture101.Motion (Jet)
variable {J₀:V→Jet K} {A₁ A₂ U Q:V→Prop} {V₁:List V} {E₁:List (Quad V)}

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in

theorem under {W₀':Quad V→K×K} (r:Raw s t x y w R) (i:s₁.Sublist s) (j:l.Sublist t)
    (a:Raw s₁ l α β W₀' R):Raw s₁ l x y w R:=by
  have v:Safe s x y x:=⟨fun _ _ _ _ a=>a,fun _ _ _ _ _ _ a=>a⟩
  exact ⟨r.gr.restrict i j a.gr.g.vertices,v.thin r.th r.gr.nv i,
    fun _ h=>r.sh _ (j.subset h),fun _ h _ b=>r.gp _ (j.subset h) _ (j.subset b),
    fun _ h=>r.bx _ (i.subset h)⟩

def Quick (V:Type) (R:K) (d N k q:Nat):=
  ∀{s:List V} {t:List (Quad V)} {s₁:List V} {l:List (Quad V)} {x y:V→K} {w:Quad V→K×K}
   {P Q:V→Prop},s₁.Sublist s→l.Sublist t→N≤s₁.length→Raw s₁ l x y w R→Strong s₁ l d→
   s₁.length≤2*d*count s₁ Q→(∀i∈s₁,Q i→Care s t R P k i)→∀i∈s₁,Care s t R P q i

theorem quick (law:Abel.NoCode V K) (cg:Cages V K) (bar:Barrier V K)
    (cp:Supremum K) (R:K) (d:Nat) (rp:0≤R) (dp:0<d):
    ∃N:Nat,∀k:Nat,∃q:Nat,k≤q ∧ Quick V R d N k q:=by
  obtain ⟨m,a⟩:=motion law cg bar cp R d (2*d) (by omega)
  obtain ⟨n,c⟩:=coordinate law cg bar cp R d (2*d) rp dp (by omega)
  refine ⟨n+m,?_⟩
  intro k
  obtain ⟨q,kp,g⟩:=c k
  refine ⟨q,kp,?_⟩
  intro s t s₁ l x y w P Q i j N r h z v p hp
  constructor
  · intro u y' w' J raw jet fixed
    have f:Travel l u w' J:=⟨fun _ b=>jet.moves _ (j.subset b),
      fun _ b=>jet.fixed _ (j.subset b)⟩
    have e:=Nat.le_trans z (Nat.mul_le_mul_left _ (count_mono s₁
      (q:=still J) (fun i u k=>(v _ u k).pins raw jet fixed)))
    exact a (by omega) (under raw i j r) h f e _ hp
  intro E T X Y W z₀ h₀ b fixed
  have e:=Nat.le_trans z (Nat.mul_le_mul_left _ (count_mono s₁
    (q:=known T X Y k) (fun i u k=>(v _ u k).menus z₀ h₀ b fixed)))
  exact g z₀ h₀ (by omega) (b.on i j r) h e _ hp

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in

theorem frame {q:Nat} (h:Quick V R d N k q) (i:s₁.Sublist s) (j:l.Sublist t)
    (n:N≤s₁.length) (g:Raw s₁ l x y w R) (v:Strong s₁ l d)
    (p:s₁.length≤2*d*count s₁ (Ticket s t R P k)):
    ∀r∈s₁, Ticket s t R P (q+(k+1)*s₁.length) r:=by
  obtain ⟨u,us,iu,sz,owners⟩:=collect (Q:=Ticket s t R P k) P t R k i.subset (fun _ _ a=>a)
  intro r hr
  refine ⟨u,us,iu hr,by omega,?_⟩
  intro U a
  have l₁:s₁.Sublist (Hol.select s U):=included i (fun _ r=>a _ (iu r))
  have l₂:l.Sublist (Hol.select t (full U)):=included j
    (fun _ r o=>a _ (iu (designate g.gr o _ r)))
  exact (h l₁ l₂ n g v p (owners U a) _ hr).weaken (by omega)

end
end Array101.Linnet

#print axioms Array101.Linnet.quick
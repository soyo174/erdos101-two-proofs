import ApertureNeon101
/- Only boundedly many extra labels, and bounded total field degree over any positive proportion of anchors. -/
namespace Aperture101.Motion
open Lean.Grind Classical Germ Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {K V I : Type} [Field K] {S T U : K→Prop} {x y z w a b c d e u v i j : K}
  {l r : List K} {k m n : Nat}

open Array101.Sail Meridian
open CapAD101 (Quad)
variable {k:Nat} {t:List (Quad V)} {g h:V→K} {w':Quad V→K×K} {e':Quad V} {i':Role}

variable {A:Ultra} {X Y:Nat→V→K} {Z:Nat→Quad V→K×K}
open Glint
open Array101.OrderCut hiding pick
open CapVal101 CapViewAD101

variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
  {s:List V} {D N B J:Nat} {R δ ε:K} {H:Signal K}

open Array101.Hol
open Array101.Hol.Physical (Cages Barrier)
open Array101.Abel (NoCode)
open Array101.Bird (Travel still)
open Array101.Wave (Strong)
variable {t₁:List (Quad V)} {D₀:Diff T} {J₀:Nat} {M:Motor K}

open Array101.Wave (link)
open Array101.Glass (wide)
open Array101.Abel (charge)
open Array101.Lark (rent)
variable {p q:V} {f':Quad V} {o:Role}

def reserve (T:K→Prop) (g h:V→K) (s:List V) (k:Nat) :=
  Array101.Hol.total s (fun p=>tariff T [g p,h p] k)

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem reserve_drop (T:K→Prop) (g h:V→K) (s:List V) (k:Nat) (p:V):
    reserve (Gen T [g p,h p]) g h s k + count s (fall T g h k p) ≤ reserve T g h s k:=by
  rw [reserve,reserve,count_total,←total_plus]
  apply total_mono
  intro v _
  have u:=tariff_dec (Gen.base T [g p,h p]) (Gen.sub _ _) [g v,h v] k
  simp only [fall,yes]
  grind

def tickets (g h:V→K) (l:List V):List K:=l.flatMap fun p=>[g p,h p]

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem grow_tickets (T:K→Prop) (g h:V→K) (l:List V) (p:V):
    Gen (Gen T [g p,h p]) (tickets g h l) = Gen T (tickets g h (p::l)):=by
  rw [←adjoin T (g p) [h p],adjoin,adjoin]
  rfl

theorem advance (r:Raw s t g h w' R) (b:Base T) (a:Strong s t D)
    (n:2≤s.length) (big:rent D B≤s.length) (kp:0<k)
    (many:s.length≤B*count s (Fasten T g h))
    (paid:∀p∈s,Budget T (Gen T [g p,h p]) k)
    (mass:rent D B*reserve T g h s k≤m*s.length):
    ∃l:List V,l⊆s ∧ l.length≤m ∧ Budget T (Gen T (tickets g h l)) (k^m) ∧
      ∀p∈s,Fasten (Gen T (tickets g h l)) g h p:=by
  have either (T:K→Prop) (b:Base T) (z:Nat)
      (v:¬∃p∈s,¬Fasten T g h p):
      ∃l:List V,l⊆s ∧ l.length≤z ∧ Budget T (Gen T (tickets g h l)) (k^z) ∧
        ∀p∈s,Fasten (Gen T (tickets g h l)) g h p:=by
    refine ⟨[],by simp,by simp,?_,?_⟩
    · exact ((Budget.self T).thin (Gen.into b (fun _ h=>h) (by simp [tickets]))).more
        (Nat.pow_pos kp)
    intro p hp
    have u:Fasten T g h p:=Classical.byContradiction fun i=>v ⟨p,hp,i⟩
    exact ⟨Gen.sub _ _ u.1,Gen.sub _ _ u.2⟩
  induction m generalizing T with
  | zero=>
    apply either T b
    intro z
    obtain ⟨p,_,v⟩:=enough_fall r b a n big many paid z
    have g₀:=Nat.mul_le_mul_left (rent D B) (reserve_drop T g h s k p)
    rw [Nat.mul_add] at g₀
    rw [Nat.zero_mul] at mass
    omega
  | succ m ih=>
    by_cases z:∃p∈s,¬Fasten T g h p
    case neg => exact either T b _ z
    obtain ⟨p,hp,v⟩:=enough_fall r b a n big many paid z
    have g₀:=Nat.mul_le_mul_left (rent D B) (reserve_drop T g h s k p)
    rw [Nat.mul_add] at g₀
    rw [Nat.succ_mul] at mass
    let U:=Gen T [g p,h p]
    have u:Base U:=Gen.base _ _
    have sub:Below T U:=Gen.sub _ _
    have w:s.length≤B*count s (Fasten U g h):=Nat.le_trans many (Nat.mul_le_mul_left _
      (count_mono _ (fun _ _ k=>⟨sub k.1,sub k.2⟩)))
    obtain ⟨l,o,c,d,e⟩:=ih u w (fun _ i=>(paid _ i).rise u sub) (by unfold U;omega)
    refine ⟨p::l,by simp [hp,o],by simp [c],?_⟩
    rw [←grow_tickets,Nat.pow_succ,Nat.mul_comm]
    exact ⟨(paid p hp).tower u d,e⟩

theorem full_field {L:List V} (u:L⊆s) (f:∀p∈s,Fasten (Gen T (tickets g h L)) g h p)
    (r:Raw s t g h w' R) :
    Gen T (Horizon.book s t g h w')=Gen T (tickets g h L):=by
  have h₁:Below (Gen T (Horizon.book s t g h w')) (Gen T (tickets g h L)):=by
    refine Gen.into (Gen.base _ _) (Gen.sub _ _) (Horizon.listed.mpr ⟨f,?_⟩)
    exact ground_of r (Gen.base _ _) f
  have h₂:Below (Gen T (tickets g h L)) (Gen T (Horizon.book s t g h w')):=by
    refine Gen.into (Gen.base _ _) (Gen.sub _ _) ?_
    intro z hz
    obtain ⟨p,hp,m⟩:=List.mem_flatMap.mp hz
    have v:∀x∈Horizon.book s t g h w',x∈Horizon.book s t g h w':=fun _ a=>a
    have j:=(Horizon.listed.mp v).1 p (u hp)
    apply Gen.has
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    exact m.elim (fun z=>z.symm ▸ j.1) (fun z=>z.symm ▸ j.2)
  exact funext fun _=>propext ⟨fun h=>h₁ h,fun h=>h₂ h⟩

theorem confine (law:NoCode V K) (cg:Cages V K) (bar:Barrier V K) (cp:Supremum K)
    (R:K) (D B:Nat) (rp:0≤R) (dp:0<D) (bp:0<B):
    ∃N m Q:Nat,0<Q ∧
    ∀{s:List V} {t:List (Quad V)} {x y:V→K} {w:Quad V→K×K},
      N≤s.length→Raw s t x y w R→Strong s t D→∀T:K→Prop,Base T→
      s.length≤B*count s (Fasten T x y)→
      Budget T (Gen T (Horizon.book s t x y w)) Q ∧
      ∃l:List V,l⊆s ∧ l.length≤m ∧
        Gen T (Horizon.book s t x y w)=Gen T (tickets x y l):=by
  obtain ⟨n,k,kp,p⟩:=personal law cg bar cp R D B rp dp bp
  let m:=rent D B*(k+1)
  refine ⟨n+rent D B+2,m,k^m,Nat.pow_pos kp,?_⟩
  intro s t x y w big r a T h many
  have q:=p (by omega : n≤s.length) r a T h many
  have c:reserve T x y s k≤s.length*(k+1):=total_le _ _ _ (fun _ _=>tariff_cap _ _ _)
  have d:rent D B*reserve T x y s k≤m*s.length:=by
    rw [show m*s.length=rent D B*(s.length*(k+1)) by unfold m;grind]
    exact Nat.mul_le_mul_left _ c
  obtain ⟨l,o,j,v,e⟩:=advance r h a (by omega) (by omega) kp many q d
  have y₀:=full_field o e r
  exact ⟨y₀.symm ▸ v,l,o,j,y₀⟩

end
end Aperture101.Motion

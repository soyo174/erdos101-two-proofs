import ApertureRadius101
/- One bounded component pair and a fixed radial field on positive many marks force an infinitesimal projectivity. -/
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

variable
  {s:List V} {D N B J:Nat} {R δ ε:K} {H:Signal K}

open Array101.Hol
open Array101.Hol.Physical (Cages Barrier)
open Array101.Abel (NoCode)
open Array101.Bird (Travel still)
open Array101.Wave (Strong)
variable {t₁:List (Quad V)} {D₀:Diff T} {J₀:Nat} {M:Motor K}

open Array101.Wave (Lift)
variable {f₁ f₂:ChartCoef K} {z':V→K} {C E:Quad V→K}

def oneCut (D₀:Diff T) (m:Nat) (o:Role) (x y:V→K) (f₁ f₂:ChartCoef K) (e:Quad V):Prop:=
  let p:=name o e;
  script m f₁ [D₀.fn (x p),x p,y p]=0 ∧ script m f₂ [D₀.fn (y p),x p,y p]=0

def rayConflict (D₀:Diff T) (m:Nat) (o:Role) (x y:V→K) (f₁ f₂:ChartCoef K)
    (M:Motor K) (a b c:K) (e:Quad V):Prop:=
  oneCut D₀ m o x y f₁ f₂ e ∧ radialRow M D₀ a b c x y e

variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

theorem ray_flat (r:Raw s t g h w' R) (l:2≤t.length) (den:s.length^2≤D*t.length)
    (f:Lift t g (fun i=>radialHeight M D₀ a b c (g i) (h i)) C E)
    (pack:∀{Z:V→Fin 2→K}{C E:Quad V→Fin 2→K},
      stacked t g Z C E→firmRows g s Z→regularSet (0+n*4+n*4+n*4) k D s t g C E)
    (p:a≠0 ∨ b≠0 ∨ c≠0) (v₁:∃j∈ilist n 3,f₁ j≠0) (v₂:∃j∈ilist n 3,f₂ j≠0)
    (all:∀e∈t,oneCut D₀ n (spinRole k .A) g h f₁ f₂ e ∧ openRay M D₀ a b c g h e):
    ∃M':Motor K,t.length≤count s (tangentSet M' D₀ g h)^2:=by
  have l₁:plain s g h (fun i=>radialHeight M D₀ a b c (g i) (h i)):=by
    by_cases ne:a≠0 ∨ c≠0
    · apply ray_escape r l f pack den M.p M.a M.b M.i M.j a c
        (T:=fun x _=>x) (.inl rfl) ne v₁
      intro e me
      have d:=(all _ me).1.1
      rw [((all _ me).2 (spinRole k .A)).1] at d
      exact d
    apply ray_escape r l f pack den M.q M.c M.d M.i M.j b c
      (T:=fun _ y=>y) (.inr rfl) (by grind) v₂
    intro e me
    have d:=(all _ me).1.2
    rw [((all _ me).2 (spinRole k .A)).2] at d
    exact d
  obtain ⟨l,m,n,rh⟩:=l₁
  let M':=M.change a b c l m n
  have z:=tangent_count r (List.Sublist.refl t) D₀ M' 0
  rw [ray_full] at z
  · exact ⟨M',z⟩
  intro e me i _
  let v:=name (spinRole 0 i) e
  have h₁:= (all _ me).2 (spinRole 0 i)
  have h₂:=rh v (designate r.gr _ e me)
  have h₃:=M.change_apply a b c l m n (g v) (h v)
  change D₀.fn (g v)=M'.X (g v) (h v) ∧ D₀.fn (h v)=M'.Y (g v) (h v)
  rw [h₃.1,h₃.2,←h₂]
  exact h₁

theorem ray_route (law:NoCode V K) (cg:Cages V K) (bar:Barrier V K) (cp:Supremum K)
    (R:K) (rp:0≤R) (J D m:Nat) (dp:0<D) (o:Role):
    ∃N:Nat,0<N ∧ ∀{s:List V} {t:List (Quad V)} {x y:V→K} {w:Quad V→K×K}
      {T:K→Prop} {D₀:Diff T} {p:V} {z:K},
      N≤s.length→Raw s t x y w R→Strong s t J→Base T→(∀p∈s,T (x p) ∧ T (y p))→
      Route t x (fun i=>D₀.fn (x i)) p p z→z≠0→
      ∀f₁ f₂:ChartCoef K,(∃j∈ilist m 3,f₁ j≠0)→(∃j∈ilist m 3,f₂ j≠0)→
      ∀M:Motor K,∀a b c:K,(a≠0∨b≠0∨c≠0)→
      D*count t (rayConflict D₀ m o x y f₁ f₂ M a b c)<s.length^2:=by
  obtain ⟨k,rfl⟩:∃k,spinRole k .A=o:=by
    cases o
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
    · exact ⟨3,rfl⟩
  let d:=2*(2*D)
  have d₁:0<2*D:=by omega
  have d₂:0<d:=by unfold d;omega
  obtain ⟨A,ap,sift⟩:=ray_sift (V:=V) R D
  obtain ⟨B,_,test⟩:=verified_rows law cg bar cp rp d₁ d₂ k (0+m*4+m*4+m*4)
  obtain ⟨H,rig⟩:=rigid_set law cg bar cp R J (d*d) (Nat.mul_pos d₂ d₂)
  refine ⟨A+H+d*(B+d+1),by omega,?_⟩
  intro s t g h w T D₀ p z high r j b₀ pos route live f₁ f₂ v₁ v₂ M a b c n
  apply Nat.lt_of_not_ge
  intro big
  let l:=Array101.Hol.select t (rayConflict D₀ m (spinRole k .A) g h f₁ f₂ M a b c)
  have sl:l.Sublist t:=List.filter_sublist
  obtain ⟨u,us,su,op,C,E,lf⟩:=sift (by omega) (r.restrict sl) big b₀ pos n
    (M:=M) (D₀:=D₀) (fun e me=>(Array101.Abel.selected.mp me).2.2)
  obtain ⟨L,ls,F,fs,raw,short,den,strong⟩:=Array101.Wave.strong
    (r.restrict (us.trans sl)) (by omega) su
  have large:B+d+1≤L.length:=Nat.le_of_mul_le_mul_left (by
    change s.length≤d*L.length at short;omega) d₂
  have size:2≤F.length:=by
    have a:=Nat.le_self_pow (n:=2) (by decide) L.length
    have h:=Nat.le_trans a den
    change L.length≤d*F.length at h
    have e:d*1<d*F.length:=by omega
    exact Nat.lt_of_mul_lt_mul_left e
  have at₁:Lift F g (fun i=>radialHeight M D₀ a b c (g i) (h i)) C E:=
    fun e me=>lf _ (fs.subset me)
  obtain ⟨M',paid⟩:=ray_flat raw size den at₁ (test (by omega) raw strong)
    n v₁ v₂ (fun e me=>⟨(Array101.Abel.selected.mp (us.subset (fs.subset me))).2.1,
      op _ (fs.subset me)⟩)
  have old:L.length≤d*count L (tangentSet M' D₀ g h):=
    seed_above (Nat.le_trans den (Nat.mul_le_mul_left d paid))
  have all:s.length≤d*d*count s (tangentSet M' D₀ g h):=by
    rw [Nat.mul_assoc]
    exact Nat.le_trans short (Nat.mul_le_mul_left d (Nat.le_trans old
      (Nat.mul_le_mul_left d (ls.filter _).length_le)))
  exact live ((tangent_unrolled r (rig (by omega) r j b₀ pos all)).closed route)

end
end Aperture101.Motion

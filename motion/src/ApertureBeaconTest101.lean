import ApertureBeaconPlace101
/- A scalar-versus-one test has only a small exceptional set, on each large template. -/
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

open Array101.Harp (Key Space Dark)
open Variation (tot)
variable {D:(V→K)→Prop} {u:List V} {α β:Quad V→Role→K} {f g:V→K}
  {L:V→V→K} {p q r₀:V} {i₀:Role} {a₀ b₀:K}

open Array101.Palette (Book Tree Agree off off_eq)
variable {O:K→Prop} {h j₀:V→K}
variable {B M E:Type} {book:Book V M B} {s₁:List V} {t₁:List (Quad V)}
  {Z₁:V→K} {F:List V}


structure Sheet (s:List V) (t:List (Quad V)) (X Z:V→K)
    (D:(V→K)→Prop) (l:List K) (n:Nat):Prop where
  nonzero:∀i,Z i≠0
  nd:s.Nodup
  restrict:∀{f},D f→Scalar t X f
  extend:∀{f},Scalar t X f→∃g,D g ∧ ∀i∈s,g i=f i
  large:∀F:List V,F⊆s→F.Nodup→s.length<n*F.length→Key (Scalar t X) s F
  fit:∀F:List V,F⊆s→Key (Scalar t X) s F→∃u L,u⊆F ∧ Image s t X l Z u L

def Good (O:K→Prop) (l:List K) : Prop := ∀x∈l,O x ∧ (x≠0→O x⁻¹)

def Inside (O:K→Prop) (s:List V) (Z f:V→K) : Prop :=
  ∀p∈s,∃q∈s,Cheaper O (Z p*f p) (Z q)

theorem Sheet.bound (a:Sheet s t X Z D l n) (v:Place O) (h:Good O l)
    (w:F⊆s) (k:Key (Scalar t X) s F) (z:Scalar t X f)
    (c:∀p∈F,Cheaper O (Z p*f p) x) : ∀p∈s,Cheaper O (Z p*f p) x:=by
  obtain ⟨u,L,d,r⟩:=a.fit F w k
  intro p m
  rw [←(r.iff f).mp z p m]
  exact v.price (fun q j=>(h _ (r.price q j p m)).1) (fun q j=>c q (d j))

theorem scalar_one (t:List (Quad V)) (X:V→K) : Scalar t X (fun _=>1):=
  ⟨fun _=>0,fun _=>1,by intro e m i; grind⟩

theorem Sheet.lower (a:Sheet s t X Z D l n) (v:Place O) (h:Good O l)
    (w:F⊆s) (k:Key (Scalar t X) s F) (z:D f) (nz:F≠[])
    (c:∀p∈F,O (f p)) : Inside O s Z f:=by
  obtain ⟨q,m,peak⟩:=v.peak Z nz
  have j:=a.bound v h w k (a.restrict z) (x:=Z q)
    (fun p i=>(show Cheaper O (Z p*f p) (Z p) from ⟨f p,c p i,rfl⟩).trans v (peak p i))
  exact fun p i=>⟨q,w m,j p i⟩

theorem Sheet.upper (a:Sheet s t X Z D l n) (v:Place O) (h:Good O l)
    (w:F⊆s) (k:Key (Scalar t X) s F) (nz:F≠[])
    (c:∀p∈F,¬O (f p)) : ¬Inside O s Z f:=by
  obtain ⟨q,m,peak⟩:=v.peak Z nz
  have j:=a.bound v h w k (scalar_one t X) (x:=Z q)
    (fun p i=>by simpa only [Semiring.mul_one] using peak p i)
  intro b
  obtain ⟨p,i,y⟩:=b q (w m)
  have e:Cheaper O (Z p) (Z q):=by simpa only [Semiring.mul_one] using j p i
  obtain ⟨r,d,u⟩:=y.trans v e
  have q₀:=a.nonzero q
  have u₀:f q=r:=by grind
  exact c q m (u₀ ▸ d)

def read (O:K→Prop) (f:V→K) (p:V) : Bool := decide (O (f p))
def say (O:K→Prop) (s:List V) (Z f:V→K) : Bool := decide (Inside O s Z f)

theorem Sheet.votes (a:Sheet s t X Z D l n) (v:Place O) (h:Good O l)
    (z:D f) : n*(s.filter (off (read O f) (say O s Z f))).length≤s.length:=by
  let F:=s.filter (off (read O f) (say O s Z f))
  apply Nat.le_of_not_lt
  intro k
  have w:F⊆s:=List.filter_sublist.subset
  have j:=a.large F w (List.filter_sublist.nodup a.nd) k
  have m:F≠[]:=by intro e; change s.length<n*F.length at k; rw [e] at k; simp at k
  have r:∀p∈F,O (f p)≠Inside O s Z f:=by
    intro p i eq
    have x:=(off_eq ..).mp (List.mem_filter.mp i).2
    exact x (by unfold read say; simp [eq])
  by_cases b:Inside O s Z f
  · exact a.upper v h w j m (fun p i u=>r p i (propext ⟨fun _=>b,fun _=>u⟩)) b
  · exact b (a.lower v h w j z m (fun p i=>Classical.byContradiction fun u=>
      r p i (propext ⟨fun x=>False.elim (u x),fun x=>False.elim (b x)⟩)))

end Beacon
end
end Aperture101.Motion

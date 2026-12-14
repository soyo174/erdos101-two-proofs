import MeadowCrowd101
namespace Array101.Meadow
open Lean.Grind Classical
open Aperture101 Aperture101.Germ Aperture101.Trace Aperture101.Drift Aperture101.Motion
open Aperture101.Glint
open Array101.OrderCut (Raw)
open Aperture101.Meridian (Role name)
open CapAD101 (Quad)
open Array101.Hol (count)
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1400000
variable {K V E I J : Type} [Field K] {m n d t k h r j q b : Nat}
  {xs ys zs : List (E→K)} {f g u v w z:E→K} {a c:K}


variable {s:List V} {B:Role→List (V→K)} {t₀:List (Quad V)} {L:Role→List (Knife K)} {D:Nat}

open Aperture101.Sundial
open Aperture101.Meridian (tiny tiny_pos tiny_follows compare_steps compare_limit)
variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
  {A:Ultra} {U V' W:Nat→K} {α β γ δ ε a' c' : K}

variable {R:K} {g h:V→K} {w:Quad V→K×K} {e:Quad V} {j₀:Fin d} {l₀:List K}

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem seen (raw:Raw s t₀ g h w R) (u:e∈t₀) (i:Role):name i e∈s:=by
  obtain ⟨a,b,c,d⟩:=raw.gr.g.vertices _ u
  cases i <;>simp [name,a,b,c,d]

omit [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem subbox (raw:Raw s t₀ g h w R) (b:∀i,(B i).length=d)
    (q:∀i,Split s (B i) (L i) r)
    (m:e∈t₀) (c:clean B L d e) {F:List (Quad V)} (j:F.Sublist t₀)
    (a:∀f∈F,Same (together L d j₀ l₀) (mark d B e) (mark d B f)):
    ∃u,Raw u F g h w R ∧ r^d*u.length≤4*s.length:=by
  have fam (i:Role):∃p:List V,r^d*p.length≤s.length ∧ ∀f∈F,name i f∈p:=by
    obtain ⟨p,t,k⟩:=(q i).2.2.2 _ (seen raw m i) (highlight b c i)
    rw [b] at t
    exact ⟨_,t,fun f m=>k _ (seen raw (j.subset m) i) (same_role b (a _ m) i)⟩
  obtain ⟨u,t⟩:=Classical.axiomOfChoice fam
  let U:=u .A++u .B++u .C++u .D
  let s':=Hol.select s (·∈U)
  have p:s'.Sublist s:=List.filter_sublist
  have le:=Nat.mul_le_mul_left (r^d) ((p.nodup raw.gr.nv).length_le_of_subset
    (show s'⊆U from fun _ v=>(Hol.select_in v).2))
  have inside (f) (a:f∈F) (i:Role):name i f∈s':=by
    have k:= (t i).2 _ a
    apply Abel.selected.mpr
    exact ⟨seen raw (j.subset a) i,by cases i <;> simp [U,k]⟩
  refine ⟨s',Motion.smaller raw p j (fun _ e=>⟨inside _ e .A,inside _ e .B,inside _ e .C,inside _ e .D⟩),
    Nat.le_trans le ?_⟩
  simp only [U,List.length_append,Nat.mul_add]
  have :=(t .A).1; have :=(t .B).1; have :=(t .C).1; have :=(t .D).1;omega

theorem compressed (cp:Supremum K) (ham:Borsuk.Ham V K)
    (raw:Raw s t₀ g h w R) (b:∀i,(B i).length=d) (a:ruled B t₀ m)
    (l:g∈B .A) (hs:0<s.length) (f:s.length^2≤D*t₀.length)
    (r₀:r=2^k) (u:rare B t₀ s.length d (margin_cost d r D) r)
    (x:l₀.length≤r) (x₀:∀v∈l₀,v∉s.map g)
    (tight:∀y z:K,Box R y→Box R z→(∀v∈l₀,0<(y-v)*(z-v))→Box ε (z-y)):
    ∃s' t' δ,Raw s' t' g h w R ∧ r^d*s'.length≤4*s.length ∧
      s.length^2≤2*D*(bill d m*r^(d+d))*t'.length ∧ ∀e∈t',Box ε (g (name .A e)-δ):=by
  have rpos:0<r:=by rw [r₀];exact Nat.pow_pos (by decide)
  obtain ⟨k₀,z,p⟩:=List.mem_iff_getElem.mp l
  let j:Fin d:=⟨k₀,by rwa [←b .A]⟩
  have value:slots (B .A) j.val=g:=by unfold slots;rw [dif_pos z];exact p
  obtain ⟨L,q₀⟩:=Classical.axiomOfChoice (fun i=>divide ham s (B i) k)
  rw [←r₀] at q₀
  let t:=Hol.select t₀ (clean B L d)
  have sub:t.Sublist t₀:=List.filter_sublist
  have den:s.length^2≤2*D*t.length:=clean_dense b u q₀ f
  have pos:0<t.length:=by
    have z:=Nat.pow_pos (n:=2) hs
    by_cases e:t.length=0
    · rw [e,Nat.mul_zero] at den;omega
    omega
  have maybe:ruled B t m:=by
    intro i v y h
    obtain ⟨n,q,F,k⟩:=a i v y h
    exact ⟨n,q,F,fun e p=>k e (sub.subset p)⟩
  have ok (e) (m:e∈t):Opened (together L d j l₀) (mark d B e):=by
    obtain ⟨k,t⟩:=Abel.selected.mp m
    exact opened value (fun v m a=>x₀ _ m (List.mem_map.mpr ⟨_,seen raw k .A,a.symm⟩)) t
  obtain ⟨e,u₀,big⟩:=crowd cp b maybe pos (all_fee b q₀ x) ok rpos
  let F:=Hol.select t (fun i=>Same (together L d j l₀) (mark d B e) (mark d B i))
  have z:F.Sublist t₀:=(show F.Sublist t from List.filter_sublist).trans sub
  obtain ⟨s',m,v⟩:=subbox raw b q₀ (sub.subset u₀) (Hol.select_in u₀).2 z (j₀:=j) (l₀:=l₀)
    (fun _ h=>(Hol.select_in h).2)
  refine ⟨s',F,g (name .A e),m,v,?_,?_⟩
  · rw [Nat.mul_assoc (2*D)]
    exact Nat.le_trans den (Nat.mul_le_mul_left _ big)
  intro f f₀
  exact tight _ _ (raw.bx _ (seen raw (sub.subset u₀) .A)) (raw.bx _ (seen raw (z.subset f₀) .A))
    (narrowed value (Hol.select_in f₀).2)

end
end Array101.Meadow
#print axioms Array101.Meadow.compressed
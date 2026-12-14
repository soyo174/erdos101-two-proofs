import PaletteSprout101
namespace Aperture101.Burst.Meter
open Lean.Grind Classical CapVal101 CapViewAD101 Variation
open CapAD101 (Quad mass tick mass_mono mass_const)
open Net hiding At Quad
open Array101.Palette.Scale.Tile (Close Near Point)
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 850000
variable {V K : Type} [Field K] [LE K] [LT K]
    [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
variable {s : List V} {t P : List (Quad V)} {x y : V → K} {Z : Quad V → K×K}
    {i j : V} {e f z : Quad V} {r u a b σ τ : K} {H n m A N k : Nat}
    {R T : K} {J : Quad V → V}
open Array101.OrderCut (Raw)
variable {E:List V} {L T U B:List (Quad V)} {H₀ G r k' M : Nat}
    {δ:K} {h : Quad V→K} {c : Quad V→Point} {piles:Point→List (Piece V)}

open Array101.Palette (Book)
open Array101.Palette.Scale (zeta)
open Array101.Wave (Strong)
open Array101.Chime (Echoes)
open Aperture101.Motion.Ridge.Hull (Full)
open Aperture101.Motion.Beacon (quota Batch Dense OpeningOne)
variable {D d : Nat} {S:List V} {F:List (Piece V)}

open CapAD101 (mass_nil mass_cons)
variable {u v W Λ B₀ ρ:Nat} {C:Piece V} {event:Piece V→Prop} {grid:List Point}

variable {I:Type} {l:List I}
    {labels:I→List V} {marks:I→List (Quad V)} {cuts:I→Point→List (Piece V)}
    {take:I→Piece V→Prop} {price:I→Nat}

variable {z₀:I} {target gap fee throttle cost:Nat}

open Array101.Wave (link singlemem)
open Array101.Abel (cntSplit)
open Array101.Hol (count select select_in)
open Aperture101.Meridian (name Role)

theorem mark_singletons (nd:s.Nodup) (e:Quad V) :
    (part s (fun i=>link (·=i) e)).length ≤ 4 := by
  change _ ≤ (vertices e).length
  apply (cell nd).length_le_of_subset
  intro i m
  obtain ⟨r,_,p,_⟩ := (mem.mp m).2
  rw [←p]
  cases r <;> simp [vertices,name]

theorem strong_rate (nd:s.Nodup) (g:Strong s t d) (m:2≤s.length) :
    s.length*s.length ≤ 8*d*t.length := by
  have ix (i:V) (h:i∈s) :
      s.length-1 ≤ d*mass t (fun e=>tick (link (·=i) e)) := by
    have a := g (·=i)
    have b := cntSplit s (·=i)
    rw [singlemem nd h,Nat.one_mul] at a
    rw [singlemem nd h] at b
    rw [Harvest.mtick]
    exact Nat.le_trans (by omega) a
  have u:=mass_mono ix
  rw [mass_const,factoring,Harvest.flip] at u
  have v : mass t (fun e=>mass s (fun i=>tick (link (·=i) e)))≤mass t (fun _=>4) := by
    apply mass_mono
    intro e _
    rw [Harvest.mtick]
    exact mark_singletons nd _
  rw [mass_const] at v
  have l := Nat.le_trans u (Nat.mul_le_mul_left d v)
  have w := Nat.mul_le_mul_left s.length (show s.length≤2*(s.length-1) by omega)
  rw [show s.length*(2*(s.length-1))=2*(s.length*(s.length-1)) by ac_rfl] at w
  apply Nat.le_trans w
  rw [show 8*d*t.length=2*(d*(t.length*4)) by rw [show 8=2*4 by decide];ac_rfl]
  exact Nat.mul_le_mul_left _ l

omit [LE K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem stamp_ceiling (s:List V) (t:List (Quad V)) (x y:V→K) (Z:Quad V→K×K) (e f:Quad V) :
    Near s.length (post s t x y Z e) (post s t x y Z f) := by
  have n (u v:Quad V) (j:Quad V→V) :
      depth s t j x y (Z u)≤depth s t j x y (Z v)+s.length := by
    exact Nat.le_trans (List.Sublist.length_le List.filter_sublist) (Nat.le_add_left _ _)
  exact ⟨⟨n _ _ _,n _ _ _⟩,n _ _ _,n _ _ _⟩

structure Launch (s:List V) (t:List (Quad V)) (x y:V→K) (Z:Quad V→K×K)
    (A D:Nat) (F:List (Piece V)) : Prop where
  sheets : Sisters s t x y Z A (16*D) F Prod.fst Prod.snd
  few : F.length≤8*D
  size : (F.flatMap Prod.fst).length≤s.length
  mass : s.length*s.length≤2*D*(F.flatMap Prod.snd).length
  near : ∀e f:Quad V,Near s.length (post s t x y Z e) (post s t x y Z f)
  piece : ∀a∈F,a.1.Sublist s ∧ Strong a.1 a.2 (4*D) ∧
    (∀i∈a.1,Used a.2 i) ∧ s.length ≤ 8*D*a.1.length ∧
    a.1.length*a.1.length≤8*(4*D)*a.2.length

theorem launch_bill {j k n m b:Nat}
    (u:n*n≤D*m) (loss:16*D*(m-j)≤2*(n*n))
    (v:j≤m) (fee:2*(4*D)*j ≤ 2*(4*D)*b+n*n+2*(4*D)*k*n)
    (h:8*D*k≤n) :
    n*n ≤ 2*D*b := by
  rw [Nat.mul_sub] at loss
  have w:=Nat.mul_le_mul_right n h
  have q:=Nat.mul_le_mul_left (16*D) v
  simp only [Nat.mul_assoc] at loss w fee q ⊢
  omega

theorem founders (q:Raw s t x y Z (A:K)) (a:0<A) (dp:0<D)
    (n:8*D≤s.length) (b:s.length*s.length≤D*t.length) :
    ∃F:List (Piece V), Launch s t x y Z A D F := by
  obtain ⟨T,l,loss,test,_⟩ := sampling q a (show 0<16*D by omega)
  have clean:=Motion.Beacon.unpack q l.subset (l.nodup q.gr.nd)
  have m : 0<8*D := by omega
  have k:=Nat.div_pos n m
  obtain ⟨F,f⟩:=sections clean (4*D) _ k
  obtain ⟨small,size,_⟩:=f.cap
  refine ⟨F,⟨q,a,f.marks,f.labels,(fun _ v=>(f.clean _ v).1),
    (fun _ v=>((f.guests _ v).2.trans l)),
    (fun _ v _ w=>test _ ((f.guests _ v).2.subset w))⟩,?_,size,
    launch_bill b loss l.length_le f.cost (Nat.mul_div_le _ _),stamp_ceiling _ _ _ _ _,?_⟩
  · have h:=Nat.le_trans small size
    have j:=Nat.lt_of_le_of_lt h (Nat.lt_mul_div_succ s.length m)
    exact Nat.le_of_lt (Nat.lt_of_mul_lt_mul_right j)
  intro c w
  have j:=(f.active _ w).1
  have u:=f.clean _ w
  have h:=Nat.le_trans (Nat.le_of_lt (Nat.lt_mul_div_succ s.length m)) (Nat.mul_le_mul_left _ j)
  exact ⟨(f.guests _ w).1,u.2,(f.active _ w).2,h,strong_rate u.1.gr.nv u.2 (by omega)⟩

def Spread (s:List V) (t:List (Quad V)) (x y:V→K) (Z:Quad V→K×K)
    (l:List I) (marks:I→List (Quad V)) (b:Nat) : Prop :=
  ∀e∈l.flatMap marks,∀f∈l.flatMap marks,
    Near b (post s t x y Z e) (post s t x y Z f)

theorem Sisters.mesh (v:Sisters s t x y Z A H l labels marks)
    (b:Nat) (near:Spread s t x y Z l marks b)
    (n:l.flatMap marks ≠ []) (r d k':Nat) (pr:0<r) (pk:0<k') :
    ∃grid:List Point,grid.Nodup ∧ grid.length=(b/r+2)*(b/r+2) ∧
      (∀i∈l,∀e∈marks i,zone s t x y Z r e∈grid) ∧
      ∃cuts:I→Point→List (Piece V),∀i∈l,
        Districts s (marks i) (zone s t x y Z r) x y Z A H d k' r (cuts i) := by
  obtain ⟨grid,z,m,c⟩:=axis_grid _ n pr near
  have all (i:I) : ∃piles,i∈l →
      Districts s (marks i) (zone s t x y Z r) x y Z A H d k' r piles := by
    by_cases w:i∈l
    · obtain ⟨p,h⟩:=districts v.true_chart v.positive (v.sub _ w) (v.good _ w) r pr d k' pk
      exact ⟨p,fun _=>h⟩
    exact ⟨fun _=>[],fun m=>(w m).elim⟩
  exact ⟨grid,z,m,(fun i w _ h=>c _ (List.mem_flatMap.mpr ⟨i,w,h⟩)),
    (fun i=>choose (all i)),fun i=>choose_spec (all i)⟩

theorem Sisters.new_scale
    (v:Sisters s t x y Z A H l labels marks)
    (g:∀i∈l,Districts s (marks i) (zone s t x y Z r) x y Z A H d k' r (cuts i))
    (pr:0<r) (pk:4≤k') (p:Point) (take:I→Piece V→Prop) :
    let l' := l.flatMap (open_at p cuts take)
    Sisters s t x y Z A H l' Prod.fst Prod.snd ∧
    Spread s t x y Z l' Prod.snd r ∧
    (l'.flatMap Prod.fst).length ≤ budget A H*r ∧ l'.length*(k'+1)≤budget A H*r ∧
    ∀a∈l',Strong a.1 a.2 d ∧ k'<a.1.length ∧ (∀i∈a.1,Used a.2 i) ∧
      a.1.length*a.1.length≤8*d*a.2.length ∧ (∃b Y W,Gauge a.1 a.2 x y Z (A:K) b Y W) := by
  intro l'
  obtain ⟨u,w⟩:=v.daughters g p take
  let c:=zone s t x y Z r
  have all (f:Quad V) (m:f∈l'.flatMap Prod.snd) : c f=p := by
    obtain ⟨a,z,t⟩:=List.mem_flatMap.mp m
    exact (w _ z).2.2.2.1 _ t
  have sub : l'.flatMap Prod.fst ⊆ l.flatMap (roll s c marks p) := by
    intro i hi
    obtain ⟨a,m,h⟩:=List.mem_flatMap.mp hi
    obtain ⟨j,jm,q⟩:= List.mem_flatMap.mp m
    exact List.mem_flatMap.mpr ⟨j,jm,(((g _ jm).cut p).guests _ (mem.mp q).1).1.subset h⟩
  have bound := v.union_bound p pr
  rw [←all_length] at bound
  have cap := Nat.le_trans (u.roster.length_le_of_subset sub) bound
  refine ⟨u,(fun _ m _ n=>slot_diameter r pr ((all _ m).trans (all _ n).symm)),cap,?_,?_⟩
  · have a : mass l' (fun _=>k'+1) ≤ mass l' (fun i=>i.1.length) :=
      mass_mono fun i m=>(w _ m).2.1
    rw [mass_const] at a
    apply Nat.le_trans a
    rw [all_length] at cap
    exact cap
  intro a m
  obtain ⟨str,le,used,_⟩:=w _ m
  have z:=u.raw _ m
  have rate := strong_rate z.gr.nv str (by omega)
  have two : 2≤a.2.length := by
    have h : a.1 ⊆ a.2.flatMap vertices := by
      intro i n
      obtain ⟨e,r,p⟩:=used i n
      exact List.mem_flatMap.mpr ⟨_,r,vertex_eq.mpr p⟩
    have b:=z.gr.nv.length_le_of_subset h
    have eq : (a.2.flatMap vertices).length=a.2.length*4 := by
      rw [all_length]
      exact mass_const a.2 4
    omega
  exact ⟨str,le,used,rate,fresh z v.positive two used⟩

end
end Aperture101.Burst.Meter

#print axioms Aperture101.Burst.Meter.founders
#print axioms Aperture101.Burst.Meter.Sisters.mesh
#print axioms Aperture101.Burst.Meter.Sisters.new_scale

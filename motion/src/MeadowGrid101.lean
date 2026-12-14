import MeadowDeck101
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


open Array101.Abel (box mem_box cleanBox cleanMap)

theorem grids (s:List K) (r:s.Nodup) (l:List I) (a:l.Nodup):
    ∃g:List (I→K),g.Nodup ∧ g.length=s.length^l.length ∧ ∀w∈g,∀i,if i∈l then w i∈s else w i=0:=by
  induction l with
  | nil=>exact ⟨[fun _=>0],by simp,by simp,by simp⟩
  | cons i l ih=>
    obtain ⟨z,p⟩:=List.nodup_cons.mp a
    obtain ⟨g,w,v,q⟩:=ih p
    let mk:=fun (a:K×(I→K)) (j:I)=>if j=i then a.1 else a.2 j
    refine ⟨(box s g).map mk,cleanMap (cleanBox r w) ?_,?_,?_⟩
    · rintro ⟨a,u⟩ m ⟨b,v⟩ n e
      obtain ⟨_,u'⟩:=mem_box.mp m;obtain ⟨_,v'⟩:=mem_box.mp n
      apply Prod.ext
      · simpa only [mk,if_pos rfl] using congrFun e i
      funext x
      by_cases eq:x=i
      · subst x;exact (show u i=0 by simpa only [if_neg z] using q _ u' i).trans
          (show v i=0 by simpa only [if_neg z] using q _ v' i).symm
      simpa only [mk,if_neg eq] using congrFun e x
    · rw [List.length_map,Abel.box_length,v,List.length_cons,Nat.pow_succ,Nat.mul_comm]
    intro f m j
    obtain ⟨⟨b,g⟩,u,rfl⟩:=List.mem_map.mp m
    obtain ⟨p,h⟩:=mem_box.mp u
    by_cases e:j=i
    · subst j;simpa [mk]
    simpa [mk,e] using q g h j

theorem Crop.latch (l:List I) (z:E) (a:I→E→Prop)
    (f:∀i∈l,∃g,Crop xs n g ∧ g z≠0 ∧ ∀x,a i x→g x=0):
    ∃g,Crop xs (l.length*n) g ∧ g z≠0 ∧ ∀x, g x≠0→∀i∈l,¬a i x:=by
  induction l with
  | nil=>exact ⟨fun _=>1,.const _,by grind,by simp⟩
  | cons i l ih=>
    obtain ⟨u,h,b,d⟩:=f i (by simp)
    obtain ⟨v,q,r,a₀⟩:=ih (fun i a=>f i (by simp [a]))
    rw [List.length_cons,Nat.succ_mul]
    refine ⟨_,q.prod h,by grind,?_⟩
    intro x g j m
    have p:v x≠0:=by grind
    rcases List.mem_cons.mp m with rfl|t
    · intro a';have :=d x a';grind
    exact a₀ _ p j t

theorem interpolate {w:I→E→K} {G:E→K} {s:List K} {l:List I}
    (u:Crop xs n G) (p:∀i∈l,Crop xs n (w i))
    (z:E) (v:G z≠0) (k:I→K) (b:∀i∈l,w i z=k i*G z):
    ∃f,Crop xs (l.length*s.length*n) f ∧ f z≠0 ∧
      ∀x:E,f x≠0→∀q:I→K,(∀i∈l,q i∈s)→(∀i∈l,w i x=q i*G x)→∀i∈l,q i=k i:=by
  let bad (a:I×K) (x:E):=a.2≠k a.1 ∧ w a.1 x=a.2*G x
  have t:∀a∈box l s,∃g,Crop xs n g ∧ g z≠0 ∧ ∀x,bad a x→g x=0:=by
    rintro ⟨i,c⟩ m
    obtain ⟨m,_⟩:=mem_box.mp m
    by_cases e:c=k i
    · exact ⟨fun _=>1,.const _,by grind,by intro x j;exact False.elim (j.1 e)⟩
    refine ⟨_,(p i m).sub (u.scale c),?_,?_⟩
    · rw [b i m];grind
    intro x a;have h:w i x=c*G x:=a.2;grind
  obtain ⟨g,v,u,l⟩:=Crop.latch _ z bad t
  rw [Abel.box_length] at v
  refine ⟨_,v,u,?_⟩
  intro x g q m p i d
  exact Classical.byContradiction (fun e=>l x g (i,q i) (mem_box.mpr ⟨d,m i d⟩) ⟨e,p _ d⟩)

theorem individual {s:List V} {p:V→E}
    (a:∀i∈s,∀j∈s,i≠j→∃x∈xs,x (p i)≠x (p j)) (i:V) (m:i∈s):
    ∃g,Crop xs s.length g ∧ g (p i)≠0 ∧ ∀j∈s,g (p j)≠0→i=j:=by
  let bad:=fun (j:V) (x:E)=>i≠j ∧ p j=x
  have l:∀j∈s,∃g,Crop xs 1 g ∧ g (p i)≠0 ∧ ∀x,bad j x→g x=0:=by
    intro j n
    by_cases e:i=j
    · exact ⟨fun _=>1,.const _,by grind,by intro x b;exact False.elim (b.1 e)⟩
    obtain ⟨x,u,v⟩:=a i m j n e
    refine ⟨_,(Crop.coord u).sub (Crop.const (x (p j))),by grind,?_⟩
    intro y b;rw [←b.2];grind
  obtain ⟨g,e,v,w⟩:=Crop.latch _ _ _ l
  rw [Nat.mul_one] at e
  exact ⟨g,e,v,fun j q a=>Classical.byContradiction (fun d=>w _ a j q ⟨d,rfl⟩)⟩

end
end Array101.Meadow
#print axioms Array101.Meadow.individual
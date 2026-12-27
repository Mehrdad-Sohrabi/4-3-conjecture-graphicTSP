import Gap.SourceAccount

/-! Arbitrary safe requests on the exterior can be registered before
the two-site construction. Splitting them preserves all routes avoiding
the contracted member, including the witnesses for effective sites. -/
noncomputable section
namespace Gap.Source
open Finset Slots Labelled Accounts Missing Circle.Stem
open scoped Classical
variable {X V D : Type} [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X]
    [Fintype D] [DecidableEq D] {G : SimpleGraph V} {p q : V} {L : Exterior X V D}
    {P : X → Finset D} {d e : D}

structure Requests (L : Exterior X V D) (P : X → Finset D) : Prop where
  legal : Bundle P L.a L.b
  empty : P L.z = ∅

namespace Requests
variable (h : Requests L P)

def register (t : V) : Exterior (X × Bool) V (Label P) where
  a := Missing.tail P L.a
  b := Missing.head P L.b
  z := (L.z,false)
  site := Sum.elim L.site (fun _ => t)
  loopless := Missing.loopless P _ _ L.loopless
  safe := split_bundles P _ _ L.loopless h.legal L.safe

variable {t : V} {x y : X}

omit [Fintype V] [DecidableEq V] in
lemma touch (ht : Touch L.a L.b L.z e x) :
    Touch (h.register t).a (h.register t).b (h.register t).z (.inl e) (pin P x e) := by
  rcases ht with ⟨ha,hb⟩|⟨hb,ha⟩ <;>
    simp [Touch,register,Missing.tail,Missing.head,pin,ha,hb,h.empty]

omit [Fintype V] [DecidableEq V] in
lemma route (he : Touch L.a L.b L.z e x) (hd : Touch L.a L.b L.z d y)
    (ho : Outside L.a L.b L.z x y) :
    Outside (h.register t).a (h.register t).b (h.register t).z (pin P x e) (pin P y d) := by
  intro S hs
  let T := univ.filter fun u : X => (u,false) ∈ S
  have proj (u : X) (g : D) (hu : u ≠ L.z) : pin P u g ∈ S ↔ u ∈ T := by
    by_cases hg : g ∈ P u
    · let w : Site P := ⟨u,g,hg⟩
      have hh : (u,true) ∈ S ↔ (u,false) ∈ S :=
        hs (.inr w) (by simp [register,Missing.tail]) (by simp [register,Missing.head,w,hu])
      simpa [T,pin,hg] using hh
    simp [T,pin,hg]
  have hx : x ≠ L.z := by have := L.loopless e; unfold Touch at he; grind
  have hy : y ≠ L.z := by have := L.loopless d; unfold Touch at hd; grind
  rw [proj _ _ hx,proj _ _ hy]
  apply ho
  intro g ha hb
  rw [← proj _ g ha,← proj _ g hb]
  exact hs (.inl g) (fun h' => ha (congrArg Prod.fst h')) (fun h' => hb (congrArg Prod.fst h'))

omit [Fintype V] [DecidableEq V] in
lemma effective (he : L.Effective p) : (h.register t).Effective p := by
  obtain ⟨e,d,x,y,hp,hq,he,hd,ho⟩ := he
  exact ⟨.inl e,.inl d,_,_,hp,hq,h.touch he,h.touch hd,h.route he hd ho⟩

omit [Fintype V] [DecidableEq V] in
lemma linked (hl : L.Linked p q) : (h.register t).Linked p q := by
  obtain ⟨e,d,x,y,hp,hq,he,hd,ho⟩ := hl
  exact ⟨.inl e,.inl d,_,_,hp,hq,h.touch he,h.touch hd,h.route he hd ho⟩

omit [Fintype V] [DecidableEq V] in
lemma exit (he : Exit L p e) : Exit (h.register t) p (.inl e) := by
  refine ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,he.site⟩
  rcases (mem_filter.mp he.incident).2 with ha|hb
  · simp [register,Missing.tail,pin,ha,h.empty]
  simp [register,Missing.head,pin,hb,h.empty]

omit [Fintype V] in
lemma load (C : Label P → Bool) (v : V) :
    (h.register t).load C v = L.load (C ∘ Sum.inl) v := by
  simp only [Exterior.load,inc,card_filter,sum_filter,Fintype.sum_sum_type,Function.comp_apply]
  have hz (u : Site P) : u.val ≠ L.z := by
    intro he
    have hu := u.property
    rw [he,h.empty] at hu
    simp at hu
  rw [sum_eq_zero (s:=univ (α:=Site P)) (by intro u _; simp [register,Missing.tail,Missing.head,hz u]),add_zero]
  apply sum_congr rfl
  intro d _
  simp only [register,Missing.tail,Missing.head,pin,Sum.elim_inl,Prod.mk.injEq]
  have hem : d ∉ P L.z := by simp [h.empty]
  split_ifs <;> grind

end Requests
end Gap.Source

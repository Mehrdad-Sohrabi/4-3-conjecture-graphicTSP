import Gap.EarCharge

/-! # The remaining odd rims

With no single-center choice there are no private components and the
whole branch consists of odd three-site members. A specified internal
label can be forced to be an outgoing arc of the first center.
-/
noncomputable section
namespace Gap.Ear
open Finset Links Separation Labelled
open scoped Classical
variable {V E : Type} [DecidableEq V] {L : Ends V E} {K D H U : Finset V}
  {q : ↥D} {side : E → Bool} {F : Finset E} {f : V → V}

abbrev Rims (L : Ends V E) := (x : V) → Rim L x

omit [DecidableEq V] in
lemma forced {z : V} {e : E} (he : L.a e = z ∨ L.b e = z) :
    Allowed L z (fun a b => a = e ∨ b = e) := by
  intro side h
  cases h' : side e with
  | false =>
    obtain ⟨d,hd,hd'⟩ := h true
    exact ⟨d,e,hd,h',hd',he,.inr rfl⟩
  | true =>
    obtain ⟨d,hd,hd'⟩ := h false
    exact ⟨e,d,h',hd,he,hd',.inl rfl⟩

variable [Fintype E]

def Three {v : V} (R : Rim L v) :=
  Odd R.n ∧ ((inc L.a L.b v).image R.port).card = 3

def Twin (C : Course L K D side q) (R : Rims L) :=
  Three (R q.val) ∧ ∃ i : C.Index, C.tail i = q.val ∧ C.head i ∈ C.used ∧
    C.head i ≠ q.val ∧ Three (R (C.head i))

lemma full_sites (K : Finset V) (q : ↥K) (R : Rim L q.val) :
    mainSites K K q R = (inc L.a L.b q.val).image R.port := by
  ext p
  constructor
  · intro h
    obtain ⟨d,hd,rfl⟩ := mem_image.mp h
    refine mem_image.mpr ⟨d.val,mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩
    have hm := (mem_filter.mp hd).2
    simpa only [core,view_some] using hm
  intro h
  obtain ⟨e,he,rfl⟩ := mem_image.mp h
  have hm := (mem_filter.mp he).2
  have hd : live L K K e := by
    rcases hm with ha|hb
    · exact ⟨.inl (ha.symm ▸ q.property),id,id⟩
    exact ⟨.inr (hb.symm ▸ q.property),id,id⟩
  exact mem_main R ⟨e,hd⟩ (by simpa only [core,view_some] using hm)

variable [Fintype V]

lemma unlucky (h : Block L K D f) (R : Rims L) (hn : ¬ ∃ q : ↥D, Lucky K D q (R q.val)) :
    D = K ∧ ∀ x ∈ K, Three (R x) := by
  have hno (q : ↥D) : ¬Lucky K D q (R q.val) := fun hh => hn ⟨_,hh⟩
  have heq : D = K := by
    refine Subset.antisymm h.sub ?_
    intro x hx
    by_contra hd
    obtain ⟨H,_,hh⟩ := h.private_fibre hx hd
    exact hno ⟨_,h.onto _ hx⟩ (.inr (.inr ⟨_,hh⟩))
  subst D
  refine ⟨rfl,?_⟩
  intro x hx
  have hs := hno ⟨x,hx⟩
  unfold Lucky PortConnected at hs
  rw [full_sites] at hs
  push Not at hs
  obtain ⟨⟨A,B,hA,hB,hd,he,hf⟩,h₂,_⟩ := hs
  have hh := Circle.disconnected_ports (R x).large A B hA hB hd hf
  rw [he] at hh
  exact (hh.resolve_left h₂).symm

omit [Fintype V] in
theorem twin_turn (h : Block L K K f) (hk : Cohesive (graph L) K)
    (hl : ∀ e, L.a e ≠ L.b e) (hr : Request L K side) (R : Rims L)
    (ht : ∀ x ∈ K, Three (R x)) (hn : 1 < K.card) :
    ∃ q : ↥K, ∃ C : Course L K K side q, Twin C R := by
  obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp hn
  obtain ⟨u,hu,_,v,hv,_,huv,e,he⟩ := hk {x} ⟨x,hx,by simp⟩ ⟨y,hy,by simpa using hxy.symm⟩
  let q : ↥K := ⟨u,hu⟩
  obtain ⟨d,hd,hd'⟩ := to_core he hu hu (.inl hv)
  have hm : (core L K K).a d = some q ∨ (core L K K).b d = some q := by
    change (core L K K).joins d (some q) _ at hd'
    unfold Ends.joins at hd'
    tauto
  obtain ⟨a,b,p,r,hab,h₁,hturn,⟨N⟩⟩ := first_network (h.nonseparable hk hl hr)
    (h.proper hr) (show some q ≠ none by simp) (forced hm)
  let C : Course L K K side q := ⟨h.sub,a,b,hab,p,r,hturn,N⟩
  have ho : ∃ i, C.net.label i = d := by
    rcases h₁ with rfl|rfl
    · exact N.occurs.1
    exact N.occurs.2
  obtain ⟨i,hi⟩ := ho
  have hq : C.tail i = q.val := (C.central _).mpr (by rw [hi]; exact h₁.imp Eq.symm Eq.symm)
  have he' := C.joins i
  have heq : C.edge i = e := (congrArg Subtype.val hi).trans hd
  rw [hq,heq] at he'
  have hv' : C.head i = v := by
    change L.joins e u _ at he'
    unfold Ends.joins at he he'
    grind
  exact ⟨q,C,ht _ hu,i,hq,C.head_used _ (hv'.symm ▸ hv),by rw [hv'];exact huv.symm,
    by rw [hv'];exact ht _ hv⟩

end Gap.Ear

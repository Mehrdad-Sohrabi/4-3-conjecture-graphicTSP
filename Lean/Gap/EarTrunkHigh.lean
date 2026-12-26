import Gap.EarTrunkLabels

/-! # The only possible same-site exception is a crowded prescribed corner -/
noncomputable section
namespace Gap.Ear.Wiring
open Finset Links Labelled Accounts Contraction Missing Slots
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {C : Cover G} {X : Wiring C.packing G} {r k : C.Piece} {v : V}

lemma around_useful (h : Layer.Around C.exterior X.labels X.rank k) : X.Through k := by
  obtain ⟨e,he,d,hd,y,z,hj,hj',h₁,h₂,hw⟩ := h
  obtain ⟨ha,hb⟩ := X.external he hj h₁
  obtain ⟨hc,hd'⟩ := X.external hd hj' h₂
  refine ⟨_,_,ha,hd',?_⟩
  rw [hb,hc]
  intro S hS
  exact hw (· ∈ S) (fun a ha => hS ⟨a,ha⟩)

lemma outer_injective (X : Wiring C.packing G)
    (e d : ↥X.labels) (ha : X.start e = X.start d) (hb : X.stop e = X.stop d) : e = d := by
  have h₁ := X.original e
  have h₂ := X.original d
  simp only [Ends.joins,a,b,Sum.elim_inr] at h₁ h₂
  have he := e.val.property.2.2
  have hd := d.val.property.2.2
  apply Subtype.ext
  apply Subtype.ext
  apply Prod.ext <;> grind

lemma Together.high (ht : X.Together k v) (hv : v ∈ fiber k) (hp : ¬Contraction.Plain k) :
    4 ≤ (neigh G v).card := by
  have hb : ((X.outs k).image X.b).card = 2 := by
    rw [card_image_iff.mpr,ht.1]
    intro e he d hd hh
    obtain ⟨e,rfl,_⟩ := X.outgoing_label k he
    obtain ⟨d,rfl,_⟩ := X.outgoing_label k hd
    exact congrArg Sum.inr (X.outer_injective e d ((ht.2 _ he).trans (ht.2 _ hd).symm) hh)
  have hi := degree (M:=C.packing) (i:=v) (by rwa [mem_fiber.mp hv])
  have hd : Disjoint (neigh (Contraction.core C.packing) v) ((X.outs k).image X.b) := by
    refine disjoint_left.mpr ?_
    intro y hy h
    obtain ⟨e,he,rfl⟩ := mem_image.mp h
    exact (mem_filter.mp he).2.2
      (mem_fiber.mpr ((internal.mp (mem_neigh.mp hy)).2.symm.trans (mem_fiber.mp hv)))
  have hsub : neigh (Contraction.core C.packing) v ∪ (X.outs k).image X.b ⊆ neigh G v := by
    intro y hy
    rcases mem_union.mp hy with h|h
    · exact mem_neigh.mpr (C.packing_host (internal.mp (mem_neigh.mp h)).1)
    obtain ⟨e,he,rfl⟩ := mem_image.mp h
    exact mem_neigh.mpr ((ht.2 _ he) ▸ X.physical e)
  have hh := card_le_card hsub
  rw [card_union_of_disjoint hd,hb] at hh
  omega

def Obstructed (C : Cover G) (r k : C.Piece) (v : V) :=
  v ∈ C.fixedSites k ∧ 4 ≤ (neigh G v).card ∧
  ∃ j, (prescribed C.packing).Adj k j ∧ Layer.faces C.exterior r k j ∧
    (∃ w, C.packing.Adj v w ∧ C.owner w = j) ∧
    ∀ y, (prescribed C.packing).Adj k y → Layer.faces C.exterior r k y → j = y

lemma RootedAt.obstruction (h : X.RootedAt r k)
    (hd : Layer.Detail C.rail r X.labels X.rank k)
    (hl : ∀ j, (prescribed C.packing).Adj k j → Layer.Recorded C.rail C.mixed X.labels X.rank k j)
    (hp : ¬Contraction.Plain k) (ht : X.Together k v) (hu : ¬X.Through k) : Obstructed C r k v := by
  have hn : ¬X.Separate k := by
    intro hs
    have hh : (X.outs k).card ≤ 1 := card_le_one.mpr fun _ he _ hd =>
      hs he hd ((ht.2 _ he).trans (ht.2 _ hd).symm)
    have := ht.1
    omega
  have ha : rooted C r k := by
    by_contra he
    exact hn ((h.2.2.2 ht.1 (.inl he)).resolve_left hu).2.2
  obtain ⟨j,hj,hf⟩ := ha.resolve_left hp
  obtain ⟨hr,hh⟩ := hd.resolve_left (fun h => hu (around_useful h)) j hj hf
  obtain ⟨e,he,hz,_⟩ := hl _ hj
  obtain ⟨d,hd,hj'⟩ := C.rail.joins _ _ hj
  obtain rfl := Option.some.inj (hd.symm.trans hz)
  have hout := (X.outgoing_iff k).mpr (X.external he hj' hr).1
  have hsite := (X.contact_eq k _ hout).trans (ht.2 _ hout)
  obtain ⟨hne,x,y,rfl,rfl,hxy⟩ := hj
  have h₁ : x = v := (C.rail_contact hxy hne hz).symm.trans hsite
  subst x
  obtain ⟨hc,hm,hcore⟩ := C.bridge_corner hxy hne hp
  refine ⟨mem_filter.mpr ⟨mem_fiber.mpr rfl,hc,?_,?_⟩,ht.high (mem_fiber.mpr rfl) hp,
    _,collapse _ hxy hne,hf,⟨y,hxy,rfl⟩,hh⟩
  · rw [hcore,C.two_corner hc]
  rw [hm]
  simp

end Gap.Ear.Wiring

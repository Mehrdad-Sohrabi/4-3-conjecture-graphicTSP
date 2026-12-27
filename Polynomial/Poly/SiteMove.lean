import Gap.SourceSection

/-! # Structural dispatch with a connected interior

Adapted from SourceConnected, SourceBranch and SourceLeafWitness.
The guards use only degrees, availability after deletion and effective
sites. None refer to the existence of a successful exterior law.
-/
namespace Gap.Source
open Finset Slots Lines Shore
open scoped Classical
variable {X V D : Type} [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X]
    [Fintype D] {G : SimpleGraph V} {p c a x y r : V} {C Y : Finset V}
    {L : Exterior X V D} {d e : D} {eff : V → Prop}

def Move (G : SimpleGraph V) (p a : V) (eff : V → Prop) :=
  ∃ i, Inner p a i ∧ eff i ∧
    ((neigh G i).card = 2 ∨ ((neigh G i).card = 3 ∧ ∃ j, G.Adj i j ∧ Available G p a i j))

theorem TwoInput.moved (h : TwoInput G p a C L.Effective) (hl : L.Linked p a)
    (ha : Exit L a d) (hp : Exit L p e) (m : Move G p a L.Effective) :
    BothLaw G L p a d e := by
  obtain ⟨i,hi,he,hd|⟨hd,j,hj,hs⟩⟩ := m
  · exact h.region.network hi he hd hl ha hp
  exact h.rule hi he hd hj hs hl ha hp

theorem TwoInput.remaining_test (h : TwoInput G p a C L.Effective)
    (hn : ¬ Move G p a L.Effective)
    (hc : Inner p a c) (he : L.Effective c) :
    5 ≤ Shore.d G {p,a} ∧ ¬ G.Adj p a ∧ (neigh G c).card = 3 ∧
    ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ G.Adj c x ∧ G.Adj c y ∧
    Inner p a x ∧ Inner p a y ∧ (neigh G x).card = 3 ∧ (neigh G y).card = 3 ∧
    ¬ Interior (breakAt G c x) p a ∧ ¬ Interior (breakAt G c y) p a := by
  have hn₂ : ¬ ∃ i, Inner p a i ∧ L.Effective i ∧ (neigh G i).card = 2 := by
    rintro ⟨i,hi,he,h₂⟩
    exact hn ⟨i,hi,he,.inl h₂⟩
  have h₃ := h.cubic_at hn₂ hc (fun _ => he)
  obtain ⟨x,hx,y,hy,hxy,hcx,hcy⟩ := h.pair c h₃
  have hd (x : V) (hx : x ∈ C) (hi : Inner p a x) :=
    h.cubic_at hn₂ hi (h.active _ hx)
  have hbad (x : V) (hx : G.Adj c x) (hi : Available G p a c x) :=
    hn ⟨c,hc,he,.inr ⟨h₃,x,hx,hi⟩⟩
  obtain ⟨h₅,ht,ix,iy,hnx,hny⟩ :=
    h.obstruction hc h₃ hcx hcy hxy (hd _ hx) (hd _ hy) (hbad _ hcx) (hbad _ hcy)
  exact ⟨h₅,ht,h₃,x,hx,y,hy,hxy,hcx,hcy,ix,iy,hd _ hx ix,hd _ hy iy,hnx,hny⟩

theorem TwoInput.branch_test (h : TwoInput G p a C L.Effective)
    (hn : ¬ Move G p a L.Effective)
    (hc : Inner p a c) (he : L.Effective c) :
    ∃ x ∈ C, ∃ Y, Branch G p a c x Y ∧ flow G Y {p,a} = 2 := by
  obtain ⟨_,_,h₃,x,hx,y,hy,hxy,hcx,hcy,ix,iy,dx,dy,_,_⟩ := h.remaining_test hn hc he
  have hbad (x : V) (hx : G.Adj c x) (hi : Available G p a c x) :=
    hn ⟨c,hc,he,.inr ⟨h₃,x,hx,hi⟩⟩
  let U := ({p,a} : Finset V)ᶜ
  have mem (j : V) : j ∈ U ↔ Inner p a j := by simp [U,Inner]
  have hp : p ∉ U := by simp [U]
  have ha : a ∉ U := by simp [U]
  have hu : Shore.d G U ≤ 6 := by
    have hp : (neigh G p).card ≤ 3 := h.cubic p
    have ha : (neigh G a).card ≤ 3 := h.cubic a
    unfold U; rw [Shore.flip,h.total]
    omega
  obtain ⟨S,Y,hs,hsd,hcs,hxY,h₁,hY,hcross⟩ :=
    h.parts hc ix hcx dx (hbad _ hcx) U hp ha ((mem _).mpr hc) ((mem _).mpr ix)
  have u (i) : i ∈ S ∨ i ∈ Y ↔ Inner p a i := by rw [← mem_union,hs,mem]
  have hys := ((u _).mpr iy).resolve_right fun hy => hxy (hcross c hcs y hy hcy).2.symm
  have hsu : S ⊆ U := hs ▸ subset_union_left
  obtain ⟨T,Z,ht,htd,hct,hyZ,h₂,hZ,hcross'⟩ :=
    h.parts hc iy hcy dy (hbad _ hcy) S (fun he => hp (hsu he))
      (fun he => ha (hsu he)) hcs hys
  have ts : T ⊆ S := ht ▸ subset_union_left
  have zs : Z ⊆ S := ht ▸ subset_union_right
  have hlo := h.away T (fun he => hp (hsu (ts he))) (fun he => ha (hsu (ts he))) c hct h₃
  by_cases h₃' : Shore.d G Y = 3
  · have hbr : Branch G p a c x Y := by
      refine ⟨hcx,hc,fun i hi => (u _).mp (.inr hi),disjoint_left.mp hsd hcs,
        hxY,dx,h₃',?_⟩
      exact fun i hi hi' => hcross i (((u _).mpr hi).resolve_right hi')
    exact ⟨x,hx,Y,hbr,hbr.attachments⟩
  have hbr : Branch G p a c y Z := by
    refine ⟨hcy,hc,fun i hi => (u _).mp (.inl (zs hi)),disjoint_left.mp htd hct,
      hyZ,dy,by omega,?_⟩
    intro i hi hi' j hj he
    rcases (u _).mpr hi with hS|hY
    · rw [← ht] at hS
      exact hcross' i ((mem_union.mp hS).resolve_right hi') j hj he
    have hjc := (hcross j (zs hj) i hY he.symm).1
    subst j
    exact (disjoint_left.mp htd hct hj).elim
  exact ⟨y,hy,Z,hbr,hbr.attachments⟩

/-- No effective site can remain on that shore. A second effective
site would have an interior bridge into the shore. Peeling its far
side gives a two-cut enclosing the second cubic site. -/
theorem TwoInput.inactive_test (h : TwoInput G p a C L.Effective)
    (hn : ¬ Move G p a L.Effective)
    (hb : Branch G p a c x Y) : ∀ i ∈ Y, ¬ L.Effective i := by
  intro i hi he
  have ii := hb.inside _ hi
  obtain ⟨_,_,h₃,u,_,v,_,huv,hiu,hiv,iu,iv,du,dv,_,_⟩ :=
    h.remaining_test hn ii he
  have hpy : p ∉ Y := fun hy => (hb.inside _ hy).1 rfl
  have hay : a ∉ Y := fun hy => (hb.inside _ hy).2 rfl
  have outside (j : V) (ij : Inner p a j) (hj : G.Adj i j)
      (dj : (neigh G j).card = 3) : j = c := by
    by_cases hjy : j ∈ Y
    · have hn' (hx : Available G p a i j) := hn ⟨i,ii,he,.inr ⟨h₃,j,hj,hx⟩⟩
      obtain ⟨T,ht,hit,hle,_⟩ := h.peel ii ij hj dj hn' Y hpy hay hi hjy
      have := h.away T (fun he => hpy (ht he)) (fun he => hay (ht he)) i hit h₃
      rw [hb.boundary] at hle
      omega
    exact (hb.only j ij hjy i hi hj.symm).1
  exact huv ((outside u iu hiu du).trans (outside v iv hiv dv).symm)

theorem Residual.leaf_test (h : Residual G p a c x r Y C L.Effective) (hg : Components G p a C L.Effective)
    (he : L.Effective c) (hn : ¬ Move G p a L.Effective) :
    Leaf G r c x Y := by
  have hi := h.branch.start
  have hr : ¬ Inner p a r := by
    have := h.terminal
    unfold Inner
    tauto
  have hrc : r ≠ c := fun e => hr (e.symm ▸ hi)
  have miss : ¬ G.Adj r c := by
    intro hc
    obtain ⟨j,hj,_,hrj,_⟩ := h.direct
    exact hn ⟨c,hi,he,.inr ⟨h.source,r,hc.symm,
      .inr ⟨hr,j,h.branch.inside _ hj,ne_of_mem_of_not_mem hj h.branch.incoming,hrj⟩⟩⟩
  refine ⟨hrc,miss,fun h' => hr (h.branch.inside _ h'),h.branch.incoming,h.branch.outgoing,
    h.branch.head,h.branch.cubic,h.contacts,h.remaining,?_⟩
  intro i hi' hir j hj hij
  by_cases hii : Inner p a i
  · exact h.branch.only i hii hi' j hj hij
  have ht := h.branch.attachments
  rw [Source.contacts hg.ne] at ht
  have hh := h.contacts
  have hh' := card_pos.mpr (show (neigh G i ∩ Y).Nonempty from
    ⟨j,mem_inter.mpr ⟨mem_neigh.mpr hij,hj⟩⟩)
  have : i = p ∨ i = a := by unfold Inner at hii; tauto
  rcases h.terminal with rfl|rfl <;> rcases this with rfl|rfl <;> first | contradiction | omega

end Gap.Source

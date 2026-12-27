import Poly.RedRunSeparate

/-! # The last obstruction to the two-sink order is an inactive branch -/
namespace Poly.Layout.Physical
open Finset Gap Gap.Ear Gap.Contraction Gap.Ear.Wiring Gap.Adaptive Gap.Shore Gap.Slots
open Poly.Unlock Gap.Source Gap.Lines
open scoped Classical

namespace RedPlan
variable {V : Type} [Fintype V] [DecidableEq V] {G H : SimpleGraph V}
  {p c a x y q : V} {C U Y Z S : Finset V} {act : V → Prop}

theorem rule (h : TwoInput G p a C act) (hc : Source.Inner p a c)
    (he : act c) (h₃ : (neigh G c).card = 3) (hadj : G.Adj c x)
    (hx : Source.Available G p a c x) : Dual G act p a := by
  obtain ⟨hg,h₂⟩ := h.delete hc h₃ hadj hx
  exact ⟨_,break_le _ _ _,hg,c,hc,he,h₂⟩

theorem remaining (h : TwoInput G p a C act)
    (hn : ¬ Dual G act p a)
    (hc : Source.Inner p a c) (he : act c) :
    5 ≤ Shore.d G {p,a} ∧ ¬ G.Adj p a ∧ (neigh G c).card = 3 ∧
    ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ G.Adj c x ∧ G.Adj c y ∧
    Source.Inner p a x ∧ Source.Inner p a y ∧ (neigh G x).card = 3 ∧ (neigh G y).card = 3 ∧
    ¬ Interior (breakAt G c x) p a ∧ ¬ Interior (breakAt G c y) p a := by
  have hn₂ : ¬ ∃ i, Source.Inner p a i ∧ act i ∧ (neigh G i).card = 2 := by
    rintro ⟨i,hi,he,h₂⟩
    exact hn (⟨_,le_rfl,h.region,i,hi,he,h₂⟩)
  have h₃ := h.cubic_at hn₂ hc (fun _ => he)
  obtain ⟨x,hx,y,hy,hxy,hcx,hcy⟩ := h.pair c h₃
  have hd (x : V) (hx : x ∈ C) (hi : Source.Inner p a x) :=
    h.cubic_at hn₂ hi (h.active _ hx)
  have hbad (x : V) (hx : G.Adj c x) (hi : Source.Available G p a c x) :=
    hn (rule h hc he h₃ hx hi)
  obtain ⟨h₅,ht,ix,iy,hnx,hny⟩ :=
    h.obstruction hc h₃ hcx hcy hxy (hd _ hx) (hd _ hy) (hbad _ hcx) (hbad _ hcy)
  exact ⟨h₅,ht,h₃,x,hx,y,hy,hxy,hcx,hcy,ix,iy,hd _ hx ix,hd _ hy iy,hnx,hny⟩

theorem branch (h : TwoInput G p a C act)
    (hn : ¬ Dual G act p a)
    (hc : Source.Inner p a c) (he : act c) :
    ∃ x ∈ C, ∃ Y, Branch G p a c x Y ∧ flow G Y {p,a} = 2 := by
  obtain ⟨_,_,h₃,x,hx,y,hy,hxy,hcx,hcy,ix,iy,dx,dy,_,_⟩ := remaining h hn hc he
  have hbad (x : V) (hx : G.Adj c x) (hi : Source.Available G p a c x) :=
    hn (rule h hc he h₃ hx hi)
  let U := ({p,a} : Finset V)ᶜ
  have mem (j : V) : j ∈ U ↔ Source.Inner p a j := by simp [U,Source.Inner]
  have hp : p ∉ U := by simp [U]
  have ha : a ∉ U := by simp [U]
  have hu : Shore.d G U ≤ 6 := by
    have hp : (neigh G p).card ≤ 3 := h.cubic p
    have ha : (neigh G a).card ≤ 3 := h.cubic a
    unfold U; rw [Shore.flip,h.total]
    omega
  obtain ⟨S,Y,hs,hsd,hcs,hxY,h₁,hY,hcross⟩ :=
    h.parts hc ix hcx dx (hbad _ hcx) U hp ha ((mem _).mpr hc) ((mem _).mpr ix)
  have u (i) : i ∈ S ∨ i ∈ Y ↔ Source.Inner p a i := by rw [← mem_union,hs,mem]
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
theorem inactive (h : TwoInput G p a C act)
    (hn : ¬ Dual G act p a)
    (hb : Branch G p a c x Y) : ∀ i ∈ Y, ¬ act i := by
  intro i hi he
  have ii := hb.inside _ hi
  obtain ⟨_,_,h₃,u,_,v,_,huv,hiu,hiv,iu,iv,du,dv,_,_⟩ :=
    remaining h hn ii he
  have hpy : p ∉ Y := fun hy => (hb.inside _ hy).1 rfl
  have hay : a ∉ Y := fun hy => (hb.inside _ hy).2 rfl
  have outside (j : V) (ij : Source.Inner p a j) (hj : G.Adj i j)
      (dj : (neigh G j).card = 3) : j = c := by
    by_cases hjy : j ∈ Y
    · have hn' (hx : Source.Available G p a i j) := hn (rule h ii he h₃ hj hx)
      obtain ⟨T,ht,hit,hle,_⟩ := h.peel ii ij hj dj hn' Y hpy hay hi hjy
      have := h.away T (fun he => hpy (ht he)) (fun he => hay (ht he)) i hit h₃
      rw [hb.boundary] at hle
      omega
    exact (hb.only j ij hjy i hi hj.symm).1
  exact huv ((outside u iu hiu du).trans (outside v iv hiv dv).symm)

theorem opposite (h : TwoInput G p a C act)
    (hc : (neigh G c).card = 3) (he : act c) (ht : ¬ G.Adj p a)
    (hb : Branch G p a c x Y)
    (hy : (neigh G p ∩ Y).Nonempty) (hy' : (neigh G a ∩ Y).Nonempty) :
    Single G act p a ∧ Single G act a p := by
  obtain ⟨U,mem,hu,hyc⟩ := hb.sides h.inside
  have hd : Disjoint U Y := disjoint_left.mpr fun i hi => ((mem i).mp hi).2
  have hcnt := hb.attachments
  rw [Source.contacts h.ne] at hcnt
  have hpy := card_pos.mpr hy
  have hay := card_pos.mpr hy'
  let H := breakAt G c x
  have facts (i : V) (hi : i = p ∨ i = a) (hct : (neigh G i ∩ Y).card = 1)
      (hlo : 2 ≤ (neigh G i).card) :
      (neigh H i ∩ Y).Nonempty ∧ (neigh H i ∩ U).Nonempty ∧ (neigh H i \ U).card = 1 := by
    have hin : ¬ Source.Inner p a i := by unfold Source.Inner; grind
    have hic : i ≠ c := fun e => hin (e.symm ▸ hb.start)
    have hix : i ≠ x := fun e => hin (e.symm ▸ hb.inside _ hb.outgoing)
    have hnb : neigh H i = neigh G i := by
      ext j
      simp [H,mem_neigh,breakAt,hic,hix]
    have hi' (j) (hj : G.Adj i j) : Source.Inner p a j := by
      have := hj.ne
      have := hj.symm
      unfold Source.Inner
      grind
    have eq : neigh G i \ U = neigh G i ∩ Y := by
      ext j
      simp only [mem_sdiff,mem_inter,mem,mem_neigh]
      have := hi' j
      tauto
    have := card_inter_add_card_sdiff (neigh G i) U
    rw [eq] at this
    rw [hnb,eq,hct]
    exact ⟨card_pos.mp (by omega),card_pos.mp (by omega),rfl⟩
  obtain ⟨h₁,h₂,h₃⟩ := facts p (.inl rfl) (by omega) (h.degree _ _ h.ne)
  obtain ⟨k₁,k₂,k₃⟩ := facts a (.inr rfl) (by omega) (h.degree _ _ h.ne.symm)
  have hh : ConnectedOn H univ 2 := hu.restore hyc hd h₂ k₂ h₁ k₁
    (Slice.after_cut h.base h.away hb.head hc (fun _ => hb.cubic))
  have hs : H ≤ G := break_le _ _ _
  have hsub := Shore.down h.cubic hs
  have hg := Shore.nonseparable hh hsub
  have hc' : (neigh H c).card = 2 := by
    rw [← Shore.singleton,Shore.ends hb.head (by rwa [Shore.singleton])]
  have hcu := (mem _).mpr ⟨hb.start,hb.incoming⟩
  exact ⟨(slice_single hu hg hcu hc' k₃ he).mono hs,
    (slice_single hu.rev hg hcu hc' h₃ he).mono hs⟩

end RedPlan
end Poly.Layout.Physical

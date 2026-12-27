import Poly.SiteMenu

/-!
# Test slices by the count of their attachments. Adapted from SourceDisconnected.

Designate a as an ordinary exit. If the roles are exchanged, p is
proved cubic, so this does not try to free a protected pair.
-/
noncomputable section
namespace Gap.Source
open Finset Labelled Slots Lines Shore Blocks
open scoped Classical
variable {X V D : Type} [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X]
    [Fintype D] {G : SimpleGraph V} {p c a x y : V} {C U Y : Finset V}
    {L : Exterior X V D} {d e : D}

def Rich (G : SimpleGraph V) (p a : V) (eff : V → Prop) :=
  ∃ U, Slice G p a U ∧ (∃ i ∈ U, eff i) ∧ 3 ≤ Shore.d G U

theorem Components.narrow (h : Components G p a C L.Effective)
    (hno : ¬ Rich G p a L.Effective) (hs : Slice G p a U)
    (hc : c ∈ U) (he : L.Effective c) :
    (neigh G p ∩ U).card = 1 ∧ (neigh G a ∩ U).card = 1 ∧
    ∀ i ∈ U, (neigh G i).card = 2 := by
  have ht : Shore.d G U ≤ 2 := by
    by_contra! h'
    exact hno ⟨_,hs,⟨_,hc,he⟩,h'⟩
  have hg := Shore.nonseparable h.base h.cubic
  have hl := card_pos.mpr (hs.attached hg h.ne ⟨_,hc⟩)
  have hr := card_pos.mpr (hs.rev.attached hg h.ne.symm ⟨_,hc⟩)
  refine ⟨?_,?_,hs.thin h ht⟩ <;> rw [hs.boundary h.ne] at ht <;> omega

theorem Components.narrow_path (h : Components G p a C L.Effective)
    (ha : Exit L a d) (hp : Exit L p e) (hn : ¬ Interior G p a)
    (hno : ¬ Rich G p a L.Effective) (hs : Slice G p a U)
    (hc : c ∈ U) (he : L.Effective c) : TwoLaw G L p a d e := by
  obtain ⟨hu,hv,ht⟩ := h.narrow hno hs hc he
  have h₂ := ht _ hc
  have hb := Shore.nonseparable h.base h.cubic
  have htp : Shore.d G U = 2 := by rw [hs.boundary h.ne,hu,hv]
  by_cases hda : (neigh G a).card = 2
  · exact Gap.Source.two_sites hb h.cubic he h₂ hda (hs.inside _ hc).1 (hs.inside _ hc).2.symm
      h.ne.symm ha hp
  have h₃ : (neigh G a).card = 3 := by
    have hl := h.base {a} a (mem_univ _) (mem_singleton_self _) p (mem_univ _)
      (by simp [h.ne])
    rw [Shore.singleton] at hl
    have hu : (neigh G a).card ≤ 3 := h.cubic a
    omega
  obtain ⟨i,hi,j,hj,hij,hai,haj⟩ := h.pair a h₃
  have ex : ∃ x ∈ C, x ∉ U ∧ G.Adj a x := by
    by_cases hiu : i ∈ U
    · refine ⟨j,hj,?_,haj⟩
      intro hju
      exact hij (card_le_one.mp hv.le _ (mem_inter.mpr ⟨mem_neigh.mpr hai,hiu⟩)
        _ (mem_inter.mpr ⟨mem_neigh.mpr haj,hju⟩))
    exact ⟨i,hi,hiu,hai⟩
  obtain ⟨x,hx,hxu,hax⟩ := ex
  by_cases hxp : x = p
  · subst x
    obtain ⟨Y,hy,hY,hd⟩ := hs.other hn
    exact hs.reduce_a h hc he h₂ ha hp h₃ hxu hax
      (hs.drop_direct hy hd h ⟨_,hc⟩ hY h₃ hax)
  have hxi : Inner p a x := ⟨hxp,hax.ne.symm⟩
  obtain ⟨Y,hy,hxy⟩ := Slice.exists_of_inner G hxi
  have hd := hs.separate hy hxy hxu
  by_cases hx₂ : (neigh G x).card = 2
  · have he' := h.active x hx hx₂
    obtain ⟨h₁,h₂,_⟩ := h.narrow hno hy hxy he'
    exact hs.two_paths hy hd h hc hxy he he' htp
      (by rw [hy.boundary h.ne,h₁,h₂]) ha hp
  have hx₃ : (neigh G x).card = 3 := by
    have hl := h.base {x} x (mem_univ _) (mem_singleton_self _) p (mem_univ _)
      (by simp [hxi.1.symm])
    rw [Shore.singleton] at hl
    have hu : (neigh G x).card ≤ 3 := h.cubic x
    omega
  have hty := h.away Y (fun hi => (hy.inside _ hi).1 rfl)
    (fun hi => (hy.inside _ hi).2 rfl) x hxy hx₃
  have hya := hs.two_attachments hy hd h ⟨_,hc⟩ ⟨_,hxy⟩ htp hty h₃
  have hdel := (hy.delete h hs ⟨_,hc⟩ hd.symm hxy hx₃ hax.symm
    (.inr ⟨fun h => h.2 rfl,hya⟩)).2.1
  have heq : breakAt G x a = breakAt G a x := by
    ext u v
    simp only [breakAt]
    tauto
  rw [heq] at hdel
  exact hs.reduce_a h hc he h₂ ha hp h₃ hxu hax hdel


/-- Only a tested residual branch with a nontrivial kernel can request
a strict table. Its vertex set has dropped by at least two. -/
def Continue (G : SimpleGraph V) (p a c : V) (C : Finset V) (eff : V → Prop) :=
  ∀ x r Y, Residual G p a c x r Y C eff →
    ∀ b : Leaf G r c x Y, (insert r Y).card + 2 ≤ Fintype.card V →
      KernelPiece (part G (insert r Y)) (Leaf.port r Y) b.tip →
      Strict (part G (insert r Y)) (Leaf.port r Y) b.tip

theorem Components.selected (h : Components G p a C L.Effective)
    (ht : Triangles G C) (hl : L.Linked p a) (ha : Exit L a d) (hp : Exit L p e)
    (hc : Inner p a c) (he : L.Effective c) (hs : Continue G p a c C L.Effective) :
    Realizable G L p a d e := by
  by_cases hi : Interior G p a
  · have hg := h.joined hi ⟨_,hc,he⟩
    rcases h.dispatch ht hi hc he with m|hf|hw
    · exact .inr (.inr (hg.moved hl ha hp m))
    · by_cases m : Move G p a L.Effective
      · exact .inr (.inr (hg.moved hl ha hp m))
      obtain ⟨_,_,hb,h₁,h₂⟩ := hf
      obtain ⟨_,hne,h₃,_⟩ := hg.remaining_test m hc he
      exact .inl (hg.opposite h₃ he hne ha hp hb h₁ h₂).1
    obtain ⟨x,r,Y,hr,b,hsize,hk⟩ := hw
    apply hr.close h hl ha hp b
    exact hk.elim (hr.cycle h b ht) (hs x r Y hr b hsize)
  by_cases hno : Rich G p a L.Effective
  · obtain ⟨U,hu,⟨i,hi',he'⟩,h₃⟩ := hno
    exact (hu.rich h hi hi' he' ha hp h₃).realizable
  obtain ⟨U,hu,hc'⟩ := Slice.exists_of_inner G hc
  exact .inl (h.narrow_path ha hp hi hno hu hc' he)

end Gap.Source

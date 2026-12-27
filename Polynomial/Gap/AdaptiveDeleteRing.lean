import Gap.AdaptiveRemove
import Gap.AdaptiveTwoBill

/-! Strict replacement with a quiet minimal shore, using only
edges of the packing graph. -/
noncomputable section

namespace Gap.Ear.Wiring
open Finset Slots Labelled Accounts Missing Contraction Source Links Circle.Stem Adaptive
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {C : Cover G} (X : Wiring C.packing G) {k : C.Piece} {Z T : Finset V}
    {p q : ↥(fiber k)} {i j : X.Wire}

lemma narrow_packing_strict (k : C.Piece) (hm : Narrow (X.a) (X.b) (fiber k) Z)
    (hr : C.RingMember k) (hex : ¬ C.Exceptional k)
    (x y : ↥Z) (hne : x ≠ y)
    (hx : (Missing.inner (X.a) (X.b) Z x.val).card = 2)
    (hy : (Missing.inner (X.a) (X.b) Z y.val).card = 2)
    (heq : ∀ v ∈ Z, v ≠ x.val → v ≠ y.val →
      Missing.inner (X.a) (X.b) Z v = X.insideAt k v)
    (h₃ : ∀ v ∈ Z, C.Corner v → (X.insideAt k v).card ≠ 2) :
    Strict (Blocks.part C.packing Z) x y := by
  have h := X.narrow_piece k hm x y hne hx hy heq
  by_cases hh : ∃ i, (neigh (Blocks.part C.packing Z) i).card = 3
  · exact h.strict hh
  push Not at hh
  have hk : ¬Contraction.Plain k :=
    fun h => hne (Subtype.ext (h _ _ (mem_fiber.mp (hm.sub.1 x.property))
      (mem_fiber.mp (hm.sub.1 y.property))))
  have hd (z : ↥Z) : (neigh (Blocks.part C.packing Z) z).card = 2 := by
    have h₁ := h.subcubic z
    change (neigh (Blocks.part C.packing Z) z).card ≤ 3 at h₁
    have h₂ := hm.degree (sturdy_of_member (X.member k C.subcubic (three k hk)) (three k hk))
      (fun e => (X.physical e).ne) _ z.property
    rw [← X.vertex_measure k hm.sub.1 z] at h₂
    have := hh z
    omega
  have hn (z : ↥Z) (h₁ : z ≠ x) (h₂ : z ≠ y) : ¬C.Corner z.val := by
    intro hc
    apply h₃ _ z.property hc
    rw [← heq _ z.property (fun he => h₁ (Subtype.ext he)) (fun he => h₂ (Subtype.ext he))]
    exact (X.vertex_measure k hm.sub.1 z).symm.trans (hd z)
  have ha : (Blocks.part C.packing Z).Adj x y := by
    obtain ⟨v,hv,hhv⟩ := hm.branch
    let z : ↥Z := ⟨v,hv⟩
    have h₄ : (X.insideAt k z.val).card = 3 := hhv
    by_cases h₁ : z = x
    · rw [h₁] at h₄
      exact X.adjacent_in_cycle k hm.sub.1 x y h₄ (hd x) hn
    by_cases h₂ : z = y
    · rw [h₂] at h₄
      exact (X.adjacent_in_cycle k hm.sub.1 y x h₄ (hd y) (fun w hw hv => hn w hv hw)).symm
    rw [← heq _ z.property (fun he => h₁ (Subtype.ext he)) (fun he => h₂ (Subtype.ext he)),
      ← X.vertex_measure k hm.sub.1 z,hd z] at h₄
    contradiction
  exact h.cycle hd ha (Cover.Augmentation.long_cycle k hm.sub.1 hr hex x y hne ha hd hn)


lemma quiet_ends (hr : C.RingMember k) (hex : ¬ C.Exceptional k) (ha : X.EffectiveCorners k)
    (hm : Narrow X.a X.b (fiber k) Z) (hquiet : ∀ v ∈ Z, ¬ X.Active k v) :
    ∃ x y : ↥(Blocks.shore (fiber k) Z), ∃ a b : ↥(fiber k), x ≠ y ∧
      a ∉ Blocks.shore (fiber k) Z ∧ b ∉ Blocks.shore (fiber k) Z ∧
      (inside k).Adj a x.val ∧ (inside k).Adj b y.val ∧
      Strict (Blocks.part (inside k) (Blocks.shore (fiber k) Z)) x y := by
  have hk := nonplain_ring k hr
  have hst := sturdy_of_member (X.member k C.subcubic (three k hk)) (three k hk)
  obtain ⟨x,y,e,d,hc,hx,hy,hne,dx,dy,heq⟩ :=
    hm.ends hst (fun e => (X.physical e).ne) (X.small k C.subcubic)
  have hs := X.narrow_packing_strict k hm hr hex x y hne dx dy heq
    (fun v hv hcorner h₂ => hquiet _ hv (ha _ (hm.sub.1 hv) hcorner h₂))
  let σ := Adaptive.relabel hm.sub.1
  have side {f : X.Wire} {w : ↥Z} (hf : f ∈ crosses X.a X.b (fiber k) Z)
      (hw : OuterSite X.a X.b Z f w.val) :
      ∃ a : ↥(fiber k), a ∉ Blocks.shore (fiber k) Z ∧ (inside k).Adj a (σ w).val := by
    obtain ⟨_,h₁,h₂,_⟩ := mem_filter.mp hf
    have hg := (X.interior k (e:=f) h₁ h₂).1
    rcases hw with ⟨hh,hz⟩|⟨hh,hz⟩
    · refine ⟨⟨_,h₂⟩,mt Blocks.mem_shore.mp hz,?_⟩
      change C.packing.Adj (X.b f) w.val
      rwa [← hh,C.packing.adj_comm]
    refine ⟨⟨_,h₁⟩,mt Blocks.mem_shore.mp hz,?_⟩
    change C.packing.Adj (X.a f) w.val
    rwa [← hh]
  obtain ⟨a,ha',ha⟩ := side (w:=x) (by rw [hc];simp) hx
  obtain ⟨b,hb',hb⟩ := side (w:=y) (by rw [hc];simp) hy
  exact ⟨σ x,σ y,a,b,σ.injective.ne hne,ha',hb',ha,hb,sub_strict hm.sub.1 hs⟩

theorem shore_strict (hr : C.RingMember k) (hex : ¬ C.Exceptional k) (he : X.EffectiveCorners k)
    (hm : Narrow X.a X.b (fiber k) Z) (hquiet : ∀ v ∈ Z, ¬ X.Active k v)
    {x y : ↥(Blocks.shore (fiber k) Z)} {a b : ↥(fiber k)}
    (hxy : x ≠ y) (ha : a ∉ Blocks.shore (fiber k) Z) (hb : b ∉ Blocks.shore (fiber k) Z)
    (hx : (inside k).Adj a x.val) (hy : (inside k).Adj b y.val) :
    Strict (Blocks.part (inside k) (Blocks.shore (fiber k) Z)) x y := by
  obtain ⟨u,v,c,d,huv,hc,hd,hu,hv,hs⟩ := X.quiet_ends hr hex he hm hquiet
  have hg := all_edges (X.minimal_shore hm).size huv hc hd hu hv
  have mem {w : ↥(Blocks.shore (fiber k) Z)} {z : ↥(fiber k)}
      (hz : z ∉ Blocks.shore (fiber k) Z) (hw : (inside k).Adj z w.val) : w = u ∨ w = v := by
    exact (hg _ hz _ w.property hw).imp (fun h => Subtype.ext h.2) (fun h => Subtype.ext h.2)
  rcases mem (w:=x) ha hx with rfl|rfl <;> rcases mem (w:=y) hb hy with rfl|rfl
  · contradiction
  · exact hs
  · exact Marked.switch hs
  contradiction

end Gap.Ear.Wiring


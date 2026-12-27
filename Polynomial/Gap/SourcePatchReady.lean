import Gap.SourcePatchOrder
import Gap.SourceSafe

/-! Source certificates for an expansion at an inactive two-edge
shore. The certificate can also be used after an exterior pair is
replaced by one protected label. -/
noncomputable section
namespace Gap.Source
open Finset Sum Labelled Circle.Stem Slots Terminal
open scoped Classical
variable {X V D E : Type} [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X]
    [Fintype E] [Fintype D] {G : SimpleGraph V} {p c a : V} {A B : E → V} {f : V → ℕ}
    {L : Exterior X V D} {d : D} {Z : Finset V}

open Adaptive Shore Lines

structure Quiet (G : SimpleGraph V) (act : V → Prop) (Z : Finset V) : Prop where
  shore : MinimalShore G Z
  inactive : ∀ i ∈ Z, ¬act i
  terms : ∃ x y : ↥Z, ∃ u v, x ≠ y ∧ u ∉ Z ∧ v ∉ Z ∧
    G.Adj u x.val ∧ G.Adj v y.val ∧ Strict (Blocks.part G Z) x y

def Start (G : SimpleGraph V) (act : V → Prop) (Z : Finset V) (p a : V) : Prop :=
  ∃ H ≤ G, ConnectedOn H univ 2 ∧ ∃ i, (neigh H i).card = 2 ∧ i ≠ p ∧
    (i ∉ Z → act i) ∧ (i ∈ Z → (neigh H a).card ≤ 2)

variable {act : V → Prop} {u v : V} {T F : Finset V} {e : D}

theorem Quiet.mobile (hz : Quiet G L.Effective Z) (hd : Subcubic G) (hp : p ∉ Z)
    (ha : a ∉ Z) (hne : p ≠ a) (he : Exit L a d)
    (h : Start G L.Effective Z p a) (e : D) :
    Mobile L.a L.b L.z (Assessed L.a L.b (Quote G L p a d e)) := by
  obtain ⟨H,hh,hb,c,h₂,hcp,hact,hthin⟩ := h
  obtain ⟨x,y,u,v,hxy,hu,hv,hx,hy,hs⟩ := hz.terms
  have hd' := down hd hh
  exact @Patch.ordered X V D _ _ _ _ _ G p c a L d Z u v x y H (nonseparable hb hd') hd' hh
    h₂ hcp hp ha hne.symm he hact hthin hz.shore.size hxy hu hv hx hy hs e hz.inactive

theorem Start.low (hb : ConnectedOn G univ 2)
    (hc : c ≠ p) (hd : (neigh G c).card = 2) (he : act c) (hz : c ∉ Z) :
    Start G act Z p a :=
  ⟨G,le_rfl,hb,c,hd,hc,fun _ => he,fun h => (hz h).elim⟩

theorem Start.off (hb : ConnectedOn G univ 2)
    (hc : c ≠ p) (hd : (neigh G c).card = 3) (he : act c) (hz : c ∉ Z)
    (hr : Removable G c) : Start G act Z p a := by
  obtain ⟨u,hu,hs⟩ := hr
  exact ⟨_,break_le _ _ _,hs.delete hb hu,c,by rw [← Shore.singleton,ends hu
    (by rwa [Shore.singleton])],hc,fun _ => he,fun h => (hz h).elim⟩

theorem Start.active (ht : MinimalShore G T) (hd : Subcubic G) (hp : p ∉ T)
    (dis : Disjoint Z T)
    (pair : ∀ i, (neigh G i).card = 3 →
      ∃ j ∈ F, ∃ k ∈ F, j ≠ k ∧ G.Adj i j ∧ G.Adj i k)
    (active : ∀ i ∈ F, (neigh G i).card = 2 → act i)
    (he : ∃ i ∈ T, act i) : Start G act Z p a := by
  obtain ⟨H,hh,hb,c,hc,h₂,he⟩ :=
    ht.localize hd (fun i _ => pair i) (fun i _ => active i) he
  exact ⟨H,hh.1,hb,c,h₂,ne_of_mem_of_not_mem hc hp,fun _ => he,
    fun h => (disjoint_left.mp dis h hc).elim⟩

theorem Start.removable (hz : MinimalShore G Z) (hne : Z.Nonempty)
    (hd : Subcubic G) (hp : p ∉ Z) (ha : a ∉ Z) (hc : (neigh G a).card = 3)
    (hr : Removable G a)
    (pair : ∀ i, (neigh G i).card = 3 →
      ∃ j ∈ F, ∃ k ∈ F, j ≠ k ∧ G.Adj i j ∧ G.Adj i k) :
    Start G act Z p a := by
  obtain ⟨u,hu,hs⟩ := hr
  have hu' : u ∉ Z := by
    intro hj
    have h := hs Zᶜ (mem_compl.mpr ha) (by simp [hj])
    rw [Shore.flip,hz.size] at h
    contradiction
  let H := breakAt G a u
  have h : Change G H Zᶜ :=
    ⟨break_le _ _ _,fun _ _ he hn => ⟨he,by simp at hn;grind,by simp at hn;grind⟩⟩
  have hz' := h.minimal (hs.delete hz.base hu) (disjoint_left.mpr fun _ h => mem_compl.mp h) hz
  have pair' (i) (hi : i ∈ Z) (hh : (neigh H i).card = 3) :
      ∃ j ∈ F, ∃ k ∈ F, j ≠ k ∧ H.Adj i j ∧ H.Adj i k := by
    have hh' := h.neigh_eq (u:=i) (by simp [hi])
    rw [hh'] at hh
    simpa only [← mem_neigh,hh'] using pair i hh
  obtain ⟨K,hk,hb,c,hcz,h₂,_⟩ := hz'.localize (A:=fun _ => True) (down hd h.1) pair'
    (by intros; trivial) (by obtain ⟨i,hi⟩ := hne; exact ⟨i,hi,trivial⟩)
  refine ⟨K,hk.1.trans h.1,hb,c,h₂,ne_of_mem_of_not_mem hcz hp,fun hn => (hn hcz).elim,?_⟩
  intro _
  rw [hk.neigh_eq ha,← Shore.singleton,show Shore.d H {a} = 2 from ends hu (by rwa [Shore.singleton])]

end Gap.Source

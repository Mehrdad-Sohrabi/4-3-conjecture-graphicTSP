import Gap.AdaptiveHotSetup

/-! Pricing two cubic outlets when every branching two-edge shore
away from the outlets contains an effective site. -/
noncomputable section
namespace Gap.Source
open Finset Labelled Slots Lines Shore
open scoped Classical
variable {X V D : Type} [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X]
    [Fintype D] {G H : SimpleGraph V} {p c a x q : V} {C U Y Z S : Finset V}
    {L : Exterior X V D} {d e : D}

omit [Fintype X] in
theorem mobile_hot (hg : G.Connected) (hb : Bridgeless G) (hd : Subcubic G)
    (hpair : ∀ i, (neigh G i).card = 3 →
      ∃ j ∈ C, ∃ k ∈ C, j ≠ k ∧ G.Adj i j ∧ G.Adj i k)
    (hactive : ∀ i ∈ C, (neigh G i).card = 2 → L.Effective i)
    (_htri : Triangles G C)
    (hq : (neigh G q).card = 3)
    (hhot : ∀ S : Finset V, p ∉ S → q ∉ S → Adaptive.Rich G S → ∃ i ∈ S, L.Effective i)
    (hex : ∃ S : Finset V, p ∉ S ∧ q ∉ S ∧ Adaptive.Rich G S)
    (hne : p ≠ q) (hl : L.Linked p q) (ha : Exit L q d) (hp : Exit L p e) :
    Mobile L.a L.b L.z (Assessed L.a L.b (Quote G L p q d e)) := by
  intro Y F fy dy ff A B y j hn hs ht
  have h : Relay L A B y j := ⟨ht,hn,hs⟩
  have hh (S : Finset V) (hp : p ∉ S) (hq : q ∉ S) (hr : Adaptive.Rich G S) :
      ∃ i ∈ S, (h.network p).Effective i := by
    obtain ⟨i,hi,he⟩ := hhot S hp hq hr
    exact ⟨i,hi,h.effective he⟩
  have hr := hot_outer (Source.base hg hb) hd hpair
    (fun i hi h₂ => h.effective (p:=p) (hactive i hi h₂)) hq hh hex hne
    (h.linked hl) (h.exit ha) (h.exit hp)
  apply Program.map hr.postpone
  intro I f w U _ _ _
  exact h.quote I w U

end Gap.Source

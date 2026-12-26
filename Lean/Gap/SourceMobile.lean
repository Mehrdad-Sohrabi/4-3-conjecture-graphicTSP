import Gap.SourceStationMap

/-! The physical two-site rule is available after processing any
number of other vertices. Its cost and exit decisions therefore hold
in one common distribution across all registered pieces. -/
noncomputable section
namespace Gap.Source
open Finset Labelled Accounts Slots
open scoped Classical
variable {X V D Y F : Type} [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] [Fintype D] [Fintype F]
    {G : SimpleGraph V} {p q : V} {L : Exterior X V D} {d e : D}
    {A B : F → Y} {y : Y} {j : D ↪ F} {C : Finset V}

def Assessed (a b : D → X) (Q : Demand D) : Demand D :=
  fun I _ w B => (∀ i, 0 < w i) → Law a b w B → Q I w B

omit [Fintype X] [Fintype Y] in
theorem Relay.quote (h : Relay L A B y j) (I : Type) [Fintype I]
    (w : I → ℝ) (U : I → F → Bool)
    (hr : Quote G (h.network p) p q (j d) (j e) I w U) :
    Assessed L.a L.b (Quote G L p q d e) I w (fun i => U i ∘ j) := by
  intro hp hw
  obtain ⟨r,s,m,h₁,h₂,hd,hc⟩ := hr
  refine ⟨r,s,m,h₁,h₂,?_,hc⟩
  intro i
  have hi := hd i
  exact ⟨hi.symm,hi.supp,hi.connected,fun v => by rw [h.load _ p]; exact hi.parity v,
    hw.even i,fun x _ => hw.saturated i (hp i) x⟩

omit [Fintype X] in
theorem mobile_two (hg : G.Connected) (hb : Bridgeless G) (hd : Subcubic G)
    (hpair : ∀ i, (neigh G i).card = 3 →
      ∃ j ∈ C, ∃ k ∈ C, j ≠ k ∧ G.Adj i j ∧ G.Adj i k)
    (hactive : ∀ i ∈ C, (neigh G i).card = 2 → L.Effective i)
    (htri : Triangles G C)
    (haway : ∀ S : Finset V, p ∉ S → q ∉ S →
      ∀ i ∈ S, (neigh G i).card = 3 → Shore.d G S ≠ 2)
    (hne : p ≠ q) (hl : L.Linked p q) (ha : Exit L q d) (hp : Exit L p e)
    (he : ∃ i, Inner p q i ∧ L.Effective i) :
    Mobile L.a L.b L.z (Assessed L.a L.b (Quote G L p q d e)) := by
  intro Y F fy dy ff A B y j hn hs ht
  have h : Relay L A B y j := ⟨ht,hn,hs⟩
  obtain ⟨u,hu,ha'⟩ := he
  have hr := section_eleven_full hg hb hd hpair
    (fun i hi h₂ => h.effective (p:=p) (hactive i hi h₂)) htri haway hne (h.linked hl)
    (h.exit ha) (h.exit hp) ⟨u,hu,h.effective ha'⟩
  apply Program.map hr.postpone
  intro I f w U _ _ _
  exact h.quote I w U

end Gap.Source

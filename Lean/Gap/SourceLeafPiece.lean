import Gap.SourceLeafInner

/-! Graph hypotheses for the strict two-terminal saving on the
exceptional branch. The cycle case follows directly by traversal. -/
noncomputable section
namespace Gap.Source
open Finset Slots Lines Shore Blocks
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {p a c x : V} {C Y : Finset V} {eff : V → Prop}

/-- Equation (3) with the two physical terminals. -/
def Strict (G : SimpleGraph V) (p x : V) : Prop :=
  ∃ m n, Tour G m ∧ OpenTour G p x n ∧
    length m + 2 * length n ≤ 4 * (Fintype.card V : ℝ) - 6

structure Piece (G : SimpleGraph V) (p x : V) : Prop where
  distinct : p ≠ x
  base : ConnectedOn G univ 2
  subcubic : Subcubic G
  left : (neigh G p).card = 2
  right : (neigh G x).card = 2
  cuts : ∀ S : Finset V, p ∉ S → x ∉ S →
    ∀ i ∈ S, (neigh G i).card = 3 → 3 ≤ d G S

theorem Piece.cycle (h : Piece G p x) (hc : ∀ i, (neigh G i).card = 2)
    (he : G.Adj p x) (hn : 4 ≤ Fintype.card V) : Strict G p x := by
  have hd (i) : deg (m G) i = 2 := by
    simp only [deg,m,← card_filter]
    exact hc _
  have ht : Tour G (m G) := by
    refine ⟨fun i j => by simp [m,G.adj_comm i j],fun i j h => ite_eq_right h,
      fun i => by rw [hd]; decide,?_⟩
    rintro S ⟨i,hi⟩ hne
    obtain ⟨j,hj⟩ : ∃ j, j ∉ S := by by_contra! hh; exact hne (eq_univ_of_forall hh)
    exact Nat.lt_of_lt_of_le (by decide : 0 < 2) (h.base S i (mem_univ _) hi j (mem_univ _) hj)
  obtain ⟨n,ho,hl⟩ := Adjacent.shorter he h.right ht
  have hh : length (m G) = (Fintype.card V : ℝ) := by simp [length,hd]
  exact ⟨_,_,ht,ho,by linarith [show (4:ℝ) ≤ Fintype.card V by exact_mod_cast hn]⟩

namespace Leaf
variable (h : Leaf G p c x Y)
include h
local notation "W" => (insert p Y)
local notation "K" => (part G W)

theorem piece (hg : Components G p a C eff) (ha : a ∉ Y) (hc : (neigh G c).card = 3) :
    Piece K (port p Y) h.tip := by
  have away (S : Finset ↥W) (hp : port p Y ∉ S) :
      p ∉ S.image Subtype.val ∧ a ∉ S.image Subtype.val ∧ c ∉ S.image Subtype.val := by
    have hn (i) (hi : i ∈ S.image Subtype.val) : i ∈ Y := by
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      exact (mem_insert.mp j.property).resolve_left fun e =>
        hp ((Subtype.ext e : j = port p Y) ▸ hj)
    exact ⟨fun he => h.endpt (hn _ he),fun he => ha (hn _ he),fun he => h.before (hn _ he)⟩
  have bound (S : Finset ↥W) (hp : port p Y ∉ S) (hs : S.Nonempty) : 2 ≤ d K S := by
    obtain ⟨hp',ha',_⟩ := away S hp
    rw [← h.cut S hp]
    exact Slice.after_cut hg.base hg.away h.head hc (fun _ => h.degree)
      _ (hs.image _) hp' ha'
  refine ⟨h.different,?_,hg.cubic.part _,h.port_degree,h.tip_degree,?_⟩
  · intro S i _ hi j _ hj
    by_cases hp : port p Y ∈ S
    · rw [← Shore.flip]
      exact bound _ (by simp [hp]) ⟨j,mem_compl.mpr hj⟩
    exact bound _ hp ⟨i,hi⟩
  intro S hp hx i hi h₃
  obtain ⟨hp',ha',hc'⟩ := away S hp
  have hx' : x ∉ S.image Subtype.val := by
    intro he
    obtain ⟨j,hj,he⟩ := mem_image.mp he
    exact hx ((Subtype.ext he : j = h.tip) ▸ hj)
  rw [h.other_degree i (ne_of_mem_of_not_mem hi hp) (ne_of_mem_of_not_mem hi hx)] at h₃
  have hl := hg.away _ hp' ha' _ (mem_image_of_mem Subtype.val hi) h₃
  rwa [break_eq h.head,ite_eq_left (by simp [hc',hx']),add_zero,h.cut S hp] at hl

end Leaf
end Gap.Source

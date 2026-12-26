import Gap.SourceTagged

/-!
# Compressing the exceptional branch to a single virtual edge

The small graph has vertex set Y together with its terminal p. The
outer graph keeps p as well. The external labels are reassigned only
at sites of Y. No new vertex outside Y is charged in the expansion.
-/
noncomputable section
namespace Gap.Source
open Finset Slots Lines Shore Labelled
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {p a c x : V} {C Y : Finset V} {eff : V → Prop}

structure Leaf (G : SimpleGraph V) (p c x : V) (Y : Finset V) : Prop where
  distinct : p ≠ c
  missing : ¬ G.Adj p c
  endpt : p ∉ Y
  before : c ∉ Y
  after : x ∈ Y
  head : G.Adj c x
  degree : (neigh G x).card = 3
  contacts : (neigh G p ∩ Y).card = 2
  remaining : (neigh G p \ Y).card = 1
  only : ∀ i ∉ Y, i ≠ p → ∀ j ∈ Y, G.Adj i j → i = c ∧ j = x

namespace Leaf
variable (h : Leaf G p c x Y)

def outer (G : SimpleGraph V) (p c : V) (Y : Finset V) (hpc : p ≠ c) :
    SimpleGraph ↥Yᶜ where
  Adj i j := G.Adj i.val j.val ∨ (i.val = p ∧ j.val = c) ∨ (i.val = c ∧ j.val = p)
  symm := ⟨fun _ _ he => he.elim (fun hh => .inl hh.symm) (by tauto)⟩
  loopless := ⟨fun _ h => h.elim (fun ha => ha.ne rfl) (by grind)⟩

abbrev outside := outer G p c Y h.distinct
abbrev inside := Blocks.part G (insert p Y)
def top : ↥Yᶜ := ⟨p,mem_compl.mpr h.endpt⟩
def start : ↥Yᶜ := ⟨c,mem_compl.mpr h.before⟩
def port (p : V) (Y : Finset V) : ↥(insert p Y) := ⟨p,mem_insert_self _ _⟩
def tip : ↥(insert p Y) := ⟨x,mem_insert_of_mem h.after⟩

include h

theorem virtual : h.outside.Adj h.top h.start := .inr (.inl ⟨rfl,rfl⟩)

theorem different : port p Y ≠ h.tip :=
  fun he => (ne_of_mem_of_not_mem h.after h.endpt).symm (congrArg Subtype.val he)

theorem top_degree : (neigh h.outside h.top).card = 2 := by
  have eq : (neigh h.outside h.top).image Subtype.val = insert c (neigh G p \ Y) := by
    ext j
    rw [mem_image,mem_insert,mem_sdiff,mem_neigh]
    constructor
    · rintro ⟨i,hi,rfl⟩
      rcases mem_neigh.mp hi with he|⟨_,he⟩|⟨he,_⟩
      · exact .inr ⟨he,mem_compl.mp i.property⟩
      · exact .inl he
      exact (h.distinct he).elim
    rintro (rfl|⟨he,ho⟩)
    · exact ⟨h.start,mem_neigh.mpr h.virtual,rfl⟩
    exact ⟨⟨j,mem_compl.mpr ho⟩,mem_neigh.mpr (.inl he),rfl⟩
  rw [← card_image_of_injective _ Subtype.val_injective,eq,
    card_insert_of_notMem (by simp [mem_neigh,h.missing]),h.remaining]

theorem outer_subcubic (hd : Subcubic G) : Subcubic h.outside := by
  intro i
  have hi := mem_compl.mp i.property
  by_cases hip : i.val = p
  · have eq : i = h.top := Subtype.ext hip
    change (neigh h.outside i).card ≤ 3
    rw [eq,h.top_degree]; decide
  let send := fun j : ↥Yᶜ => if i.val = c ∧ j.val = p then x else j.val
  have hm (j : ↥Yᶜ) : j.val ≠ x :=
    fun eq => mem_compl.mp j.property (eq.symm ▸ h.after)
  refine le_trans (card_le_card_of_injOn send ?_ ?_) (hd i.val)
  · intro j hj
    apply mem_neigh.mpr
    unfold send
    split
    · rename_i he; rw [he.1]; exact h.head
    rcases mem_neigh.mp hj with he|⟨he,_⟩|he
    · exact he
    · exact (hip he).elim
    contradiction
  intro j _ k _ he
  have := hm j
  have := hm k
  apply Subtype.ext
  unfold send at he
  split_ifs at he <;> grind

theorem outer_two (hg : TwoConnected G) : TwoConnected h.outside := by
  intro r S hr hs ho
  by_contra! hn
  let inside := if r.val = p then h.start else h.top
  have hir : inside ≠ r := by
    have := h.distinct
    unfold inside
    split <;> intro he <;> have hh := congrArg Subtype.val he <;>
      simp only [top,start] at hh <;> grind
  let q := fun i => if hi : i ∈ Yᶜ then (⟨i,hi⟩ : ↥Yᶜ) else inside
  have keep (i : ↥Yᶜ) : q i.val = i := by simp [q,mem_compl.mp i.property]
  have away (i) (hi : i ≠ r.val) : q i ≠ r := by
    unfold q
    split
    · exact fun e => hi (congrArg Subtype.val e)
    exact hir
  have eq (i j) (hi : i ∉ Y) (hj : j ∈ Y) (he : G.Adj i j) :
      q i = q j ∨ h.outside.Adj (q i) (q j) := by
    have h' : i = p ∨ i = c := or_iff_not_imp_left.mpr fun hne => (h.only _ hi hne _ hj he).1
    have huv : (q i).val = i := by simp [q,hi]
    have hv : q j = inside := by simp [q,hj]
    rw [hv]
    have hi' : inside.val = p ∨ inside.val = c := by unfold inside; split <;> simp [top,start]
    by_cases heq : (q i).val = inside.val
    · exact .inl (Subtype.ext heq)
    exact .inr (.inr (by grind))
  have lift (i j) (he : G.Adj i j) : q i = q j ∨ h.outside.Adj (q i) (q j) := by
    by_cases hi : i ∈ Y <;> by_cases hj : j ∈ Y
    · left; simp [q,hi,hj]
    · exact (eq _ _ hj hi he.symm).imp Eq.symm SimpleGraph.Adj.symm
    · exact eq _ _ hi hj he
    right; left
    simpa [q,hi,hj]
  obtain ⟨u,hu⟩ := hs
  obtain ⟨v,hv,hvr⟩ := ho
  let T := univ.filter fun i => q i ∈ S
  have mem (i) : i ∈ T ↔ q i ∈ S := by simp [T]
  have out : r.val ∉ T := by simpa [mem,keep]
  obtain ⟨i,hi,j,hj,hjr,he⟩ := hg r.val T out ⟨u.val,by simpa [mem,keep]⟩
    ⟨v.val,by simpa [mem,keep],fun e => hvr (Subtype.ext e)⟩
  have hi' := (mem _).mp hi
  have hj' : q j ∉ S := fun hh => hj ((mem _).mpr hh)
  exact hn _ hi' _ hj' (away _ hjr)
    ((lift _ _ he).resolve_left (ne_of_mem_of_not_mem hi' hj'))

end Leaf
end Gap.Source

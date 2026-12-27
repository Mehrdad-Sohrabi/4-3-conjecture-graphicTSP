import Gap.SourceLeafLaw

/-!
# From an obstruction to one explicit two-terminal piece

Every cubic vertex of the inner piece has two corner neighbors.
The two new terminals have at least one each. In particular, in the
completion no cubic vertex is incident to two subdivided edges.
-/
noncomputable section
namespace Gap.Source
open Finset Slots Blocks
open scoped Classical
variable {X V D : Type} [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X]
    [Fintype D] {G : SimpleGraph V} {p a c x r : V} {Y C : Finset V}
    {L : Exterior X V D} {d e : D} {eff : V → Prop}

def Triangles (G : SimpleGraph V) (C : Finset V) :=
  ∀ i j k, G.Adj i j → G.Adj j k → G.Adj k i → i ∈ C

def Core (G : SimpleGraph V) (p x i : V) :=
  i = p ∨ i = x ∨ (neigh G i).card = 3

structure KernelPiece (G : SimpleGraph V) (p x : V) : Prop extends Piece G p x where
  noncycle : ∃ i, (neigh G i).card = 3
  pair : ∀ i, (neigh G i).card = 3 →
    ∃ j k, Core G p x j ∧ Core G p x k ∧ j ≠ k ∧ G.Adj i j ∧ G.Adj i k
  first : ∃ j, Core G p x j ∧ G.Adj p j
  last : ∃ j, Core G p x j ∧ G.Adj x j
  triangles : ∀ i j k, G.Adj i j → G.Adj j k → G.Adj k i → Core G p x i

namespace Residual

theorem leaf (h : Residual G p a c x r Y C L.Effective) (hg : Components G p a C L.Effective)
    (hl : L.Linked p a) (ha : Exit L a d) (hp : Exit L p e)
    (he : L.Effective c) (hn : ¬ Realizable G L p a d e) :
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
    have ht := hg.joined h.connected ⟨_,hi,he⟩
    exact hn (.inr (.inr (ht.rule hi he h.source hc.symm
      (.inr ⟨hr,j,h.branch.inside _ hj,ne_of_mem_of_not_mem hj h.branch.incoming,hrj⟩) hl ha hp)))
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

variable (h : Residual G p a c x r Y C eff)
include h
local notation "W" => (insert r Y)
local notation "K" => (part G W)
local notation "P" => (Leaf.port r Y)

theorem piece (hg : Components G p a C eff) (b : Leaf G r c x Y) : Piece K P b.tip := by
  rcases h.terminal with rfl|rfl
  · exact b.piece hg (fun he => (h.branch.inside _ he).2 rfl) h.source
  exact b.piece hg.rev (fun he => (h.branch.inside _ he).1 rfl) h.source

theorem core (hg : Components G p a C eff) (b : Leaf G r c x Y)
    (i : ↥W) (hc : i.val ∈ C) : Core K P b.tip i := by
  by_cases hp : i = P
  · exact .inl hp
  by_cases hx : i = b.tip
  · exact .inr (.inl hx)
  have hy := (mem_insert.mp i.property).resolve_left fun he => hp (Subtype.ext he)
  have h₁ := hg.base {i.val} i.val (mem_univ _) (mem_singleton_self _) p (mem_univ _)
    (by simp [(h.branch.inside _ hy).1.symm])
  rw [Shore.singleton] at h₁
  have h₂ : (neigh G i.val).card ≤ 3 := hg.cubic i.val
  have hno : (neigh G i.val).card ≠ 2 := fun hh => h.inactive _ hy (hg.active _ hc hh)
  exact .inr (.inr (by rw [b.other_degree i hp hx]; omega))

theorem first (hg : Components G p a C eff) (b : Leaf G r c x Y) :
    ∃ j, Core K P b.tip j ∧ (K).Adj P j := by
  obtain ⟨j,hj,hc,he,_⟩ := h.direct
  exact ⟨⟨j,mem_insert_of_mem hj⟩,h.core hg b _ hc,he⟩

theorem last (hg : Components G p a C eff) (b : Leaf G r c x Y) :
    ∃ j, Core K P b.tip j ∧ (K).Adj b.tip j := by
  obtain ⟨j,hj,k,hk,hjk,hxj,hxk⟩ := hg.pair x b.degree
  by_cases hjc : j = c
  · have hkw := (b.keep _ b.after k hxk).resolve_right (fun he => hjk (hjc.trans he.2.symm))
    exact ⟨⟨k,hkw⟩,h.core hg b _ hk,hxk⟩
  have hjw := (b.keep _ b.after j hxj).resolve_right (fun he => hjc he.2)
  exact ⟨⟨j,hjw⟩,h.core hg b _ hj,hxj⟩

theorem pair (hg : Components G p a C eff) (b : Leaf G r c x Y)
    (i : ↥W) (hd : (neigh K i).card = 3) :
    ∃ j k, Core K P b.tip j ∧ Core K P b.tip k ∧ j ≠ k ∧ (K).Adj i j ∧ (K).Adj i k := by
  have hip : i ≠ P := by rintro rfl; rw [b.port_degree] at hd; contradiction
  have hix : i ≠ b.tip := by rintro rfl; rw [b.tip_degree] at hd; contradiction
  have hy := (mem_insert.mp i.property).resolve_left fun he => hip (Subtype.ext he)
  rw [b.other_degree i hip hix] at hd
  obtain ⟨j,hj,k,hk,hjk,hij,hik⟩ := hg.pair _ hd
  have mem (j) (he : G.Adj i.val j) := (b.keep _ hy _ he).resolve_right
    (fun hh => hix (Subtype.ext hh.1))
  exact ⟨⟨j,mem _ hij⟩,⟨k,mem _ hik⟩,h.core hg b _ hj,h.core hg b _ hk,
    fun he => hjk (congrArg Subtype.val he),hij,hik⟩

theorem cycle (hg : Components G p a C eff) (b : Leaf G r c x Y)
    (ht : Triangles G C) (hn : ¬ ∃ i, (neigh K i).card = 3) : Strict K P b.tip := by
  have hp := h.piece hg b
  have deg (i : ↥W) : (neigh K i).card = 2 := by
    by_cases hep : i = P
    · exact hep.symm ▸ hp.left
    have hlo := hp.base {i} i (mem_univ _) (mem_singleton_self _) P (mem_univ _)
      (by simp [Ne.symm hep])
    rw [Shore.singleton] at hlo
    have hhi : (neigh K i).card ≤ 3 := hp.subcubic i
    have hno : (neigh K i).card ≠ 3 := fun h' => hn ⟨_,h'⟩
    omega
  obtain ⟨j,hj,he⟩ := h.first hg b
  have hjx : j = b.tip := (hj.resolve_left he.ne.symm).resolve_right fun he => hn ⟨_,he⟩
  subst j
  apply hp.cycle deg he
  by_contra! hlt
  have hsmall (i : ↥W) : neigh K i = univ.erase i := by
    have hsub : neigh K i ⊆ univ.erase i := fun j hj =>
      mem_erase.mpr ⟨(mem_neigh.mp hj).ne.symm,mem_univ _⟩
    apply eq_of_subset_of_card_le hsub
    rw [card_erase_of_mem (mem_univ _),card_univ,deg]; omega
  obtain ⟨j,hj,k,hk,hjk⟩ := one_lt_card.mp (show 1 < (neigh K P).card by rw [deg]; decide)
  have aux (y : ↥W) (hy : y ∈ neigh K P) : y = b.tip := by
    by_contra hyx
    have hyp := (mem_neigh.mp hy).ne.symm
    have hxy := mem_neigh.mp (show y ∈ neigh K b.tip by rw [hsmall]; exact mem_erase.mpr ⟨hyx,mem_univ _⟩)
    have hcy := h.core hg b y (ht _ _ _ (mem_neigh.mp hy).symm he hxy)
    exact hn ⟨_,(hcy.resolve_left hyp).resolve_left hyx⟩
  exact hjk ((aux _ hj).trans (aux _ hk).symm)

theorem kernel (hg : Components G p a C eff) (b : Leaf G r c x Y)
    (ht : Triangles G C) (hn : ¬ Strict K P b.tip) : KernelPiece K P b.tip :=
  ⟨h.piece hg b,by_contra fun hh => hn (h.cycle hg b ht hh),h.pair hg b,h.first hg b,h.last hg b,
   fun _ _ _ hij hjk hki => h.core hg b _ (ht _ _ _ hij hjk hki)⟩

end Residual
end Gap.Source

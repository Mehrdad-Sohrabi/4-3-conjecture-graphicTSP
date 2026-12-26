import Gap.SourcePatchLaw
import Gap.AdaptiveRemove

/-! Read the two boundary labels of a minimal inactive shore directly
in the simple bipolar order, even if that order omits other edges. -/
noncomputable section
namespace Gap.Source
open Finset Sum Labelled Circle.Stem Slots Terminal
open scoped Classical
variable {X V D E : Type} [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X]
    [Fintype E] [Fintype D] {G : SimpleGraph V} {p c a : V} {A B : E → V} {f : V → ℕ}
    {L : Exterior X V D} {d : D} {Z : Finset V}

namespace Patch
variable {u v : V} {x y : ↥Z} {H : SimpleGraph V}

def joins (A B : E → V) (e : E) (u v : V) :=
  (A e = u ∧ B e = v) ∨ (B e = u ∧ A e = v)

omit [Fintype V] in
theorem only (h : Plan G c p A B f)
    (hinj : ∀ i j, A i = A j → B i = B j → i = j) {i j : E}
    (hi : joins A B i u v) (hj : joins A B j u v) : i = j := by
  have := h.desc i
  have := h.desc j
  unfold joins at hi hj
  exact hinj i j (by grind) (by grind)

theorem assigned (h : Patch G L p a c d Z A B f)
    (hinj : ∀ i j, A i = A j → B i = B j → i = j)
    (hz : Shore.d G Z = 2) (hxy : x ≠ y)
    (hu : u ∉ Z) (hv : v ∉ Z) (hx : G.Adj u x.val) (hy : G.Adj v y.val)
    (hs : Strict (Blocks.part G Z) x y) (e : D) (ha : ∀ i ∈ Z, ¬L.Effective i) :
    Mobile L.a L.b L.z (Assessed L.a L.b (Quote G L p a d e)) := by
  have hc := Adaptive.all_edges hz hxy hu hv hx hy
  have ht (i) (hi : i ∈ crossing A B Z) :
      joins A B i u x.val ∨ joins A B i v y.val := by
    have hh := (mem_filter.mp hi).2
    unfold joins
    by_cases ho : A i ∈ Z
    · have := hc _ (hh.mp ho) _ ho (h.host i).symm
      tauto
    have := hc _ ho _ (by_contra fun hn => ho (hh.mpr hn)) (h.host i)
    tauto
  obtain ⟨i,hi,hmin⟩ := exists_min_image Z f ⟨_,x.property⟩
  obtain ⟨j,rfl⟩ := h.down i (ne_of_mem_of_not_mem hi h.outside)
  have hb : B j ∉ Z := fun he => (h.desc _).not_ge (hmin _ he)
  obtain ⟨k,hkj,hk⟩ := h.safe Z j hi hb
  have hj : j ∈ crossing A B Z := mem_filter.mpr ⟨mem_univ _,by simp [hi,hb]⟩
  have hk' : k ∈ crossing A B Z := mem_filter.mpr ⟨mem_univ _,hk⟩
  have hl {w t : V} {g : E} (ho : w ∉ Z) (hj' : joins A B g w t) : tip A B Z g t :=
    hj'.elim (fun hh => .inr ⟨hh.2,hh.1.symm ▸ ho⟩) (fun hh => .inl ⟨hh.2,hh.1.symm ▸ ho⟩)

  have heq (hj₀ : joins A B j u x.val ∨ joins A B j v y.val)
      (hk₀ : joins A B k u x.val ∨ joins A B k v y.val) :
      crossing A B Z = {j,k} := by
    apply Subset.antisymm _ (insert_subset hj (singleton_subset_iff.mpr hk'))
    intro g hg
    rw [mem_insert,mem_singleton]
    rcases hj₀ with hj₀|hj₀ <;> rcases hk₀ with hk₀|hk₀
    · exact (hkj (only h.toPlan hinj hk₀ hj₀)).elim
    · exact (ht _ hg).imp (fun hh => only h.toPlan hinj hh hj₀) (fun hh => only h.toPlan hinj hh hk₀)
    · exact (ht _ hg).symm.imp (fun hh => only h.toPlan hinj hh hj₀) (fun hh => only h.toPlan hinj hh hk₀)
    exact (hkj (only h.toPlan hinj hk₀ hj₀)).elim
  have hh := heq (ht _ hj) (ht _ hk')
  rcases ht _ hj with h₁|h₁
  · have h₂ := (ht _ hk').resolve_left (fun ht => hkj (only h.toPlan hinj ht h₁))
    exact @mobile X V D E _ _ _ _ _ _ G p c a A B f L d Z _ j k _ _ h hi hb hmin hh hkj.symm (hl hu h₁) (hl hv h₂) hxy hs e ha
  have h₂ := (ht _ hk').resolve_right (fun ht => hkj (only h.toPlan hinj ht h₁))
  exact @mobile X V D E _ _ _ _ _ _ G p c a A B f L d Z _ j k _ _ h hi hb hmin hh hkj.symm (hl hv h₁) (hl hu h₂) hxy.symm (Adaptive.Marked.switch hs) e ha

theorem ordered (hg : TwoConnected H) (hd : Subcubic H) (hle : H ≤ G)
    (h₂ : (neigh H c).card = 2) (hne : c ≠ p)
    (hp : p ∉ Z) (ha : a ∉ Z) (hap : a ≠ p) (hex : Exit L a d)
    (hactive : c ∉ Z → L.Effective c) (hthin : c ∈ Z → (neigh H a).card ≤ 2)
    (hz : Shore.d G Z = 2) (hxy : x ≠ y)
    (hu : u ∉ Z) (hv : v ∉ Z) (hx : G.Adj u x.val) (hy : G.Adj v y.val)
    (hs : Strict (Blocks.part G Z) x y) (e : D) (hquiet : ∀ i ∈ Z, ¬L.Effective i) :
    Mobile L.a L.b L.z (Assessed L.a L.b (Quote G L p a d e)) := by
  have hn : 3 ≤ Fintype.card V := by
    have h := card_lt_univ_of_notMem (s := neigh H c) (x := c) (by simp)
    omega
  obtain ⟨f,hf,hdown,hup⟩ := Terminal.st hg hne (card_pos.mp (by omega))
  obtain ⟨E,fe,A,B,adj,hb,lt,hinc,down,hu',hinj,_⟩ := Slice.edge_order hg hn hf hdown
  have up (i) (hic : i ≠ c) (hip : i ≠ p) : ∃ e, B e = i := by
    obtain ⟨j,hj,ht⟩ := hup i hic hip
    obtain ⟨e,he,_⟩ := hu' _ _ hj ht
    exact ⟨_,he⟩
  have h : Patch G L p a c d Z A B f := ⟨⟨hne,fun i => hle (adj i),hb,lt,
    (hinc c).trans h₂.le,fun i => (hinc i).trans (hd i),down,up⟩,hp,ha,hap,
    hex,hactive,fun hc => (hinc a).trans (hthin hc)⟩
  exact @assigned X V D E _ _ _ _ _ _ G p c a A B f L d Z u v x y h hinj hz hxy hu hv hx hy hs e hquiet

end Patch
end Gap.Source

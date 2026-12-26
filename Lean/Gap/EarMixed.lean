import Gap.EarAlmost
import Gap.AccountsClass

/-! # Ears through ordinary and unrestricted members

At a nonsingleton unrestricted member the two exits at a center
use different physical sites. A singleton uses distinct labels. An even auxiliary index set for those labels rules out the
odd-center cases. No cycle or chord in the host is claimed there.
The ordinary members keep their physical rim and pricing rules.
-/
noncomputable section
namespace Gap.Ear
open Finset Links Labelled Contraction
open scoped Classical
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] {L : Ends V E}

def free (L : Ends V E) (x : V) : Rim L x :=
  ⟨2 * Fintype.card E + 4,by omega,
    fun e => ⟨(Fintype.equivFin E e).val,by have := (Fintype.equivFin E e).isLt;omega⟩,
    fun _ _ => True⟩

omit [Fintype V] [DecidableEq V] in
lemma free_distinct (L : Ends V E) (x : V) : Function.Injective (free L x).port :=
  fun _ _ he => (Fintype.equivFin E).injective (Fin.ext (congrArg (@Fin.val (free L x).n) he))

omit [Fintype V] in
lemma free_even (L : Ends V E) (x : V) : ¬ Three (free L x) := by
  rintro ⟨⟨n,h⟩,_⟩
  change 2 * Fintype.card E + 4 = _ at h
  omega

lemma free_ok (hb : noBridge L.a L.b)
    (ha : ∀ K : Finset V, K.Nonempty → ∀ z ∉ K, ∃ e, boundary L K e)
    (x : V) : Adequate (free L x) := by
  refine ⟨?_,fun _ _ _ _ => .inl trivial⟩
  intro S hs
  obtain ⟨e,he⟩ := ha S hs.1 x hs.2.1
  have cross (T : Finset V) (e : E) (h₁ : L.a e ∈ T) (h₂ : L.b e ∉ T) :
      ∃ d, d ≠ e ∧ boundary L T d := by
    obtain ⟨d,hd,hc⟩ := hb T e h₁ h₂
    by_cases hx : L.a d ∈ T
    · exact ⟨d,hd,_,hx,_,hc.mp hx,.inl ⟨rfl,rfl⟩⟩
    exact ⟨d,hd,_,not_not.mp (mt hc.mpr hx),_,hx,.inr ⟨rfl,rfl⟩⟩
  have hd : ∃ d, d ≠ e ∧ boundary L S d := by
    obtain ⟨i,hi,j,hj,⟨hi',hj'⟩|⟨hi',hj'⟩⟩ := he
    · exact cross _ _ (hi'.symm ▸ hi) (hj'.symm ▸ hj)
    obtain ⟨d,hd,hc⟩ := cross Sᶜ e (mem_compl.mpr (hi'.symm ▸ hj)) (by simp [hj',hi])
    exact ⟨d,hd,hc.flip⟩
  obtain ⟨d,hd,hc⟩ := hd
  exact ⟨e,d,he,hc,(free_distinct L x).ne hd.symm⟩

end Gap.Ear

namespace Gap.Cover
open Finset Ear Contraction
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} (C : Cover G)

def code (v : V) : Fin (2 * Fintype.card V + 4) :=
  ⟨(Fintype.equivFin V v).val,by have := (Fintype.equivFin V v).isLt;omega⟩

def contact (k : C.Piece) (e : Edge C.packing G) :=
  if part C.packing e.val.1 = k then e.val.1 else e.val.2

def physical (k : C.Piece) : Rim C.exterior k :=
  ⟨2 * Fintype.card V + 4,by omega,fun e => code (C.contact k e),fun _ _ => True⟩

lemma physical_ok (hg : TwoConnected G) {k : C.Piece} (hp : ¬Contraction.Plain k) :
    Adequate (C.physical k) := by
  refine ⟨?_,fun _ _ _ _ => .inl trivial⟩
  intro S hs
  have step {x y : V} (h : G.Adj x y) (hx : part C.packing x ≠ k) (hy : part C.packing y = k) :
      ∃ e : Edge C.packing G, C.exterior.joins e (part C.packing x) k ∧ C.contact k e = y := by
    obtain ⟨e,he,he'⟩ := host_label h (show part C.packing x ≠ part C.packing y by rwa [hy])
    rw [hy] at he
    exact ⟨_,he,by rcases he' with h|h <;> simp [contact,h,hx,hy]⟩
  obtain ⟨i,j,v,l,hij,hvl,hi,hv,hj,hl,hne⟩ := two_sites hg hp (S : Set C.Piece)
    hs.1 hs.2.1 (fun _ ha _ he hb => hs.2.2 _ ha _ hb (host_adj he))
  obtain ⟨e,he,he'⟩ := step hij (ne_of_mem_of_not_mem hi hs.2.1) hj
  obtain ⟨d,hd,hd'⟩ := step hvl (ne_of_mem_of_not_mem hv hs.2.1) hl
  refine ⟨e,d,⟨_,hi,_,hs.2.1,he⟩,⟨_,hv,_,hs.2.1,hd⟩,?_⟩
  change code (C.contact k e) ≠ code (C.contact k d)
  rw [he',hd']
  exact fun hh => hne ((Fintype.equivFin V).injective (Fin.ext (congrArg (@Fin.val (2 * Fintype.card V + 4)) hh)))

def mixed : Rims C.exterior :=
  fun k => if C.Ordinary k then C.coordinates k else
    if Contraction.Plain k then Ear.free C.exterior k else C.physical k

lemma mixed_ordinary {k : C.Piece} (hk : C.Ordinary k) : C.mixed k = C.coordinates k :=
  ite_eq_left hk

lemma mixed_plain {k : C.Piece} (hk : Contraction.Plain k) :
    C.mixed k = Ear.free C.exterior k := by
  have hn : ¬C.Ordinary k := by
    intro h
    obtain ⟨i,hi,j,hj,hne⟩ := one_lt_card.mp (show 1 < (fiber k).card from
      lt_of_lt_of_le (by decide) (C.ordinary_size h))
    exact hne (hk _ _ (mem_fiber.mp hi) (mem_fiber.mp hj))
  simp [mixed,hk,hn]

lemma mixed_three {k : C.Piece} (h : Three (C.mixed k)) : C.Ordinary k := by
  by_contra hn
  unfold mixed at h
  rw [ite_eq_right hn] at h
  split at h
  · exact free_even _ _ h
  obtain ⟨⟨n,he⟩,_⟩ := h
  change 2 * Fintype.card V + 4 = _ at he
  omega

lemma mixed_adequate (hg : TwoConnected G) (hn : 3 ≤ Fintype.card V)
    {r k : C.Piece} (hk : k ≠ r) : Adequate (C.mixed k) := by
  unfold mixed
  split
  · rename_i h
    rw [C.coordinates_ordinary h]
    obtain ⟨v,hv⟩ := Contraction.onto C.packing r
    exact (C.ordinary_wheel h).adequate hg ⟨v,hv.symm ▸ hk.symm⟩
  split
  · exact free_ok (Contraction.bridgeless _ (hg.bridgeless hn))
      (fun K hk z hz => host_access (hg.connected hn) ⟨z,hz⟩ K Subset.rfl hk) k
  exact C.physical_ok hg (by assumption)

theorem mixed_system (hg : TwoConnected G) (hn : 3 ≤ Fintype.card V) (k : C.Piece) :
    ∃ X : Wiring C.packing G, ∃ prev,
      Timed C.mixed X.labels X.rank ({k}ᶜ) prev X.labels := by
  have h : Earlier C.exterior ({k}ᶜ) ∅ := by
    refine ⟨⟨k,by simp⟩,by simp,?_,?_⟩
    · intro c hc i hi j hj
      simp only [mem_compl,not_not,mem_singleton] at hi hj
      rw [hi,hj]
    intro _ e
    exact (notMem_empty _ e.property).elim
  obtain ⟨F,hF⟩ := Ear.attach (R:=C.mixed) Contraction.loopless (host_access (hg.connected hn) h.root)
    (fun j hj => C.mixed_adequate hg hn (r:=k) (by simpa using hj)) h (fun _ _ => false)
  obtain ⟨r,_,old,ht⟩ := hF.numbering (fun _ => 0)
  have hb := hF.bridgeless
  have he : Wiring.freshUnion (∅ : Finset (Edge C.packing G)) F = F := by
    rw [Wiring.freshUnion_eq,empty_union]
  change Timed C.mixed (Wiring.freshUnion ∅ F) r ({k}ᶜ) old F at ht
  change Labelled.noBridge (startF C.exterior (Wiring.freshUnion ∅ F)) (stopF C.exterior (Wiring.freshUnion ∅ F)) at hb
  rw [he] at ht hb
  exact ⟨⟨F,r,C.packing_host,hb⟩,old,ht⟩

end Gap.Cover

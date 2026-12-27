import Poly.DispatchRun

/-! # Turning the computed ear and contact into the actual local price -/
namespace Poly.Layout.Dispatch
open Trim Gap Gap.Contraction Gap.Links GraphicTSP Finset Gap.Ear Gap.Ear.Wiring
open scoped Classical
attribute [local instance 2500] SetLike.instFintype
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G} {d : Record}
    {o x : C.Piece} {s t : List ℕ} {b : Bank}
    {T K U D H : Finset C.Piece} {q : ↥D}
    {J F B : Finset (Edge C.packing G)}
    {old new : Requests C.Piece (Edge C.packing G)} {g : C.Piece → C.Piece}

theorem isolate_set (h : Trim.Recorded d C) (hg : TwoConnected G)
    (hn : 3 ≤ Fintype.card (Fin n)) (b : Bank)
    {v : Edge C.packing G} {p a : Fin (C.mixed x).n}
    (hh : hanging C.exterior K D x H) (hv : Ear.boundary C.exterior H v)
    (hp : (C.mixed x).port v ≠ p) (ha : (C.mixed x).port v ≠ a) :
    Updates C.exterior K (book d C b) (book d C ((listing d C H,code v)::b)) ∧
    Isolation K D x (C.mixed x) p a (book d C ((listing d C H,code v)::b)) := by
  have hu := book_update h hg hn b (hh.1.trans sdiff_subset) hv
  refine ⟨hu,H,hh,book_valid h hg hn ⟨x,hh.attached.2.1⟩ _ _ Subset.rfl hh.2.2,
    _,hp,ha,?_⟩
  intro e he
  rw [book_store]
  have ht : decode (name d C) (listing d C H) = H := listing_exact h H
  exact reserve h (ht.symm ▸ hh.attached) (ht.symm ▸ he) (ht.symm ▸ hv)

def PlainChoice (C : Cover G) {K D : Finset C.Piece} {q : ↥D}
    {side : Edge C.packing G → Bool} (A : Course C.exterior K D side q)
    (new : Requests C.Piece (Edge C.packing G)) :=
  Twin A C.mixed ∨
    let R := C.mixed q.val
    let p := R.port A.a.val
    let a := R.port A.b.val
    p ≠ a ∧ (Circle.Close p a ∨ R.chord p a ∨ Isolation K D q.val R p a new)

theorem plain_price {A : Course C.exterior K D (old K) q}
    (hk : Private (Separation.graph C.exterior) Tᶜ K)
    (hp : Prior C.exterior T F) (h : Sprout.Run C.exterior (T \ A.used) new J)
    (hb : A.labels ⊆ F) (hj : J ⊆ F) (ha : PlainChoice C A new)
    {r : C.Piece → ℕ} (hr : ∀ i, r (A.head i) < r (A.tail i)) :
    Ranked C.mixed F K (old K) r A.used A.labels := by
  rcases ha with ⟨ht,i,hi,hu,hne,ht'⟩|⟨hne,hs⟩
  · exact .two A i ht hi hu hne ht' hr
  have ht := A.active hk hp hb _ hne
  refine .one A ⟨hne,ht.1,ht.2,?_⟩ hr
  rcases hs with hs|hs|hi
  · exact .inl hs
  · exact .inr (.inl hs)
  exact .inr (.inr (effective A hk.sub_compl h hj hi))

end Poly.Layout.Dispatch

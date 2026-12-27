import Poly.DualRunCheck
namespace Poly.Layout.Physical.Remote
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime Finset Gap Gap.Ear Gap.Contraction
open Poly.Layout Dispatch Trim Poly.Layout.Physical Gap.Ear.Wiring Gap.Missing Gap.Accounts
open Turing.MultiTapeTM ComputableInPolyTime
open scoped Classical
open Poly.Weave
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G}
    {X : Wiring C.packing G} {d : Record} {w : Solution} {r k : C.Piece}
    {v : Fin n} {S : List ℕ} {T : Rows} {P : Fin n → Finset X.Wire}
    {L : ∀ k, Option (X.Pivot k)}
variable {h : Recorded d C} {hw : Written d C X w} {D : List ℕ}
open Gap.Source

theorem central_iff {V : Type} [Fintype V] {I : V → ℕ} {J : SimpleGraph V}
    {vs : List ℕ} {R : Rows} (H : Read I vs R J) (p a : V) :
    central R vs (I p) (I a) ↔
      ((∃ u, Inner p a u ∧ J.Adj p u) ∧ (∃ v, Inner p a v ∧ J.Adj a v)) ∧ Interior J p a := by
  let U := avoid (avoid vs (I p)) (I a)
  have hs : U ⊆ vs := List.Subset.trans List.filter_sublist.subset List.filter_sublist.subset
  have hm (v : V) : I v ∈ U ↔ Inner p a v := by
    simp [U,avoid,H.named,H.inj.ne_iff,Source.Inner,and_comm]
  have hu (t : V) : (U.any fun x => (row R (I t)).contains x) = true ↔
      ∃ i, Inner p a i ∧ J.Adj t i := by
    simp only [List.any_eq_true,List.contains_iff_mem]
    constructor
    · rintro ⟨x,hx,he⟩
      obtain ⟨i,rfl⟩ := (H.names _).mp (hs hx)
      exact ⟨i,(hm i).mp hx,(H.adj _ _).mp he⟩
    rintro ⟨i,hi,hj⟩
    exact ⟨_,(hm _).mpr hi,(H.adj _ _).mpr hj⟩
  unfold central
  dsimp only
  rw [Bool.and_eq_true,Bool.and_eq_true,hu,hu]
  apply and_congr_right
  intro _
  simp only [List.all_eq_true,List.contains_iff_mem]
  constructor
  · intro hh P hp i j hi hj
    have go (x y : V) (hx : Inner p a x) (hy : Inner p a y) (h : P x) : P y :=
      H.propagate hs P h
        (fun u hu v hv he => (hp u v ((hm u).mp (in_decode.mp hu)) ((hm v).mp (in_decode.mp hv)) he).mp)
        (hh _ ((hm _).mpr hx) _ ((hm _).mpr hy))
    exact ⟨go i j hi hj,go j i hj hi⟩
  intro h x hx y hy
  obtain ⟨i,rfl⟩ := (H.names _).mp (hs hx)
  obtain ⟨j,rfl⟩ := (H.names _).mp (hs hy)
  exact (h (fun z => I z ∈ component R U (I i)) (fun u v hu hv he =>
    ⟨H.component_step ((hm _).mpr hv) he,H.component_step ((hm _).mpr hu) he.symm⟩)
      i j ((hm _).mp hx) ((hm _).mp hy)).mp (comp_self hx)

theorem room_read (h : Recorded d C) (k : C.Piece) (s : Trio) :
    let J := cut3 (room (graphInput G,d) (name d C k)) s
    Read (fun x => x.val.val) J.verts (roomRows (order d) J) (subGraph d C k s) := by
  let J := cut3 (room (graphInput G,d) (name d C k)) s
  let z := sub_inside h k s
  refine ⟨fun i j he => Subtype.ext (Fin.ext he),?_,?_⟩
  · intro i
    constructor
    · intro hi
      exact ⟨⟨⟨i,z.bound _ hi⟩,z.contains _ hi⟩,rfl⟩
    rintro ⟨x,rfl⟩
    exact mem_elems.mp (show x.val ∈ elems n J.verts by rw [z.sites];exact x.property)
  intro x y
  rw [roomRows,order_eq h,row_joined x.val.isLt y.val.isLt]
  simp only [joined,Bool.and_eq_true,bne_iff_ne,List.any_eq_true,List.mem_map,Bool.or_eq_true,
    beq_iff_eq]
  constructor
  · rintro ⟨_,_,⟨e,he,rfl⟩,h'⟩
    apply (sub_adj h _ _ _ _).mpr
    rcases h' with rfl|rfl
    · exact .inl he
    exact .inr he
  intro he
  refine ⟨fun hn => he.ne (Subtype.ext (Fin.ext hn)),?_⟩
  rcases (sub_adj h k s x y).mp he with hi|hi
  · exact ⟨_,⟨_,hi,rfl⟩,.inl rfl⟩
  exact ⟨_,⟨_,hi,rfl⟩,.inr rfl⟩

end Poly.Layout.Physical.Remote

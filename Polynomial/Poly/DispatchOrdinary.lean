import Poly.DispatchPrice

/-! # The stage invariant for ordinary ears and three spokes -/
namespace Poly.Layout.Dispatch
open Trim Gap Gap.Contraction Gap.Links GraphicTSP Finset Gap.Ear Gap.Ear.Wiring
open scoped Classical
attribute [local instance 2500] SetLike.instFintype
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G} {o : C.Piece}
    {T K U D : Finset C.Piece} {q : ↥D} {g : C.Piece → C.Piece}
    {B : Finset (Edge C.packing G)} {side : Edge C.packing G → Bool}
    {old new : Requests C.Piece (Edge C.packing G)} {a : C.Piece → ℕ}

structure Ordinary (C : Cover G) (o : C.Piece) (T K D : Finset C.Piece) (g : C.Piece → C.Piece) :
    Prop where
  privateSet : Private (Separation.graph C.exterior) Tᶜ K
  block : Ear.Block C.exterior K D g
  noRoot : o ∉ T
  prior : Prior C.exterior T univ
  parents : Layer.Parents C.exterior (prescribed C.packing) T
  free : ∀ i ∈ D, ¬ rooted C o i

def SettledStep (C : Cover G) (o : C.Piece) (T K U : Finset C.Piece)
    (B : Finset (Edge C.packing G)) (old new : Requests C.Piece (Edge C.packing G))
    (a : C.Piece → ℕ) : Prop :=
  Sprout.Stage C.exterior K U B old new ∧
    Layer.Parents C.exterior (prescribed C.packing) (T \ U) ∧
    FixedStep C o T K U B old new a

theorem Ordinary.step (z : Ordinary C o T K D g) (hd : U ⊆ D)
    (hs : Sprout.Stage C.exterior K U B old new)
    (price : ∀ F J, Prior C.exterior T F → Sprout.Run C.exterior (T \ U) new J → B ⊆ F → J ⊆ F →
      ∀ r : C.Piece → ℕ, (∀ i ∈ U, ∀ j ∈ U, (r i < r j ↔ a i < a j)) →
        (∀ i ∈ U, ∀ j ∉ T, r j < r i) → Ranked C.mixed F K (old K) r U B) :
    SettledStep C o T K U B old new a := by
  have hm : prescribed C.packing ≤ Separation.graph C.exterior :=
    fun _ _ he => host_adj (graph_mono C.packing_host he)
  have hA (i) (hi : i ∈ D) (j) (hj : j ∈ D ∨ j ∉ K) (he : (prescribed C.packing).Adj i j) :
      rooted C o i := .inr ⟨j,he,Layer.faces_out z.privateSet z.block z.prior z.noRoot
        ⟨i,hi⟩ j (hm he) hj⟩
  refine ⟨hs,z.parents.afterTrunk hm z.privateSet z.block.toCollapse hd
    (fun i hi j hj he => (z.free i hi (hA i hi j hj he)).elim),?_⟩
  intro F J hp hj hb hsub r hi he
  refine ⟨.ear (price F J hp hj hb hsub r hi he) (fun i h => z.free i (hd h)),?_,?_⟩
  · intro i hi j hj he
    exact (z.free _ (hd hi) (hA i (hd hi) j
      (hj.imp (fun h => hd h) (mt (fun h => z.privateSet.sub_compl h))) he)).elim
  intro i hi
  exact .inr fun j hj hf => (z.free _ (hd hi) (.inr ⟨j,hj,hf⟩)).elim

theorem Ordinary.course (z : Ordinary C o T K D g) (ho : old K = side)
    (A : Course C.exterior K D side q) (hs : Updates C.exterior K old new)
    (hc : PlainChoice C A new) (ha : ∀ i ∈ A.used, a i = A.height i) :
    SettledStep C o T K A.used A.labels old new a := by
  subst side
  refine z.step A.used_sub ⟨⟨_,A.center⟩,A.used_sub.trans A.sub,A.within,A.solid,
    A.route,hs⟩ ?_
  intro F J hp hj hb hsub r hi he
  apply plain_price z.privateSet hp hj hb hsub hc
  intro i
  have ht := A.tail_mem i
  by_cases hh : A.head i ∈ K
  · have hu := A.head_used i hh
    exact (hi _ hu _ ht).mpr (by rw [ha _ hu,ha _ ht];exact A.height_down i)
  have hm := A.sub (A.used_sub ht)
  exact he _ ht _ (mem_compl.mp ((z.privateSet.closed _ hm _
    ⟨ne_of_mem_of_not_mem hm hh,_,A.joins i⟩).resolve_right hh))

theorem Ordinary.spokes (z : Ordinary C o T K D g) (ho : old K = side)
    {u : C.Piece} (hk : K = {u}) (hd : D = K) (ht : Three (C.mixed u))
    (hs : Spokes C.exterior u (C.mixed u) B) (hw : Within C.exterior K K B)
    (hc : Solid C.exterior K K B) (hr : RouteOut C.exterior K side B) (a : C.Piece → ℕ) :
    SettledStep C o T K K B old old a := by
  subst side D K
  refine z.step Subset.rfl ⟨singleton_nonempty _,Subset.rfl,hw,hc,hr,no_updates _ _ _⟩ ?_
  intro F J hp _ hb _ r _ _
  exact .three rfl ht hs (spokes_active z.privateSet hp _ hs hw hb Contraction.loopless)

end Poly.Layout.Dispatch

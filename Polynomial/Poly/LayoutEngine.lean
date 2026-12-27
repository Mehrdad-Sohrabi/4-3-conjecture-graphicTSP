import Poly.LayoutChoice

/-! # Joint machine for the first split stage and every marked trunk

In the marked case, in addition to the block, preferred physical rails
and pruned tree, the machine returns every direct and virtual link with
its attachment key, and each off-tree point's fixed center and anchor.
-/
namespace Poly.Layout
open Trim Gap Gap.Contraction Gap.Links GraphicTSP GraphicTSP.PolyTime
open Turing.MultiTapeTM ComputableInPolyTime Finset

abbrev Output := Result × Table × List (ℕ × Pair)
abbrev EOut := encPair EX (encPair ET (encList (encPair encUnary EP)))

def frameRows (q : Result) := q.1.2.2.2.2.2.1
def frameNames (q : Result) := q.1.2.2.2.1

def enrich (q : Result) : Output :=
  (q,links (frameRows q) (frameNames q) q.2.2.2,hubs (frameRows q) (frameNames q) q.2.2.2)

def engine (p : State) := enrich (run p)

theorem enrich_time : ComputableInPolyTime enrich EX EOut := by
  have h : ComputableInPolyTime (fun q : Result => q) EX EX := id'
  have ha := h.fst'.snd'.snd'.snd'.snd'.snd'.fst'
  have hv := h.fst'.snd'.snd'.snd'.fst'
  have hw := h.snd'.snd'.snd'
  exact h.prod ((links_time ha hv hw).prod (hubs_time ha hv hw))

theorem engine_time : ComputableInPolyTime engine ES EOut :=
  enrich_time.comp run_time

theorem engine_machine : RunsInPolyTime ES EOut engine :=
  runsInPolyTime_of_computableInPolyTime engine_time

def start (p : Input × ℕ) : State :=
  let s := avoid (pieces p.1.2) p.2
  (p.1,p.2,s.headD p.2,s)

def first (p : Input × ℕ) := engine (start p)

theorem first_time : ComputableInPolyTime first (encPair EI encUnary) EOut := by
  have hi : ComputableInPolyTime (fun p : Input × ℕ => p.1) (encPair EI encUnary) EI := fst _ _
  have ho : ComputableInPolyTime (fun p : Input × ℕ => p.2) (encPair EI encUnary) encUnary := snd _ _
  have hs := avoid_time (pieces_time hi.snd') ho
  exact engine_time.comp (g:=start) (hi.prod (ho.prod ((listHeadDWithInput hs ho).prod hs)))

theorem first_machine : RunsInPolyTime (encPair EI encUnary) EOut first :=
  runsInPolyTime_of_computableInPolyTime first_time

open scoped Classical
attribute [local instance 2500] SetLike.instFintype
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G} {d : Record}
    {s t : List ℕ} {r o x : C.Piece} {q : Result}

def Listed {V : Type} {I : V → ℕ} {vs : List ℕ} {A : Rows} {G : SimpleGraph V}
    {w : Wood} {T : Links.Tree V} {D : V → Prop}
    (hc : Carved I vs A G w T D) (l : Table) (m : List (ℕ × Pair)) :=
  ∀ (port : V → V → Option ℕ),
    ∃ H : (T.pieces D G port).Centers hc.trunk.regrade,
      Function.Injective (fun e => (hc.link H e).1) ∧
      (∀ u, u ∈ l ↔ ∃ e : H.Label, hc.link H e = u) ∧
      ∀ z : T.Remote D, (I z.val,I (H.hub (T.group D G z)).val,I (H.anchor (T.group D G z))) ∈ m

theorem listed {V : Type} [Fintype V] {I : V → ℕ} {vs : List ℕ} {A : Rows} {G : SimpleGraph V}
    {w : Wood} {T : Links.Tree V} {D : V → Prop} [Nontrivial (T.KeptV D)]
    (hc : Carved I vs A G w T D) (hg : TwoConnected G) :
    Listed hc (links A vs w) (hubs A vs w) := by
  intro port
  obtain ⟨H,he⟩ := hc.build hg port
  refine ⟨H,hc.link_inj H,fun _ => hc.link_mem H he,?_⟩
  intro z
  exact List.mem_map.mpr ⟨_,(hc.off z.val).mpr z.property,Prod.ext rfl (he z)⟩

structure Ready (d : Record) (C : Cover G) (o x : C.Piece) (s : List ℕ) (out : Output) : Prop where
  prepared : Prepared d C o x s out.1
  marked : (marks out.1.1).isEmpty = false →
    ∃ r, out.1.2.1 = name d C r ∧ ∃ P : PlanFor d C o r out.1.1, Ear.Layer.Loaded C.rail P ∧
    ∃ hc : Carved (point d C out.1.1.2.1) (frameNames out.1) (frameRows out.1)
      (Separation.graph (split d C out.1.1.1 out.1.1.2.1)) out.1.2.2.2 P.B
      (Ear.Layer.need (Ear.Wiring.rooted C o)), Listed hc out.2.1 out.2.2

theorem Prepared.ready (h : Prepared d C o x s q) : Ready d C o x s (enrich q) := by
  refine ⟨h,?_⟩
  intro hm
  obtain ⟨r,hr,_,_,hh⟩ := h.rooted
  obtain ⟨P,hP,_,hp⟩ := hh hm
  let ht : Nontrivial (P.B.KeptV (Ear.Layer.need (Ear.Wiring.rooted C o))) :=
    ⟨⟨P.dummy,⟨P.B.root,.inl rfl⟩,fun he => P.apart (congrArg Subtype.val he)⟩⟩
  exact ⟨r,hr,P,hP,⟨h.spec.rows,hp⟩,@listed _ _ _ _ _ _ _ _ _ ht _ h.spec.linked.noCut⟩

theorem engine_spec (h : Recorded d C) (hg : TwoConnected G)
    (hn : 3 ≤ Fintype.card (Fin n)) (hs : s ⊆ pieces d)
    (hx : name d C x ∈ s) (ho : name d C o ∉ s)
    (hp : Ear.Prior C.exterior (partSet d C s) univ)
    (hr : Ear.Layer.Parents C.exterior (prescribed C.packing) (partSet d C s)) :
    Ready d C o x s (engine ((graphInput G,d),name d C o,name d C x,s)) :=
  (run_spec h hg hn hs hx ho hp hr).ready

theorem Prepared.present (h : Prepared d C o x s q)
    (hm : ∃ z ∈ partSet d C q.1.2.1, Ear.Wiring.rooted C o z) :
    (marks q.1).isEmpty = false := by
  obtain ⟨z,hz,ha⟩ := hm
  have h₁ := (h.mandatory (Ear.Layer.node ⟨z,hz⟩)).mpr ⟨_,rfl,ha⟩
  exact (Bool.not_eq_true' _).mp ((populated _).mpr ⟨_,h₁⟩)

theorem first_spec (h : Recorded d C) (hg : TwoConnected G)
    (hn : 3 ≤ Fintype.card (Fin n)) (o : C.Piece) (hne : ∃ x, x ≠ o) :
    ∃ x : C.Piece, x ≠ o ∧ Ready d C o x (avoid (pieces d) (name d C o))
      (first ((graphInput G,d),name d C o)) := by
  let s := avoid (pieces d) (name d C o)
  have ha (x) : name d C x ∈ s ↔ x ≠ o := (host_read h).avoiding x o
  obtain ⟨v,hv⟩ := hne
  have hm : s.headD (name d C o) ∈ s := head_witness _ ⟨_,(ha v).mpr hv⟩
  have hs : s ⊆ pieces d := List.filter_sublist.subset
  obtain ⟨x,hx⟩ := (mem_pieces h).mp (hs hm)
  have hxs := hx.symm ▸ hm
  have he : partSet d C s = ({o} : Finset C.Piece)ᶜ := by
    ext i
    rw [partSet,in_decode,ha,mem_compl,mem_singleton]
  have hp : Ear.Prior C.exterior (partSet d C s) univ := by
    rw [he]
    intro k hk c hc i hi j hj
    simp only [mem_compl,not_not,mem_singleton] at hi hj
    rw [hi,hj]
  have hr : Ear.Layer.Parents C.exterior (prescribed C.packing) (partSet d C s) := by
    rw [he]
    exact Ear.Layer.Parents.first _ _ _
  have ht := (run_spec h hg hn hs (x:=x) hxs (o:=o) (mt (ha o).mp (not_not.mpr rfl)) hp hr).ready
  refine ⟨x,(ha x).mp hxs,?_⟩
  change Ready d C o x s (engine ((graphInput G,d),name d C o,s.headD (name d C o),s))
  rw [← hx]
  exact ht

end Poly.Layout

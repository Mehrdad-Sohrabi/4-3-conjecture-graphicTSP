import Poly.MarkExit

/-! # The local instance for the root of each off-tree component -/
namespace Poly.Layout.Mark
open Trim Gap Gap.Links GraphicTSP GraphicTSP.PolyTime Ballot
open Turing.MultiTapeTM ComputableInPolyTime
open scoped Classical
variable {V : Type} {I : V → ℕ} {vs : List ℕ} {A : Rows} {G : SimpleGraph V}
    {w : Wood} {T : Links.Tree V} {D : V → Prop} {K : Type} {site : V → V → K}
    {a : Rows} {d : T.KeptV D}
open Finset
noncomputable section

variable {exit : T.Group D G → T.KeptV D} {root : T.Group D G → T.PiecePoint D G site} {l : Slate}
    {p : Batch}

def codeAt (I : V → ℕ) (z : T.PiecePoint D G site) := I z.snd.val

theorem codeAt_inj (hi : Function.Injective I) :
    Function.Injective (codeAt (T:=T) (D:=D) (G:=G) (site:=site) I) := by
  intro z u he
  obtain ⟨x,rfl⟩ := T.represent D G site z
  obtain ⟨y,rfl⟩ := T.represent D G site u
  exact congrArg _ (show x = y from Subtype.ext (hi he))

abbrev Island (T : Links.Tree V) (D : V → Prop) (G : SimpleGraph V)
    (site : V → V → K) (i : T.Group D G) := ↥((T.pieces D G site).off i)

def islandGraph (T : Links.Tree V) (D : V → Prop) (G : SimpleGraph V)
    (site : V → V → K) (i : T.Group D G) : SimpleGraph (Island T D G site i) :=
  G.comap Subtype.val

theorem island_conn (i : T.Group D G) :
    (islandGraph T D G site i).Connected := by
  let J := islandGraph T D G site i
  obtain ⟨v,hv⟩ := (T.pieces D G site).inhabited i
  have : Nonempty (Island T D G site i) := ⟨⟨v,hv⟩⟩
  refine ⟨?_⟩
  intro x y
  let P (z : T.PiecePoint D G site) :=
    ∀ h : z.snd.val ∈ (T.pieces D G site).off i, J.Reachable x ⟨z.snd.val,h⟩
  have hh (a b : T.PiecePoint D G site) (ha : a.fst = i) (hb : b.fst = i)
      (he : (T.pieces D G site).adjacent a b) : P a ↔ P b := by
    have ha' : a.snd.val ∈ (T.pieces D G site).off i := by rw [←ha]; exact a.snd.property
    have hb' : b.snd.val ∈ (T.pieces D G site).off i := by rw [←hb]; exact b.snd.property
    have ht : J.Adj ⟨a.snd.val,ha'⟩ ⟨b.snd.val,hb'⟩ := he.2
    exact ⟨fun h _ => (h ha').trans ht.reachable,fun h _ => (h hb').trans ht.symm.reachable⟩
  exact (T.connectedParts D G site i P hh ⟨i,x⟩ ⟨i,y⟩ rfl rfl).mp
    (fun _ => SimpleGraph.Reachable.rfl) y.property

theorem barren {X : Type} [Fintype X] [DecidableEq X] :
    Gap.Forest.Acyclic (⊥ : SimpleGraph X) := by
  rintro s ⟨v,hv⟩
  refine ⟨v,hv,card_le_one.mpr ?_⟩
  intro x hx
  exact False.elim (show False from Slots.mem_neigh.mp (mem_inter.mp hx).1)

variable [Fintype V] (h : Carved I vs A G w T D)
include h

theorem region_list (x : T.Remote D) (j : ℕ) :
    j ∈ groupAt A vs w (I x.val) ↔
      ∃ y : Island T D G site (T.group D G x), I y.val = j := by
  constructor
  · intro hj
    obtain ⟨y,rfl⟩ := (h.deleted.names _).mp (component_sub hj)
    exact ⟨⟨y.val,y.property,(h.same x y).mp hj⟩,rfl⟩
  rintro ⟨y,rfl⟩
  obtain ⟨hy,he⟩ := y.property
  exact (h.same x ⟨y.val,hy⟩).mpr he

omit [Fintype V] h in
theorem ExitRead.matches (hr : ExitRead I (A,vs,w,l) T D G site exit root) (z : T.PiecePoint D G site) :
    leave (A,vs,w,l) (codeAt I z) = (I (exit z.fst).val,codeAt I (root z.fst)) := by
  obtain ⟨x,rfl⟩ := T.represent D G site z
  exact hr.showAt x

theorem settings_agree (z u : T.PiecePoint D G site) (e : z.fst = u.fst) :
    settings (A,vs,w,l) (codeAt I z) = settings (A,vs,w,l) (codeAt I u) := by
  obtain ⟨x,rfl⟩ := T.represent D G site z
  obtain ⟨y,rfl⟩ := T.represent D G site u
  change T.group D G x = T.group D G y at e
  change settings (A,vs,w,l) (I x.val) = settings (A,vs,w,l) (I y.val)
  simp only [settings,region,same_leave h x y e,same_region h x y e]

def rootPoint (root : T.Group D G → T.PiecePoint D G site)
    (hr : ∀ i, (root i).fst = i) (i : T.Group D G) : Island T D G site i :=
  ⟨(root i).snd.val,Eq.mp (congrArg (fun j => (root i).snd.val ∈ (T.pieces D G site).off j) (hr i)) (root i).snd.property⟩

theorem island_fit (hr : ExitRead I (A,vs,w,l) T D G site exit root) (x : T.Remote D) :
    Growth.Fits (fun z => I z.val) (islandGraph T D G site (T.group D G x)) ⊥
      (rootPoint root hr.here (T.group D G x)) (settings (A,vs,w,l) (I x.val)) := by
  have hi : Function.Injective (fun z : Island T D G site (T.group D G x) => I z.val) :=
    h.graph.inj.comp Subtype.val_injective
  refine ⟨⟨hi,region_list h x,fun u v => h.graph.adj u.val v.val⟩,
    ⟨hi,region_list h x,?_⟩,?_,bot_le,island_conn _,barren⟩
  · intro u v
    change I v.val ∈ row [] (I u.val) ↔ False
    simp [row]
  exact (congrArg Prod.snd (hr.showAt x)).symm

end
end Poly.Layout.Mark

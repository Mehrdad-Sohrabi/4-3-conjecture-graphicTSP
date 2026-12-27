import Poly.UnlockQuiet

/-! # Enumerating the actual strict tables of detached shores -/
namespace Poly.Unlock.Detached
open GraphicTSP GraphicTSP.PolyTime Turing.MultiTapeTM ComputableInPolyTime
open Poly.Trim Poly.Layout Poly.PrismCost Poly.Unlock.Seam
open Finset Gap Gap.Adaptive Gap.Slots Gap.Shore Gap.Source
open scoped Classical

abbrev Entry := (Edge × Edge) × List ℕ × Trim.Pair
abbrev EEntry := encPair EC (encPair EL Trim.EP)

def compute (P : Partition) : Entry := (P.2,within P,Seam.inner (rhs P))
def list (A : Rows) := (guesses A).map fun g => compute (A,g)

theorem compute_time : ComputableInPolyTime compute EPart EEntry :=
  (snd ER EC).prod (within_time.prod (inner_time.comp rhs_time))

theorem list_time : ComputableInPolyTime list ER (encList EEntry) :=
  mapWithInput (f:=fun A g => compute (A,g)) guesses_time compute_time

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {S : Finset V}
    {n : ℕ} {f : Fin n ≃ V} {A : Rows} {a b : V} {u v : ↥S}

def Realized (f : Fin n ≃ V) (G : SimpleGraph V) (S : Finset V) (l : List Entry) :=
  ∃ (u v : ↥S) (a b : V), u ≠ v ∧ a ∉ S ∧ b ∉ S ∧ G.Adj a u.val ∧ G.Adj b v.val ∧
    ∃ w ∈ l, w.1 = ((coords f a,coords f b),coords f u.val,coords f v.val) ∧
      ∃ i : Located f S w.2.1, Table i.chart (Blocks.part G S) u v w.2.2

theorem realize (hA : Codes A (G.comap f)) (hg : ConnectedOn G univ 2)
    (hs : d G S = 2) (huv : u ≠ v) (ha : a ∉ S) (hb : b ∉ S)
    (hl : G.Adj a u.val) (hr : G.Adj b v.val) (hp : Prepared (Blocks.part G S) u v) :
    Realized f G S (list A) := by
  let P := argument A f a b u.val v.val
  obtain ⟨i,_⟩ := locate hA hs hg ha hb u.property v.property (all_edges hs huv ha hb hl hr)
  refine ⟨u,v,a,b,huv,ha,hb,hl,hr,compute P,List.mem_map.mpr
    ⟨_,in_guesses hA (f.symm a) (f.symm b) (f.symm u.val) (f.symm v.val),rfl⟩,rfl,i,?_⟩
  have hi : Codes (induced A (within P)) ((Blocks.part G S).comap i.chart) := i.codes hA
  have h₂ : pos (within P) P.2.2 =
      ((i.chart.symm u).val,(i.chart.symm v).val) := pos_eq i u v
  apply table_names
  change Good _ _ _ (Seam.inner (induced A (within P),pos (within P) P.2.2))
  rw [h₂]
  exact inside_good hi (Prepared.names i.chart hp)

end Poly.Unlock.Detached

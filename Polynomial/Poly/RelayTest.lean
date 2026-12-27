import Poly.RelayAway

namespace Poly.Layout.Physical.Remote
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime Finset Gap Gap.Ear Gap.Contraction
open Poly.Layout Dispatch Trim Poly.Layout.Physical Gap.Ear.Wiring Gap.Missing Gap.Accounts
open Turing.MultiTapeTM ComputableInPolyTime Gap.Links Gap.Labelled Gap.Circle.Stem
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G}
    {X : Wiring C.packing G} {d : Record} {w : Solution} {r k : C.Piece}
    {v : Fin n} {S : List ℕ} {T : Rows} {P : Fin n → Finset X.Wire}
    {L : ∀ k, Option (X.Pivot k)}

theorem crosses_iff (h : Recorded d C) (hw : Written d C X w) (ho : Downward X) :
    crosses (graphInput G,d) w (name d C k) ↔ X.Through k := by
  simp only [crosses,List.any_eq_true,Bool.and_eq_true,beq_iff_eq,List.contains_iff_mem]
  constructor
  · rintro ⟨z,hz,ha,t,ht,hb,hh⟩
    obtain ⟨e,rfl⟩ := (reads_selected h hw _).mp hz
    obtain ⟨f,rfl⟩ := (reads_selected h hw _).mp ht
    simp only [read_arrow h hw ho,(name_inj h).eq_iff] at ha hb hh
    exact ⟨e,f,ha,hb,(avoids h hw ho (fun hp => X.unequal e (ha.trans hp.symm))).mp hh⟩
  rintro ⟨e,f,ha,hb,hh⟩
  refine ⟨_,(reads_selected h hw _).mpr ⟨e,rfl⟩,?_,_,(reads_selected h hw _).mpr ⟨f,rfl⟩,?_,?_⟩ <;>
    simp only [read_arrow h hw ho,(name_inj h).eq_iff]
  · exact ha
  · exact hb
  exact (avoids h hw ho (fun hp => X.unequal e (ha.trans hp.symm))).mpr hh

def quiet (j : Job) (w : Solution) (i : ℕ) :=
  let H := graph j.1 w.1
  (row (fibers j.1.2) i).all fun x =>
    !(row (dropTable j w) x).isEmpty || !Mandate.safe H x (stays H j.1.2 x)

def targets (j : Job) (w : Solution) :=
  (terminals j w).filter fun i => (roundMembers j.1.2).contains i &&
    howMany (dropTable j w) (row (fibers j.1.2) i) == 2 && crosses j.1 w i && quiet j w i

end Poly.Layout.Physical.Remote

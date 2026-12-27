import Poly.UnlockRegister

/-! # One machine for the terminal calls on unlabelled physical members
This interface quantifies over every input numbering. The only data
seen by the algorithm are the graph rows and the two physical labels.
-/
namespace Poly.Unlock.Seam
open GraphicTSP GraphicTSP.PolyTime Turing.MultiTapeTM Poly.Trim
open Finset Gap Gap.Source Gap.Adaptive Gap.Shore Gap.Slots Gap.Lines
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G F : SimpleGraph V} {p q : V} {R : Finset V}

def Serves (G : SimpleGraph V) (p q : V) : Prop :=
  ∀ {n : ℕ} (f : Fin n ≃ V) {A : Rows}, Codes A (G.comap f) →
    Table f G p q (whole (A,coords f p,coords f q))

theorem Serves.of_solve
    (h : ∀ {n : ℕ} (f : Fin n ≃ V) {A : Rows}, Codes A (G.comap f) →
      Table f G p q (solve (A,coords f p,coords f q))) :
    Serves G p q := by
  intro n f A hA
  apply table_names f
  apply choose_spec hA
  exact ⟨_,List.mem_cons_self,table_good (h f hA)⟩

lemma prepared_fin {n : ℕ} {A : Rows} {H : SimpleGraph (Fin n)} {x y : Fin n}
    (ha : Codes A H) (h : Prepared H x y) : Wins A H x y := by
  rcases h.finish with hc|⟨hd,he,hn⟩
  · exact (use_trial (piece_spec ha h.toPiece hc)).wins
  have hh := Layout.omit_codes ha x x
  have heq : breakAt H x x = H := by
    ext i j
    change H.Adj i j ∧ _ ↔ _
    exact ⟨fun h => h.1,fun h => ⟨h,fun hh => h.ne (hh.1.trans hh.2.symm),
      fun hh => h.ne (hh.1.trans hh.2.symm)⟩⟩
  rw [heq] at hh
  exact by_pool ha x (List.mem_append.mpr (.inl List.mem_cons_self))
    (cycle_spec ha hh le_rfl he h.right h.base hd (by simpa using hn))

theorem prepared (h : Prepared G p q) : Serves G p q := by
  apply Serves.of_solve
  intro n f A hA
  exact table_names f (choose_spec hA (prepared_fin hA (Prepared.names f h)))

theorem kernel (h : KernelPiece G p q) : Serves G p q :=
  prepared ⟨h.toPiece,.inl h.noncycle⟩

theorem marked (h : Gap.Adaptive.Marked G p q R F) : Serves G p q :=
  Serves.of_solve (fun f _ hA => strict_machine.2 f hA h)

open Gap.Contraction Gap.Ear Gap.Ear.Wiring
variable {C : Cover G} {k : C.Piece} {s t : ↥(fiber k)}

theorem ring (hr : C.RingMember k) (hex : ¬ C.Exceptional k) (hst : s ≠ t)
    (hc : ∀ v : ↥(fiber k), C.Corner v.val → v ≠ s → v ≠ t → (neigh (inside k) v).card = 3)
    (hd : ∀ U : Finset ↥(fiber k), s ∉ U → t ∉ U →
      ∀ i ∈ U, (neigh (inside k) i).card = 3 → d (inside k) U ≠ 2) :
    Serves (inside k) s t := by
  apply Serves.of_solve
  intro n f A hA
  exact (member_machine (s:=s) (t:=t)).2 f hA hr hex hst hc hd

theorem quiet (X : Wiring C.packing G) (hr : C.RingMember k) (hex : ¬ C.Exceptional k)
    (ha : X.EffectiveCorners k) (hne : s ≠ t) (dp : (neigh (inside k) s).card = 2)
    (hq : ∀ v, Inner s t v → ¬ X.Active k v.val) :
    Serves (inside k) s t := by
  intro n f A hA
  exact X.terminal_table f hA hr hex ha hne dp hq

end Poly.Unlock.Seam

namespace Poly.Unlock.Register
open GraphicTSP GraphicTSP.PolyTime Turing.MultiTapeTM Poly.Trim Poly.Weave Poly.Unlock.Seam
open Finset Gap Gap.Slots
open scoped Classical
variable {n : ℕ} {G M : SimpleGraph (Fin n)} {S : Finset (Fin n)} {u : Station}
    (z : Inside G S u.1.1) {A : Rows} {s t : ↥S}

theorem enrich_time : ComputableInPolyTime enrich (encPair ER Weave.ES) Weave.ES :=
  enrich_by_time whole_time

theorem station_answer (hA : Codes A M) (hs : u.1.2.1 = s.val.val) (ht : u.1.2.2.1 = t.val.val)
    (h : Serves (Blocks.part M S) s t) :
    Table (numbering z) (Blocks.part M S) s t (whole (question (A,u))) := by
  have hz : Codes A (M.comap (Equiv.refl (Fin n))) := hA
  have hc := (locate_station z).codes hz
  have he : pos u.1.1.verts (u.1.2.1,u.1.2.2.1) =
      (coords (numbering z) s,coords (numbering z) t) := by
    rw [hs,ht];exact pos_eq (locate_station z) s t
  simp only [question,he]
  exact h (numbering z) hc

theorem station_machine :
    RunsInPolyTime (encPair ER Weave.ES) Weave.ES enrich ∧
    ∀ {n : ℕ} {G M : SimpleGraph (Fin n)} {S : Finset (Fin n)} {u : Station}
      (z : Inside G S u.1.1) {A : Rows} {s t : ↥S},
      Codes A M → u.1.2.1 = s.val.val → u.1.2.2.1 = t.val.val → Serves (Blocks.part M S) s t →
      ∃ B, Table (numbering z) (Blocks.part M S) s t B ∧ enrich (A,u) = register u B :=
  ⟨runsInPolyTime_of_computableInPolyTime enrich_time,
    by intro n G M S u z A s t ha hs ht h; exact ⟨_,station_answer z ha hs ht h,rfl⟩⟩

end Poly.Unlock.Register

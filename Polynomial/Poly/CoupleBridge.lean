import Poly.CoupleGate
import Poly.CoupleParity
import Poly.CoupleRecord

/-!
# From labelled factors to the terminal witness hypotheses

A record says that the selected edge labels after subdivision are stored
as the flags in the physical input, up to reindexing. The count and
parity conditions then follow from 2-regularity.
-/
namespace Poly.Coupling.Physical
open GraphicTSP GraphicTSP.MGraph Multi

def terminals (b : Bool) (p q i : ℕ) := Multi.deficit b p q i

variable {V E W D : Type} [Fintype V] [Fintype E] [DecidableEq V]
    [Fintype W] [Fintype D] [DecidableEq W]
    {G : MGraph} {M : Multi V E} {H : Multi W D}
    {p q : V} {s : ℕ} {f : V → W} {F : List Bool}

omit [Fintype V] [DecidableEq V] [Fintype W] in
theorem Record.parity (r : Record G F H) (hG : G.WF) {active : Bool}
    (h : H.Ends active (f p) (f q)) (v : ℕ) (hv : v ∈ G.verts) :
    G.degOf (G.ind (G.bits F)) v % 2 =
      terminals active (r.name (f p)) (r.name (f q)) v % 2 := by
  obtain ⟨i,hi⟩ := r.verts.surjective ⟨v,List.mem_toFinset.mpr hv⟩
  have he : r.name i = v := congrArg Subtype.val hi
  rw [← he,r.degree_eq hG,← valence_eq]
  have ht : terminals active (r.name (f p)) (r.name (f q)) (r.name i) =
      deficit active (f p) (f q) i := by
    simp [terminals,deficit,r.inj.eq_iff]
  rw [ht]
  have := h i
  omega

omit [Fintype D] [DecidableEq W] in
theorem Record.order (r : Record G F H) (hG : G.WF) : G.card = Fintype.card W := by
  rw [Fintype.card_congr r.verts,Fintype.card_coe,List.toFinset_card_of_nodup hG.1]
  rfl

theorem from_dummy {x : Flags Bool} {b : Fin s → Flags Bool → Bool}
    {cycles : Flags Bool → ℕ} {T : Bool → ℕ → ℕ}
    (r : Record G x.2 H) (hG : G.WF)
    (hx : M.Expansion H f s (live b x))
    (hF : if x.1 then (M.add p q).Factor else M.Factor)
    (hC : cycles x = if x.1 then (M.add p q).count else M.count)
    (hT : T x.1 = terminals x.1 (r.name (f p)) (r.name (f q))) :
    G.card = Fintype.card V + s ∧
    Counts G (Fintype.card V) dummyRemoved cycles b x ∧ Pattern G T x := by
  obtain ⟨hn,he,hc⟩ := hx.formula
  simp only [Nat.card_eq_fintype_card] at hn he
  have hh : M.Ends x.1 p q ∧ cycles x = M.count ∧
      Fintype.card E + dummyRemoved x.1 = Fintype.card V := by
    cases hi : x.1 with
    | false =>
      simp only [hi,Bool.false_eq_true,ite_false] at hF hC
      exact ⟨factor_ends hF _ _,hC,hF.card⟩
    | true =>
      simp only [hi,ite_true] at hF hC
      have h := (M.add_iff _ _).mp hF
      exact ⟨open_ends h,hC.trans h.count_close,by simpa [dummyRemoved] using hF.card⟩
  refine ⟨(r.order hG).trans hn,⟨?_,?_⟩,?_⟩
  · rw [r.size_eq]
    omega
  · rw [r.count_eq,hh.2.1]
    exact hc
  intro v hv
  rw [hT]
  exact r.parity hG (hx.ends hh.1) _ hv

theorem from_hub {x : Flags (Fin 3)} {b : Fin s → Flags (Fin 3) → Bool}
    {cycles : Flags (Fin 3) → ℕ} {T : Fin 3 → ℕ → ℕ}
    (r : Record G x.2 H) (hG : G.WF)
    (hx : M.Expansion H f s (live b x))
    (hF : (M.hub p q).Factor)
    (hC : cycles x = (M.hub p q).count)
    (hT : T x.1 = terminals true (r.name (f p)) (r.name (f q))) :
    G.card + 1 = Fintype.card (Option V) + s ∧
    Counts G (Fintype.card (Option V)) (fun _ => 2) cycles b x ∧ Pattern G T x := by
  obtain ⟨hn,he,hc⟩ := hx.formula
  simp only [Nat.card_eq_fintype_card] at hn he
  have h := (M.hub_iff _ _).mp hF
  have ht := hF.card
  simp only [Fintype.card_option] at ht
  refine ⟨?_,⟨?_,?_⟩,?_⟩
  · rw [r.order hG,Fintype.card_option]
    omega
  · rw [r.size_eq,Fintype.card_option]
    omega
  · rw [r.count_eq,hC,h.count_hub]
    exact hc
  intro v hv
  rw [hT]
  exact r.parity hG (hx.ends (open_ends h)) _ hv

end Poly.Coupling.Physical

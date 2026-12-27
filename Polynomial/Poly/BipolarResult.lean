import Poly.BipolarRank
namespace Poly.Bipolar
open Poly.Layout Poly.Trim Gap Finset
variable {V : Type} [Fintype V] [DecidableEq V] {H : SimpleGraph V}
    {p : Task} {I : V → ℕ} {s t x y z : V} {l : List ℕ}

open GraphicTSP Turing.MultiTapeTM ComputableInPolyTime

theorem machine : RunsInPolyTime ED (encList (encPair encUnary encUnary)) number :=
  runsInPolyTime_of_computableInPolyTime number_time

namespace Fits
variable (h : Fits I H s t p)
include h

theorem neighbor (i j : V) (hij : i ≠ j) : ∃ y, H.Adj i y := by
  have hn : ({i} : Finset V) ≠ univ := by
    intro he
    exact hij (mem_singleton.mp (he.symm ▸ mem_univ j)).symm
  obtain ⟨a,ha,b,_,hh⟩ := Forest.crossing h.conn (mem_singleton_self _) hn
  exact ⟨b,mem_singleton.mp ha ▸ hh⟩

theorem previous (hx : x ≠ s) :
    ∃ y, H.Adj x y ∧ rank p (I y) < rank p (I x) := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (mt (h.zero x).mp hx)
  have no : I x ∉ past p k := mt (h.numbered k x).mp (by omega)
  obtain ⟨hf,ht⟩ := h.pending k no
  rcases h.turn k hf ht with ⟨a,ha,hb,_⟩|⟨_,hall⟩
  · have he : x = a := h.graph.inj ((h.chosen hk).trans ha.symm)
    obtain ⟨u,hu,he'⟩ := hb.2.2
    exact ⟨u,he.symm ▸ he',by rw [hk]; exact Nat.lt_succ_of_le ((h.numbered k _).mp hu)⟩
  have hxt := hall x no
  obtain ⟨y,hy⟩ := h.neighbor x s hx
  have hin : I y ∈ past p k := by
    by_contra hold
    exact hy.ne (hxt.trans (hall y hold).symm)
  exact ⟨y,hy,by rw [hk]; exact Nat.lt_succ_of_le ((h.numbered k _).mp hin)⟩

theorem following (hx : x ≠ t) :
    ∃ y, H.Adj x y ∧ rank p (I x) < rank p (I y) := by
  by_cases he : x = s
  · obtain ⟨y,hy⟩ := h.neighbor x t hx
    exact ⟨y,hy,by
      rw [(h.zero x).mpr he]
      exact Nat.pos_of_ne_zero (mt (h.zero y).mp (he ▸ hy.ne.symm))⟩
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (mt (h.zero x).mp he)
  have no : I x ∉ past p k := mt (h.numbered k x).mp (by omega)
  obtain ⟨y,hy,ha⟩ := h.has_later (h.pending k no).1 no hx
  have h₁ : k < rank p (I y) := lt_of_not_ge (mt (h.numbered k y).mpr hy)
  have h₂ : rank p (I x) ≠ rank p (I y) := h.inj.ne ha.ne
  exact ⟨y,ha,by omega⟩

theorem spec :
    let r := fun v => rank p (I v)
    (∀ v, (I v,r v) ∈ number p) ∧ Function.Injective r ∧
    (∀ v, v ≠ s → ∃ u, H.Adj v u ∧ r u < r v) ∧
    (∀ v, v ≠ t → ∃ u, H.Adj v u ∧ r v < r u) :=
  ⟨fun v => List.mem_map.mpr ⟨_,h.graph.named v,rfl⟩,h.inj,
   fun _ => h.previous,fun _ => h.following⟩

end Fits

theorem bipolar {A : Rows} {vs : List ℕ} (f : Read I vs A H)
    (h : TwoConnected H) (hc : H.Connected) (hne : s ≠ t) :
    let p : Task := ((A,I t,I s),vs)
    let r := fun v => rank p (I v)
    (∀ v, (I v,r v) ∈ number p) ∧ Function.Injective r ∧
    (∀ v, v ≠ t → ∃ u, H.Adj v u ∧ r u < r v) ∧
    (∀ v, v ≠ s → ∃ u, H.Adj v u ∧ r v < r u) :=
  Fits.spec (p:=((A,I t,I s),vs)) ⟨f,rfl,rfl,hne.symm,h,hc⟩

end Poly.Bipolar

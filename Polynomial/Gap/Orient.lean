import Gap.Parity
import Gap.Order

/-!
# Orienting the edges of a two-connected subcubic graph

Label every undirected edge by its endpoints in descending order.
The bipolar ordering makes every vertex except t a tail, and every
vertex except s a head. Incident labels inject into neighbors.
-/

namespace Gap
open Finset
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

def Subcubic (G : SimpleGraph V) : Prop :=
  ∀ i, (univ.filter (fun j => G.Adj i j)).card ≤ 3

/-- A single unrestricted root. This permits arbitrarily large maximum degree. -/
def OneHigh (G : SimpleGraph V) : Prop :=
  ∀ i j, 3 < (univ.filter (fun k => G.Adj i k)).card →
    3 < (univ.filter (fun k => G.Adj j k)).card → i = j

omit [DecidableEq V] in
theorem Subcubic.oneHigh (h : Subcubic G) : OneHigh G :=
  fun i _ hi => ((h i).not_gt hi).elim

theorem exists_orient (hn : 4 ≤ Fintype.card V) (h : TwoConnected G)
    (hd : OneHigh G) :
    ∃ (E : Type) (_ : Fintype E) (a b : E → V) (s t : V) (f : V → ℕ),
      s ≠ t ∧ Labelled.noBridge a b ∧ (∀ e, G.Adj (a e) (b e)) ∧
      (∀ e, f (b e) < f (a e)) ∧ (∀ v, v ≠ t → (Labelled.inc a b v).card ≤ 3) ∧
      (∀ v, v ≠ t → ∃ e, a e = v) ∧ (∀ v, v ≠ s → ∃ e, b e = v) := by
  have hv : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨t,_,hm⟩ := exists_max_image (univ : Finset V)
    (fun i => (univ.filter (fun j => G.Adj i j)).card) univ_nonempty
  obtain ⟨i,hi⟩ := exists_ne t
  obtain ⟨j,hji,hjt⟩ := third_vertex (by omega) hi
  obtain ⟨w,hw,s,_,_,hws⟩ := h i {t} (by simpa using hi) (singleton_nonempty _)
    ⟨j, by simpa using hjt,hji⟩
  have he : w = t := mem_singleton.mp hw
  subst w
  have hst := hws.symm.ne
  obtain ⟨f,hf,hdown,hup⟩ := exists_st_of_adj h hws.symm
  let E := {e : V × V // G.Adj e.1 e.2 ∧ f e.2 < f e.1}
  let a := fun e : E => e.val.1
  let b := fun e : E => e.val.2
  have adj (e : E) : G.Adj (a e) (b e) := e.property.1
  have lt (e : E) : f (b e) < f (a e) := e.property.2
  have inj (e d : E) (ha : a e = a d) (hb : b e = b d) : e = d :=
    Subtype.ext (Prod.ext ha hb)
  refine ⟨E,inferInstance,a,b,s,t,f,hst,?_,adj,lt,?_,?_,?_⟩
  · intro S e ha hb
    obtain ⟨u,hu,v,hv,huv,hne⟩ := h.bridgeless (by omega) S _ _ ha hb (adj e)
    rcases lt_or_gt_of_ne (hf.ne huv.ne) with hl|hl
    · let d : E := ⟨(v,u),huv.symm,hl⟩
      refine ⟨d,?_,?_⟩
      · intro he
        have he' : v = a e := congrArg a he
        exact hv (he'.symm ▸ ha)
      · change v ∈ S ↔ u ∉ S
        simp [hv,hu]
    · let d : E := ⟨(u,v),huv,hl⟩
      refine ⟨d,?_,?_⟩
      · intro he
        exact hne.elim (fun hu' => hu' (congrArg a he)) (fun hv' => hv' (congrArg b he))
      · change u ∈ S ↔ v ∉ S
        simp [hu,hv]
  · intro v hvt
    let other := fun e : E => if a e = v then b e else a e
    have side (e : E) (he : e ∈ Labelled.inc a b v) :
        (a e = v ∧ b e = other e) ∨ (b e = v ∧ a e = other e) := by
      by_cases h' : a e = v
      · exact Or.inl ⟨h',by simp [other,h']⟩
      · exact Or.inr ⟨(mem_filter.mp he).2.resolve_left h',by simp [other,h']⟩
    have bound : (univ.filter (fun j => G.Adj v j)).card ≤ 3 := by
      by_contra! high
      exact hvt (hd v t high (lt_of_lt_of_le high (hm v (mem_univ _))))
    apply le_trans _ bound
    apply card_le_card_of_injOn other
    · intro e he
      apply mem_filter.mpr
      refine ⟨mem_univ _,?_⟩
      rcases side e he with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
      · rw [← h₁, ← h₂]
        exact adj e
      · rw [← h₁, ← h₂]
        exact (adj e).symm
    · intro e he d hd' heq
      have h₁ := lt e
      have h₂ := lt d
      rcases side e he with ⟨ha,hb⟩|⟨hb,ha⟩ <;>
        rcases side d hd' with ⟨ha',hb'⟩|⟨hb',ha'⟩ <;>
        exact inj e d (by grind) (by grind)
  · intro i hi
    obtain ⟨j,hij,hlt⟩ := hdown i hi
    exact ⟨⟨(i,j),hij,hlt⟩,rfl⟩
  · intro i hi
    obtain ⟨j,hij,hlt⟩ := hup i hi
    exact ⟨⟨(j,i),hij.symm,hlt⟩,rfl⟩

end Gap

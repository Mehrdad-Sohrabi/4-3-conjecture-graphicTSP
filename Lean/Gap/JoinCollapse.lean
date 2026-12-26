import Gap.SourceMobileWiring
import Gap.RingQuiet

/-! # Contraction before installing independent local replacements -/
noncomputable section
namespace Gap.Collapse
open Finset Labelled Accounts Source Circle.Stem
open scoped Classical

variable {V W E : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  [Fintype E] (a b : E → V) (g : V → W)

abbrev Retained := {e : E // g (a e) ≠ g (b e)}
def first (e : Retained a b g) := g (a e.val)
def last (e : Retained a b g) := g (b e.val)

omit [Fintype E] [DecidableEq V] [Fintype W] in
lemma sound (h : noBridge a b) : noBridge (first a b g) (last a b g) := by
  intro S e ha hb
  let T := univ.filter (fun v => g v ∈ S)
  have eq (v) : v ∈ T ↔ g v ∈ S := by simp [T]
  obtain ⟨d,hd,hx⟩ := h T e.val ((eq _).mpr ha) (mt (eq _).mp hb)
  rw [eq,eq] at hx
  have hn : g (a d) ≠ g (b d) := fun h => by rw [h] at hx;tauto
  exact ⟨⟨d,hn⟩,fun h => hd (congrArg Subtype.val h),hx⟩


variable (u v : Retained a b g → W)
def Oriented := ∀ e, (u e = first a b g e ∧ v e = last a b g e) ∨
  (v e = first a b g e ∧ u e = last a b g e)

variable {a b g u v}
omit [Fintype V] [DecidableEq V] [Fintype E] [Fintype W] [DecidableEq W] in
lemma Oriented.loopless (h : Oriented a b g u v) : ∀ e, u e ≠ v e := by
  intro e he
  have hh := h e
  exact e.property (by change first a b g e = last a b g e;grind)

omit [Fintype E] [DecidableEq V] in
lemma Oriented.solid (h : Oriented a b g u v) (hb : noBridge a b) : noBridge u v := by
  intro S e hu hv
  have hs := sound a b g hb
  rcases h e with ⟨hl,hr⟩|⟨hl,hr⟩
  · obtain ⟨d,hd,hx⟩ := hs S e (hl ▸ hu) (hr ▸ hv)
    have := h d
    exact ⟨d,hd,by grind⟩
  obtain ⟨d,hd,hx⟩ := hs Sᶜ e (mem_compl.mpr (hl ▸ hv)) (by simp [← hr,hu])
  simp only [mem_compl] at hx
  have := h d
  exact ⟨d,hd,by grind⟩

def liftBits (a b : E → V) (g : V → W) (C : Retained a b g → Bool) (e : E) :=
  if h : g (a e) ≠ g (b e) then C ⟨e,h⟩ else false

omit [Fintype W] [Fintype V] in
lemma Oriented.local_valid (h : Oriented a b g u v) (hl : ∀ e, a e ≠ b e)
    {C : Retained a b g → Bool} (hc : Source.Valid u v C)
    (x : V) (hx : ∀ y, g y = g x ↔ y = x) :
    Even (chosen a b (liftBits a b g C) x) ∧
    ((inc a b x).card = 3 → chosen a b (liftBits a b g C) x = 2) := by
  classical
  have he : (inc u v (g x)).image Subtype.val = inc a b x := by
    ext e
    constructor
    · intro hi
      obtain ⟨d,hd,rfl⟩ := mem_image.mp hi
      have ht := h d
      unfold first last at ht
      simp only [inc,mem_filter,mem_univ,true_and] at hd ⊢
      grind
    intro hi
    have hd := (mem_filter.mp hi).2
    have hn : g (a e) ≠ g (b e) := by have := hl e;grind
    have ht := h ⟨e,hn⟩
    unfold first last at ht
    refine mem_image.mpr ⟨⟨e,hn⟩,mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩
    grind
  have heq : chosen a b (liftBits a b g C) x = chosen u v C (g x) := by
    rw [chosen,← he,card_filter,sum_image Subtype.val_injective.injOn,chosen,card_filter]
    exact sum_congr rfl fun e _ => by simp [liftBits,e.property]
  rw [heq,← he,card_image_of_injective _ Subtype.val_injective]
  exact hc _

end Gap.Collapse


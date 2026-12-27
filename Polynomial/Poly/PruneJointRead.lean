import Poly.PruneJointSlots

/-! # Expanding the lottery preserves retained coordinates exactly -/
namespace Poly.Outer.Pruned
open GraphicTSP Finset Poly.Coupling Poly.Kernel
open Gap.Labelled Gap.Missing
open scoped Classical

variable {V F : Type} {a b : F → V} {G : MGraph}
  (d : Encoding a b G) (D : List ℕ) (p : Law (List Bool))

def extend (G : MGraph) (D : List ℕ) (p : Law (List Bool)) := p.map (expand G D)

def source (G : MGraph) (D : List ℕ) (p : Law (List Bool)) :
    Idx (extend G D p) ≃ Idx p := finCongr (Law.length_map _ _)

variable {D p}
lemma cell (i : Idx (extend G D p)) :
    (extend G D p).cells.get i =
      ⟨expand G D (p.cells.get (source G D p i)).value,
        (p.cells.get (source G D p i)).mass⟩ := by
  obtain ⟨i,hi⟩ := i
  simp [extend,Law.map,source]
  constructor <;> rfl

lemma mass (i : Idx (extend G D p)) :
    weight (extend G D p) i = weight p (source G D p i) := by
  unfold weight
  rw [cell]
  rfl

lemma read (i : Idx (extend G D p)) (e : F) :
    d.row (extend G D p) i e =
      if (d.idx e).val ∈ D then false else
      (p.cells.get (source G D p i)).value.getD ((keep G D).idxOf (d.idx e).val) false := by
  rw [Encoding.row,cell]
  simp [MGraph.bits,expand,indices,List.getD_eq_getElem?_getD,(d.idx e).isLt]

lemma off (i : Idx (extend G D p)) (e : F) (he : (d.idx e).val ∈ D) :
    d.row (extend G D p) i e = false := by rw [read,ite_eq_left he]

lemma live (i : Idx (extend G D p)) (e : Live d D) :
    d.row (extend G D p) i e.val = (encoding d D).row p (source G D p i) e := by
  rw [read,ite_eq_right e.property]
  rfl

lemma selected (i : Idx (extend G D p)) {T : Finset (Live d D)} {S : Finset F}
    (hh : ∀ e : Live d D, e ∈ T ↔ e.val ∈ S) :
    (S.filter fun e => d.row (extend G D p) i e).card =
      (T.filter fun e => (encoding d D).row p (source G D p i) e).card := by
  rw [← card_map (⟨Subtype.val,Subtype.val_injective⟩ : Live d D ↪ F)]
  congr 1
  ext e
  rw [mem_filter,mem_map]
  constructor
  · rintro ⟨he,hb⟩
    have ha : (d.idx e).val ∉ D := fun hn => by rw [off d i e hn] at hb; contradiction
    refine ⟨⟨e,ha⟩,mem_filter.mpr ⟨(hh _).mpr he,?_⟩,rfl⟩
    rw [← live]
    exact hb
  rintro ⟨f,hf,rfl⟩
  obtain ⟨ha,hb⟩ := mem_filter.mp hf
  exact ⟨(hh f).mp ha,(live d i f).trans hb⟩

variable [Fintype F] [DecidableEq F] {Q : V → Finset F}

lemma cardinal (ha : ∀ v, ∀ e ∈ Q v, (d.idx e).val ∉ D) (v : V) :
    (restrict d D Q v).card = (Q v).card := by
  rw [← card_map (⟨Subtype.val,Subtype.val_injective⟩ : Live d D ↪ F)]
  congr 1
  ext e
  rw [mem_map]
  constructor
  · rintro ⟨f,hf,rfl⟩
    exact (mem_filter.mp hf).2
  intro he
  exact ⟨⟨e,ha _ _ he⟩,mem_filter.mpr ⟨mem_univ _,he⟩,rfl⟩

lemma flag_live (i : Idx (extend G D p)) (v : V) :
    flag (Q v) (d.row (extend G D p) i) =
    flag (restrict d D Q v) ((encoding d D).row p (source G D p i)) := by
  have hh (e : Live d D) : e ∈ restrict d D Q v ↔ e.val ∈ Q v := by simp [restrict]
  unfold flag
  simp only [selected d i hh]

end Poly.Outer.Pruned

import Gap.AdaptiveExpanded

/-! # Shortcuts in an even edge set

A minimum even edge set through a prescribed label contains every
available edge between its vertices. We use parity paths to shortcut
a putative chord without dropping the prescribed label.
-/
noncomputable section
namespace Gap.Adaptive.Shortcut
open Finset GraphicTSP GraphicTSP.Matching
open scoped Classical
variable {J : MGraph} {k f : J.Edge} {P Q : Finset J.Edge} {x y : ℕ}

def degree (P : Finset J.Edge) (v : ℕ) := (P.filter fun g => J.Incident g v).card

lemma degree_eq (P : Finset J.Edge) (v : ℕ) :
    degree P v = degIn J (· ∈ P) v := by
  unfold degree degIn
  congr 1
  ext f
  simp

lemma pos : 0 < degree P x ↔ ∃ f ∈ P, J.Incident f x := by simp [degree,card_pos,Finset.Nonempty]

lemma insert_deg (hf : f ∉ P) (v : ℕ) : degree (insert f P) v =
    degree P v + if J.Incident f v then 1 else 0 := by
  unfold degree
  by_cases h : J.Incident f v <;> simp [filter_insert,h,hf]

lemma diff_deg (h : Q ⊆ P) (v : ℕ) : degree (P \ Q) v + degree Q v = degree P v := by
  unfold degree
  rw [show (P \ Q).filter (fun g => J.Incident g v) =
    P.filter (fun g => J.Incident g v) \ Q.filter (fun g => J.Incident g v) by
      ext i; simp; tauto]
  have h' := filter_subset_filter (fun g => J.Incident g v) h
  exact card_sdiff_add_card_eq_card h'

def Reach (P : Finset J.Edge) (x y : ℕ) : Prop :=
  ∃ R ⊆ P, ∀ v, Odd (degree R v) ↔ (v = x ↔ v ≠ y)

lemma self (P : Finset J.Edge) (x : ℕ) : Reach P x x :=
  ⟨∅,empty_subset _,fun v => by simp [degree]⟩

lemma extend (h : J.WF) (hf : f ∈ P) {u : ℕ} (he : Joins f x y) (hr : Reach P u x) :
    Reach P u y := by
  obtain ⟨R,hR,ho⟩ := hr
  have hn := (Obstruction.vertices h he).2.2
  by_cases hm : f ∈ R
  · refine ⟨R.erase f,(erase_subset _ _).trans hR,fun v => ?_⟩
    have hi := insert_deg (notMem_erase f R) v
    simp only [insert_erase hm,Obstruction.incident_ends he] at hi
    have hh := ho v
    rw [Nat.odd_iff] at hh ⊢
    split at hi <;> grind
  · refine ⟨insert f R,insert_subset hf hR,fun v => ?_⟩
    have hh := ho v
    simp only [insert_deg hm,Obstruction.incident_ends he]
    rw [Nat.odd_iff] at hh ⊢
    split <;> grind

lemma along (h : J.WF) (hf : f ∈ P) (u : ℕ) :
    Reach P u (J.ends f).1 ↔ Reach P u (J.ends f).2 :=
  ⟨extend h hf (.inl rfl),extend h hf (.inr rfl)⟩

def Through (k : J.Edge) (P : Finset J.Edge) : Prop :=
  k ∈ P ∧ ∀ v, Even (degree P v)

def Smallest (A : Finset J.Edge) (k : J.Edge) (P : Finset J.Edge) : Prop :=
  P ⊆ A ∧ Through k P ∧ ∀ Q ⊆ A, Through k Q → P.card ≤ Q.card

variable {A : Finset J.Edge}

lemma Smallest.reach (m : Smallest A k P) (h : J.WF) (hx : 0 < degree P x)
    (hy : 0 < degree P y) : Reach P x y := by
  let good (v) := Reach P x v ↔ Reach P x (J.ends k).1
  let Q := P.filter fun i => good (J.ends i).1
  have sub : Q ⊆ P := filter_subset _ _
  have eq (i) (hi : i ∈ P) (v) (hv : J.Incident i v) : good (J.ends i).1 ↔ good v := by
    rcases hv with rfl|rfl
    · rfl
    exact iff_congr (along h hi x) Iff.rfl
  have ok : Through k Q := by
    refine ⟨mem_filter.mpr ⟨m.2.1.1,Iff.rfl⟩,fun v => ?_⟩
    have hh : Q.filter (fun i => J.Incident i v) =
        if good v then P.filter (fun i => J.Incident i v) else ∅ := by
      ext i
      simp only [Q,mem_filter]
      split <;> simp only [mem_filter,notMem_empty] <;> grind
    unfold degree
    rw [hh]
    split
    · exact m.2.1.2 v
    · simp
  have same := eq_of_subset_of_card_le sub (m.2.2 Q (sub.trans m.1) ok)
  have hg (v) (hv : 0 < degree P v) : good v := by
    obtain ⟨i,hi,hi'⟩ := pos.mp hv
    exact (eq i hi v hi').mp (mem_filter.mp (show i ∈ Q from same.symm ▸ hi)).2
  exact (hg _ hy).mpr ((hg _ hx).mp (self _ _))

end Gap.Adaptive.Shortcut

import Gap.EarRoles

/-! # Summing the charges of recursively chosen physical ears -/
noncomputable section
namespace Gap.Ear.Wiring
open Finset Links Labelled Accounts Missing Contraction
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {M G : SimpleGraph V} (X : Wiring M G)
  {A : Finset (Member M)} {B : Finset (Edge M G)}
  {prev : Requests (Member M) (Edge M G)} {W : Rims (Ear.host M G)}

abbrev freshUnion {α : Type} (B J : Finset α) := B ∪ J
lemma freshUnion_eq {α : Type} [d : DecidableEq α] (B J : Finset α) :
    freshUnion B J = B ∪ J := by
  have h : d = (fun x y => Classical.propDecidable (x = y)) := Subsingleton.elim _ _
  subst d
  rfl

theorem timed_paid_on {S : Finset (Member M)} (h : X.RulesOn W S) (hS : A ⊆ S) (ht : Timed W X.labels X.rank A prev B)
    (hc : X.Control A B) : X.Paid A := by
  induction ht with
  | done => exact X.paid_of (by simp)
  | @next T K U B J old new hk hs hr he _ ht ih =>
    change X.Control T (freshUnion B J) at hc
    rw [freshUnion_eq] at hc
    obtain ⟨h₁,h₂⟩ := X.control_step hc hk hs ht
    have hu := hs.sub.trans hk.sub_compl
    exact X.paid_join (X.ranked_paid h (hu.trans hS) hr h₁ he hk)
      (ih (sdiff_subset.trans hS) h₂) hu

theorem timed_paid (h : X.Rules W) (ht : Timed W X.labels X.rank A prev B)
    (hc : X.Control A B) : X.Paid A := X.timed_paid_on h (subset_univ A) ht hc

lemma root_empty {k : Member M} (ht : Timed W X.labels X.rank ({k}ᶜ) prev X.labels) :
    X.outs k = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro e he
  obtain ⟨d,_,hd⟩ := X.outgoing_label _ he
  have hn : part M (X.stop d) ≠ k := fun h => X.unequal d (hd.trans h.symm)
  exact (X.lower d).not_gt (ht.above _ (by simp [hn]) _ (by simp [hd]))

def RootRule (k : Member M) (v : V) :=
  GateCan G X.a X.b (fiber k) {v} X.level (base k - 4)

theorem global (h : X.Rules W) (k : Member M)
    (ht : Timed W X.labels X.rank ({k}ᶜ) prev X.labels)
    (v : V) (hr : X.RootRule k v) :
    ∃ t, Tour G t ∧ 3 * length t ≤ 4 * ((Fintype.card V : ℝ) - 1) := by
  have hp := X.timed_paid h ht ⟨Subset.rfl,fun d _ => d.property⟩
  let root (A : Member M) : Finset V := if A = k then {v} else ∅
  let cost (A : Member M) := if A = k then base k - 4 else X.fee A
  have hcost (A : Member M) : GateCan G X.a X.b (fiber A) (root A) X.level (cost A) := by
    by_cases ha : A = k
    · subst A;rw [show root k = {v} by simp [root],show cost k = base k - 4 by simp [cost]]
      exact hr
    rw [show root A = ∅ by simp [root,ha],show cost A = X.fee A by simp [cost,ha]]
    exact hp.1 _ (by simp [ha])
  obtain ⟨t,ht,hprice⟩ := Accounts.simultaneous (owner:=part M) (cell:=fiber)
    (root:=root) (base:=v) (rank:=X.level) (fun _ _ => mem_fiber)
    (fun A => by by_cases h : A = k <;> simp [root,h]) (fun A i hi j hj => X.level_eq A hi hj)
    (fun e => (X.physical e).ne) X.expanded cost hcost
  have heq : ∑ A : Member M, base A = 4 * (Fintype.card V : ℝ) := by
    simp only [base,← mul_sum,← Nat.cast_sum,fiber,card_filter]
    rw [sum_comm]
    simp
  have hsplit (f : Member M → ℝ) : (∑ A ∈ ({k} : Finset (Member M))ᶜ, f A) + f k =
      ∑ A, f A := by simpa using sum_compl_add_sum ({k} : Finset (Member M)) f
  have hh : (∑ A ∈ ({k} : Finset (Member M))ᶜ, cost A) ≤
      ∑ A ∈ ({k} : Finset (Member M))ᶜ, base A := by
    apply le_trans _ hp.2
    exact sum_le_sum (fun A hA => (show cost A = X.fee A from
      ite_eq_right (by simpa using hA)).le)
  have hk : cost k = base k - 4 := by simp [cost]
  exact ⟨t,ht,by linarith [hsplit cost,hsplit base]⟩

end Gap.Ear.Wiring

namespace Gap.Cover
open Finset Ear Contraction
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  (C : Cover G)

theorem ordinary_system (hg : TwoConnected G) (hn : 3 ≤ Fintype.card V)
    (ho : ∀ A, C.Ordinary A) (k : C.Piece) :
    ∃ X : Wiring C.packing G, ∃ prev,
      Timed C.coordinates X.labels X.rank ({k}ᶜ) prev X.labels := by
  have h : Earlier C.exterior ({k}ᶜ) ∅ := by
    refine ⟨⟨k,by simp⟩,by simp,?_,?_⟩
    · intro c hc i hi j hj
      simp only [mem_compl,not_not,mem_singleton] at hi hj
      rw [hi,hj]
    intro _ e
    exact (notMem_empty _ e.property).elim
  obtain ⟨F,hF⟩ := C.ordinary_attachment hg hn _ (fun A _ => ho A) _ h (fun _ _ => false)
  obtain ⟨r,_,old,ht⟩ := hF.numbering (fun _ => 0)
  have hb := hF.bridgeless
  have he : Wiring.freshUnion (∅ : Finset (Edge C.packing G)) F = F := by
    rw [Wiring.freshUnion_eq,empty_union]
  change Timed C.coordinates (Wiring.freshUnion ∅ F) r ({k}ᶜ) old F at ht
  change Labelled.noBridge (startF C.exterior (Wiring.freshUnion ∅ F)) (stopF C.exterior (Wiring.freshUnion ∅ F)) at hb
  rw [he] at ht hb
  exact ⟨⟨F,r,C.packing_host,hb⟩,old,ht⟩

end Gap.Cover

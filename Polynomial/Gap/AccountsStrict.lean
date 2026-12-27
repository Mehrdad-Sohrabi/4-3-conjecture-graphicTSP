import Gap.AccountsExit
import Gap.AccountsResult
import Gap.TerminalStrict

/-! # Terminal replacements inside the joint price bound -/
namespace Gap.Cover.Augmentation
open Finset Labelled Missing Accounts Contraction Contraction.Plan
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {C : Cover G}
  (H : C.Augmentation) (k : C.Piece)

def fitsGate (budget : ℝ) :=
  GateCan G (a H.links) (b H.links) (fiber k) (H.roots k) H.level budget

theorem combine_gates (cost : C.Piece → ℝ) (h : ∀ k, H.fitsGate k (cost k)) :
    ∃ t, Tour G t ∧ 3 * length t ≤ ∑ k, cost k := by
  refine Accounts.simultaneous (owner:=C.owner) (cell:=fiber) (root:=H.roots) (base:=H.plan.lower H.plan.tree.root)
    (rank:=H.level) (fun _ _ => mem_fiber) ?_ ?_ (fun e => (Plan.host H.links C.packing_host e).ne)
      (expanded H.links) cost h
  · intro k
    by_cases hx : k = H.plan.tree.root <;> simp [roots,hx]
  exact fun _ _ hv _ hw => congrArg H.rank ((mem_fiber.mp hv).trans (mem_fiber.mp hw).symm)

variable {H k}
variable {e d : Plan.Label H.links} (he : e ∈ H.outs k) (hd : d ∈ H.outs k)
    (hne : a H.links e ≠ a H.links d) (hn : Isolated he hd)
include he hd hne hn

lemma states {m : ℕ} {c o : Assembly.Piece ↥(fiber k)}
    (hc : Tour (inside k) c) (hop : OpenTour (inside k) (site he) (site hd) o)
    (h : length c + 2 * length o ≤ 4 * (Fintype.card ↥(fiber k) : ℝ) - 6 + 2 * m) :
    H.fitsGate k (H.allowanceCost k m) := by
  have hx : k ≠ H.plan.tree.root :=
    fun h => (ne_empty_iff_nonempty.mpr ⟨e,he⟩) ((H.counts k).1.mpr h)
  apply (terminal_cost he hd hne hn hc hop).mono
  rw [allowanceCost,ite_eq_right hx]
  rw [Fintype.card_coe] at h
  linarith

lemma terminal_degree (ht : (H.inn k (a H.links e)).card = 2) :
    H.fitsGate k (H.allowanceCost k 1) := by
  have h₁ : site he ≠ site hd := fun h => hne (congrArg Subtype.val h)
  have h₂ : (Slots.neigh (inside k) (site he)).card = 2 := by
    rw [member_degree,← H.inner_card k _ (site he).property]
    exact ht
  have hs : Subcubic (inside k) := Subcubic.part (show Subcubic C.packing from C.subcubic) _
  obtain ⟨c,o,hc,hop,h⟩ := two_terminal_root (member_twoConnected C.subcubic k) h₁ h₂ (fun i _ => hs i)
  apply states he hd hne hn hc hop
  rw [Nat.cast_one]
  linarith

lemma terminal_path (p : (inside k).Walk (site he) (site hd)) (hp : p.IsPath)
    (hlong : 2 * (fiber k).card < 3 * p.length) :
    H.fitsGate k (H.allowanceCost k 0) := by
  have h₁ : site he ≠ site hd := fun h => hne (congrArg Subtype.val h)
  have hs : Subcubic (inside k) := Subcubic.part (show Subcubic C.packing from C.subcubic) _
  have ht : OneHigh (inside k) := fun i _ hi => ((hs i).not_gt hi).elim
  obtain ⟨c,o,hc,hop,h⟩ := two_terminal_strict_long_path (member_twoConnected C.subcubic k) ht h₁ p hp
    (by rwa [Fintype.card_coe])
  apply states he hd hne hn hc hop
  rwa [Nat.cast_zero,mul_zero,add_zero]

end
end Gap.Cover.Augmentation

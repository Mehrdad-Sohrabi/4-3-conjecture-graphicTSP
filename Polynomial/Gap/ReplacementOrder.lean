import Gap.ReplacementPrice
import Gap.TerminalStrict
import Gap.SeparationApplications

/-!
# Apply the basic labelled order on the exterior of a two-edge cut

The exterior includes a specified virtual label, which may be parallel
to an existing edge. The additional dummy at the original terminals is
different from that label. Only the latter dummy is free in the basic
estimate, so the price of the virtual edge must be subtracted on expansion.
-/
noncomputable section
namespace Gap.Replacement
open Finset Sum Labelled Terminal
open scoped Classical
variable {V W E : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    [Fintype E] {s t : V} {u v : W}
    {G : SimpleGraph V} {H : SimpleGraph W} {K : SimpleGraph (V ⊕ W)}

/-- Remove one distinguished label, keeping all parallel labels. -/
def without (A B : E → V) (d : E) (M : E → ℕ) :=
  matrix A B (fun e => if e = d then 0 else M e)

omit [Fintype V] in
theorem split_label (A B : E → V) (d : E) (M : E → ℕ) :
    link (without A B d M) (A d) (B d) (M d) = matrix A B M := by
  funext i j
  unfold link without matrix
  rw [← sum_erase_add _ _ (mem_univ d),← sum_erase_add univ
    (fun e => (if j = B e then if i = A e then M e else 0 else 0) +
      (if j = A e then if i = B e then M e else 0 else 0)) (mem_univ d)]
  simp only [ite_true,ite_self,add_zero,add_assoc]
  congr 1
  exact sum_congr rfl fun e he => by rw [ite_eq_right (mem_erase.mp he).1]

omit [Fintype V] in
theorem without_supp {A B : E → V} {d : E}
    (ha : ∀ e, e ≠ d → G.Adj (A e) (B e)) (M : E → ℕ)
    (i j : V) (hij : ¬ G.Adj i j) : without A B d M i j = 0 := by
  unfold without matrix
  apply sum_eq_zero
  intro e _
  by_cases he : e = d
  · simp [he]
  have h := ha e he
  have := h.symm
  split_ifs <;> grind

private theorem exterior {A B : E → V} {d : E}
    (ha : ∀ e, e ≠ d → G.Adj (A e) (B e)) (M : E → ℕ) (hk : M d ≤ 2)
    (b : Bool) (hm : (b = false → Tour (⊤ : SimpleGraph V) (matrix A B M)) ∧
      (b = true → OpenTour (⊤ : SimpleGraph V) s t (matrix A B M))) :
    ExteriorState G (A d) (B d) s t (without A B d M) (M d) b := by
  refine ⟨⟨matrix_symm _ _ _,without_supp ha M,?_,hk⟩,?_,?_⟩
  · rw [split_label]
    cases b with
    | false => exact (hm.1 rfl).conn
    | true => exact (hm.2 rfl).conn
  · rw [split_label]
    exact fun h => (hm.1 h).even
  · rw [split_label]
    exact fun h => (hm.2 h).odd

/-- Strict savings pass through the cut when the exterior has the
labelled bipolar order used in the proof of the basic terminal bound. -/
theorem ordered (A B : E → V) (d : E) (f : V → ℕ)
    (hst : s ≠ t) (hb : noBridge A B) (ha : ∀ e, e ≠ d → G.Adj (A e) (B e))
    (hd : ∀ e, f (B e) < f (A e)) (hs : (inc A B s).card ≤ 2)
    (hr : ∀ i, i ≠ t → (inc A B i).card ≤ 3)
    (hdown : ∀ i, i ≠ t → ∃ e, A e = i)
    (hup : ∀ i, i ≠ s → i ≠ t → ∃ e, B e = i)
    (hsite : Sites G H K (A d) (B d) u v)
    (hi : ∃ c o, Tour H c ∧ OpenTour H u v o ∧
      length c + 2 * length o ≤ 4 * (Fintype.card W : ℝ) - 6) :
    ∃ c o, Tour K c ∧ OpenTour K (inl s) (inl t) o ∧
      length c + 2 * length o ≤ 4 * (Fintype.card (V ⊕ W) : ℝ) - 6 := by
  obtain ⟨c,o,hc,ho,hprice⟩ := hi
  have hne (e : E) : A e ≠ B e := fun h => (hd e).ne (congrArg f h.symm)
  have ht (e : E) : (⊤ : SimpleGraph V).Adj (A e) (B e) := hne e
  have hl (e) : aug A t e ≠ aug B s e := by
    cases e with
    | none => exact hst.symm
    | some e => exact hne e
  obtain ⟨R,hpR,hcov⟩ := reserves A B s t hne f hd hs hr hdown hup
  obtain ⟨I,inst,p,C,hp,hp1,hC,hm⟩ := parity (aug A t) (aug B s) hl
    (noBridge_add A B s t hb f hd hdown)
  let D (i : I) (e : E) := C i (some e)
  let M (i : I) := copies R (D i)
  have hcap (i : I) : M i d ≤ 2 := by unfold M copies; split_ifs <;> decide
  have hsingle : (∑ i, if M i d = 1 then p i else 0) = 2/3 := by
    refine Eq.trans ?_ (hm (some d))
    apply sum_congr rfl
    intro i _
    cases he : C i (some d) <;> cases hr : R d <;> simp [M,copies,D,he,hr]
  have hs' (i : I) := exterior (d:=d) ha (M i) (hcap i) (C i none)
    (realize A B s t ht f hd R hcov (C i) (hC i))
  apply strict_reduction hsite hc ho hprice hp hp1 (hm none) hsingle hs'
  simp only [split_label,matrix_length,mul_sum]
  rw [sum_comm]
  apply le_trans _ hpR
  exact le_of_eq (sum_congr rfl fun e _ => mean_price p D hp1 (fun j => hm (some j)) R e)

open Links Separation

omit [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] in
theorem Sites.flip {a b : V} (h : Sites G H K a b u v) : Sites G H K b a v u :=
  ⟨h.outer,h.inner,h.right,h.left,h.distinct.symm⟩

/-- The exterior need only be a connected bridgeless subcubic labelled
graph. This also handles a virtual edge parallel to a physical one. -/
theorem labelled (L : Ends V E) (d : E) (hst : s ≠ t)
    (hl : ∀ e, L.a e ≠ L.b e) (hg : (graph L).Connected) (hb : noBridge L.a L.b)
    (hd : ∀ i, (inc L.a L.b i).card ≤ 3) (hs : (inc L.a L.b s).card ≤ 2)
    (ha : ∀ e, e ≠ d → G.Adj (L.a e) (L.b e))
    (hsite : Sites G H K (L.a d) (L.b d) u v)
    (hi : ∃ c o, Tour H c ∧ OpenTour H u v o ∧
      length c + 2 * length o ≤ 4 * (Fintype.card W : ℝ) - 6) :
    ∃ c o, Tour K c ∧ OpenTour K (inl s) (inl t) o ∧
      length c + 2 * length o ≤ 4 * (Fintype.card (V ⊕ W) : ℝ) - 6 := by
  obtain ⟨f,hf,hdown,hup⟩ := bipolar (of_subcubic hl hg hb hd) hst
  let A := fun e => if f (L.b e) < f (L.a e) then L.a e else L.b e
  let B := fun e => if f (L.b e) < f (L.a e) then L.b e else L.a e
  have orient (e : E) : L.joins e (A e) (B e) ∧ f (B e) < f (A e) := by
    have h := hf.ne (hl e)
    unfold A B Ends.joins
    split <;> grind
  have hinc (i : V) : inc A B i = inc L.a L.b i := by
    ext e
    have h := (orient e).1
    unfold Ends.joins at h
    simp only [inc,mem_filter]
    grind
  have hb' : noBridge A B := by
    intro S e he hne
    have pass {c : E} (hc : c ≠ e) (h : L.a c ∈ S ↔ L.b c ∉ S) :
        ∃ j, j ≠ e ∧ (A j ∈ S ↔ B j ∉ S) := by
      have hj := (orient c).1
      unfold Ends.joins at hj
      exact ⟨c,hc,by grind⟩
    rcases (orient e).1 with h|h
    · obtain ⟨c,hc,hc'⟩ := hb S e (by rwa [h.1]) (by rwa [h.2])
      exact pass hc hc'
    · obtain ⟨c,hc,hc'⟩ := hb Sᶜ e (by simpa [h.1]) (by simpa [h.2])
      simp only [mem_compl] at hc'
      exact pass hc (by tauto)
  have ha' (e : E) (he : e ≠ d) : G.Adj (A e) (B e) := by
    have h := ha e he
    rcases (orient e).1 with r|r
    · rwa [r.1,r.2] at h
    · rw [r.1,r.2] at h
      exact h.symm
  have down (i : V) (hit : i ≠ t) : ∃ e, A e = i := by
    obtain ⟨j,⟨e,he⟩,hle⟩ := hdown i hit
    obtain ⟨h₁,h₂⟩ := orient e
    unfold Ends.joins at he h₁
    exact ⟨e,by grind⟩
  have up (i : V) (his : i ≠ s) (_ : i ≠ t) : ∃ e, B e = i := by
    obtain ⟨j,⟨e,he⟩,hle⟩ := hup i his
    obtain ⟨h₁,h₂⟩ := orient e
    unfold Ends.joins at he h₁
    exact ⟨e,by grind⟩
  have step (u v : W) := ordered (u:=u) (v:=v) (G:=G) (H:=H) (K:=K) A B d f hst hb' ha'
    (fun e => (orient e).2) (by rwa [hinc]) (fun i _ => by rw [hinc]; exact hd i) down up
  rcases (orient d).1 with h|h
  · rw [h.1,h.2] at hsite
    exact step _ _ hsite hi
  · rw [h.1,h.2] at hsite
    obtain ⟨c,o,hc,ho,hb⟩ := hi
    exact step _ _ hsite.flip ⟨c,o,hc,⟨ho.symm,ho.supp,fun i => (ho.odd i).trans or_comm,
      ho.conn⟩,hb⟩

end Gap.Replacement

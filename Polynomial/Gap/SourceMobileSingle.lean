import Gap.SourceMobileSplit

/-! A single site with an effective source. The bipolar order can
omit a red edge to allow a cubic source. This works both at a root
and with a sole reserved exit. -/
noncomputable section
namespace Gap.Source
open Finset Sum Labelled Circle.Stem Slots Terminal
open scoped Classical
variable {X V D E : Type} [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X]
    [Fintype E] [Fintype D] {G : SimpleGraph V} {p c : V} {A B : E → V} {f : V → ℕ}
    {L : Exterior X V D} {H : Finset V}

def baseline (V : Type) [Fintype V] : ℝ := 4 * ((Fintype.card V : ℝ) - 1)

theorem Plan.body (h : Plan G c p A B f) (hc : L.Effective c) :
    Program L.a L.b L.z (Body G L (baseline V)) := by
  have hp (x) (hx : x ∈ pairs (X:=X) A) :
      ((inc (L.tail A) (L.head B) x).filter fun e => marked A x e).card = 2 := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    rw [marked_set,card_image_of_injective _ Sum.inr_injective]
    exact (mem_filter.mp hi).2
  apply Program.install L A B (Uniform.reach h.connected) (pairs A) (marked A)
    (by simp [pairs]) (h.expanded_loopless L) (h.expanded_safe L) (h.split_safe hc) hp
  intro I inst w C _ h₂ h₃ h₄
  obtain ⟨R,hR,hcovered⟩ := reserves A B c p h.loopless f h.desc h.source
    (fun i _ => h.degrees i) h.down h.up
  let U := fun i => C i ∘ (inr : E → D ⊕ E)
  let M := fun i => matrix A B (copies R (U i))
  have hm (i) := h.realize R hcovered _ (h₃ i)
  refine ⟨M,fun i => (hm i).physical,fun i => (hm i).parity,?_⟩
  simp only [M,matrix_length,mul_sum]
  rw [sum_comm]
  exact le_trans (le_of_eq (sum_congr rfl fun e _ =>
    mean_price w U h₂ (fun q => h₄ (inr q)) R e)) hR

omit [Fintype X] in
theorem Plan.mobile (h : Plan G c p A B f) (hc : L.Effective c) :
    Mobile L.a L.b L.z (Assessed L.a L.b (Body G L (baseline V))) := by
  intro Y F fy dy ff l r y j hl hb hs
  have hr : Relay L l r y j := ⟨hs,hl,hb⟩
  apply Program.map (h.body (hr.effective (p:=p) hc))
  rintro I _ w C _ _ _ ⟨m,hm,he,hc⟩ _ _
  exact ⟨m,hm,fun i v => by rw [hr.load _ p];exact he _ _,hc⟩

omit [Fintype X] in
theorem Input.mobile (h : Input G p H L.Effective) :
    Mobile L.a L.b L.z (Assessed L.a L.b (Body G L (baseline V))) := by
  obtain ⟨_,_,_,_,_,_,he,hh⟩ := h.order
  exact hh.mobile he

end Gap.Source

namespace Gap.Ear.Wiring
open Finset Slots Labelled Accounts Missing Contraction Source Links Circle.Stem
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G M : SimpleGraph V}
    (X : Wiring M G) {k : Member M} {v : V} {R : Finset V}

def Internal (k : Member M) :=
  Mobile X.firstEnd X.lastEnd k
    (Assessed X.firstEnd X.lastEnd (Body (inside k) (X.face k) (baseline ↥(fiber k))))

lemma fare_root (h : X.Internal k) (he : X.outs k = ∅) (hv : v ∈ fiber k) :
    X.ReadyFare k {v} (base k - 4) := by
  have hd : X.Down k := by
    intro e ha hb
    have he' : e ∈ X.outs k := mem_filter.mpr ⟨mem_univ _,ha,hb⟩
    simp [he] at he'
  apply Mobile.map h
  intro I _ w C _ hl hm
  apply X.fare_body hd hl hm (fun _ => false)
  · exact fun _ h => (disjoint_left.mp h hv (mem_singleton_self _)).elim
  rw [he,sum_empty,baseline,Fintype.card_coe,base]
  linarith

lemma fare_one (h : X.Internal k) (hd : X.Down k) (he : (X.outs k).card = 1) :
    X.ReadyFare k ∅ (base k) := by
  obtain ⟨e,he'⟩ := card_eq_one.mp he
  obtain ⟨d,rfl,_⟩ := X.face_exit (show e ∈ X.outs k by simp [he'])
  apply Mobile.map h
  intro I _ w C _ hl hm
  apply X.fare_body hd hl hm (fun _ => true)
  · exact fun _ _ => ⟨d,by simp [he'],.inl rfl⟩
  rw [he',sum_singleton,baseline,Fintype.card_coe,base]
  simp only [price,ite_true]
  linarith

lemma fare_reserve (h : X.Internal k) (hd : X.Down k) (he : (X.outs k).card = 2) :
    X.ReadyFare k ∅ (base k + 2) := by
  obtain ⟨e,f,hef,he'⟩ := card_eq_two.mp he
  obtain ⟨d,rfl,_⟩ := X.face_exit (show e ∈ X.outs k by simp [he'])
  apply Mobile.map h
  intro I _ w C _ hl hm
  apply X.fare_body hd hl hm (fun g => decide (g = Sum.inr d))
  · exact fun _ _ => ⟨d,by simp [he'],.inl (decide_eq_true rfl)⟩
  rw [he',sum_pair hef,baseline,Fintype.card_coe,base]
  simp only [price,decide_eq_true_eq,ite_true,ite_eq_right hef.symm]
  linarith

variable {C : Cover G} (Y : Wiring C.packing G) {u : C.Piece}
    {p : ↥(fiber u)}

lemma active_single (hd : ∀ i : ↥(fiber u), C.Corner i.val → (neigh (inside u) i).card = 2 →
       Y.Active u i.val)
    (haway : ∀ S : Finset ↥(fiber u), p ∉ S →
      ∀ i ∈ S, (neigh (inside u) i).card = 3 → Shore.d (inside u) S ≠ 2)
    (he : ∃ i : ↥(fiber u), i ≠ p ∧ Y.Active u i.val) : Y.Internal u := by
  obtain ⟨i,hi,he⟩ := he
  have hnp : ¬ Contraction.Plain u := fun h =>
    hi (Subtype.ext (h _ _ (mem_fiber.mp i.property) (mem_fiber.mp p.property)))
  have h₃ : 3 ≤ Fintype.card ↥(fiber u) := by rw [Fintype.card_coe];exact three u hnp
  have h₂ := member_twoConnected C.subcubic u
  have hs : Subcubic C.packing := C.subcubic
  apply Input.mobile (G:=inside u) (L:=Y.face u) (p:=p) (H:=univ.filter (fun i : ↥(fiber u) => C.Corner i.val))
  refine ⟨?_,hs.part _,ring_pair (C:=C) hnp,
    fun v hv h => Y.face_active _ (hd v (mem_filter.mp hv).2 h),
    haway,i,hi,Y.face_active i.property he⟩
  exact Source.base (h₂.connected h₃) (h₂.bridgeless h₃)

end Gap.Ear.Wiring

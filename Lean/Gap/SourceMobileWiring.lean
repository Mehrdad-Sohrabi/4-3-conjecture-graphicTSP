import Gap.SourceFaceLoad

/-! Register an arbitrary family of two-site rings. Each can change its
own internal labelled graph, including deletions and replacements.
The cost bound is valid jointly, without universal gate assumptions. -/
noncomputable section
namespace Gap.Source
open Finset Labelled Accounts
open scoped Classical
variable {X D : Type} [Fintype D] [DecidableEq X] {a b : D → X} {x : X} {P Q : Demand D}

theorem Mobile.map (h : Mobile a b x (Assessed a b P))
    (f : ∀ (I : Type) [Fintype I] (w : I → ℝ) (C : I → D → Bool),
      (∀ i, 0 < w i) → Law a b w C → P I w C → Q I w C) :
    Mobile a b x (Assessed a b Q) := by
  intro Y F _ _ _ l r y j hl hb hs
  apply Program.map (h l r y j hl hb hs)
  intro I _ w C _ _ _ hp hw hl'
  exact f I w _ hw hl' (hp hw hl')

end Gap.Source

namespace Gap.Ear.Wiring
open Finset Slots Labelled Accounts Missing Contraction Source Links Circle.Stem
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G M : SimpleGraph V}
    {X : Wiring M G} {k : Member M} {R : Finset V} {c b : ℝ}

lemma ReadyFare.mono (h : X.ReadyFare k R c) (hc : c ≤ b) : X.ReadyFare k R b := by
  apply Mobile.map h
  rintro I f w C _ _ ⟨B,m,hB,he,hm,hc'⟩
  exact ⟨B,m,hB,he,hm,hc'.trans hc⟩

variable {C : Cover G} (Y : Wiring C.packing G) {u : C.Piece}
    {i j : Y.Wire} {p q : ↥(fiber u)}

lemma fare_of_quote {d e : ↥Y.labels}
    (ho : Y.Down u) (hout : Y.outs u = {.inr e,.inr d})
    (hi : Y.a (.inr e) = p.val) (hj : Y.a (.inr d) = q.val)
    (heq : (Sum.inr e : Y.Wire) ≠ .inr d)
    (hr : Mobile Y.firstEnd Y.lastEnd u
      (Assessed Y.firstEnd Y.lastEnd (Quote (inside u) (Y.face u) p q d e))) :
    Y.ReadyFare u ∅ (base u) := by
  apply Mobile.map hr
  rintro I f w D _ _ ⟨r,s,m,_,_,hm,hc⟩
  let B (l : I) := Y.faceBits u (D l) (m l)
  let N (l : I) := append Y.a Y.b (fiber u) (Source.reserve (.inr e) r s) (B l) (m l)
  have hb (l) := Y.face_valid (hm l).symm (hm l).supp (hm l).parity
  refine ⟨B,N,fun l => Y.faceBits_old (D l) (m l),fun l => (hb l).1,?_,?_⟩
  · intro l
    exact (hm l).localize Y.physical ho (fun _ _ h => Y.host h) hout hi hj heq
      (fun _ => Y.faceBits_old _ _ _) (fun _ => Y.faceBits_old _ _ _) (hb l).2
  have len (l : I) : length (N l) =
      length (m l) + charge r (D l e) + charge s (D l d) := by
    unfold N B
    rw [paid_price hout heq,Y.faceBits_old,Y.faceBits_old]
  simp_rw [len,mul_left_comm (w _ ) (3:ℝ),← mul_sum]
  rw [Fintype.card_coe] at hc
  unfold base
  linarith

theorem fare_two_sites (hk : C.RingMember u) (hn : ¬ C.Exceptional u)
    (hd : ∀ i : ↥(fiber u), C.Corner i.val → (neigh (inside u) i).card = 2 →
       Y.Active u i.val)
    (haway : ∀ S : Finset ↥(fiber u), p ∉ S → q ∉ S →
      ∀ i ∈ S, (neigh (inside u) i).card = 3 → Shore.d (inside u) S ≠ 2)
    (ho : Y.Down u) (hout : Y.outs u = {i,j}) (hi : Y.a i = p.val) (hj : Y.a j = q.val)
    (hne : p ≠ q) (hl : Y.Away u (C.owner (Y.b i)) (C.owner (Y.b j)))
    (he : ∃ v, Inner p q v ∧ Y.Active u v.val) :
    Y.ReadyFare u ∅ (base u) := by
  have he' : i ∈ Y.outs u := by rw [hout];simp
  have hd' : j ∈ Y.outs u := by rw [hout];simp
  have heq : i ≠ j := fun h => hne (Subtype.ext (hi.symm.trans ((congrArg Y.a h).trans hj)))
  have hnp : ¬ Contraction.Plain u := fun h =>
    hne (Subtype.ext (h _ _ (mem_fiber.mp p.property) (mem_fiber.mp q.property)))
  have h₃ : 3 ≤ Fintype.card ↥(fiber u) := by rw [Fintype.card_coe];exact three u hnp
  have h₂ := member_twoConnected C.subcubic u
  have hs : Subcubic C.packing := C.subcubic
  obtain ⟨e,rfl,hpe,hte⟩ := Y.face_exit he'
  obtain ⟨d,rfl,hqd,htd⟩ := Y.face_exit hd'
  have hp : Exit (Y.face u) p e := ⟨hpe.incident,hpe.site.trans (Subtype.ext hi)⟩
  have hq : Exit (Y.face u) q d := ⟨hqd.incident,hqd.site.trans (Subtype.ext hj)⟩
  have hlink : (Y.face u).Linked p q := ⟨e,d,_,_,hp.site,hq.site,hte,htd,hl⟩
  obtain ⟨v,hv,he⟩ := he
  have hr : Mobile Y.firstEnd Y.lastEnd u
      (Assessed Y.firstEnd Y.lastEnd (Quote (inside u) (Y.face u) p q d e)) := by
    exact Source.mobile_two (V:=↥(fiber u)) (D:=↥Y.labels) (X:=C.Piece)
      (G:=inside u) (L:=Y.face u) (h₂.connected h₃) (h₂.bridgeless h₃) (hs.part _)
      (ring_pair (C:=C) hnp) (fun i hi hu =>
      Y.face_active i.property (hd i (mem_filter.mp hi).2 hu)) (ring_triangle hk hn) haway
      hne hlink hq hp ⟨v,hv,Y.face_active v.property he⟩
  exact @fare_of_quote V _ _ G C Y u p q d e ho hout hi hj heq hr

end Gap.Ear.Wiring

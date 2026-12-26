import Gap.JoinThree

/-! # Lifting the protected two-site law to all three physical exits -/
noncomputable section
namespace Gap.Ear.Wiring
open Finset Slots Labelled Accounts Missing Contraction Source Links Circle.Stem
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {C : Cover G} (X : Wiring C.packing G) {k : C.Piece}
    {p q : ↥(fiber k)} {i j t : ↥X.labels}

theorem triple_quoted (hd : X.Down k) (hout : X.outs k = {.inr i,.inr j,.inr t})
    (hi : X.a (.inr i) = p.val) (hj : X.a (.inr j) = p.val) (ht : X.a (.inr t) = q.val)
    (hij : i ≠ j) (hne : p ≠ q) (dp : (neigh (inside k) p).card = 2)
    (hs : Safe X.firstEnd X.lastEnd k (picked {i,j}))
    (h : let K := collected (X.face k) p {i,j} hs
         Mobile K.a K.b K.z (Assessed K.a K.b (Quote (inside k) K p q (some t) none))) :
    X.ReadyFare k ∅ (base k) := by
  let L := X.face k
  let K := collected L p {i,j} hs
  have hit : i ≠ t := fun h => hne (Subtype.ext (by rw [← hi,← ht,h]))
  have hjt : j ≠ t := fun h => hne (Subtype.ext (by rw [← hj,← ht,h]))
  have he (e) (he : e ∈ ({i,j} : Finset ↥X.labels)) : Exit L p e := by
    have hh : Sum.inr e ∈ X.outs k := by simp [hout] ; simp at he; tauto
    obtain ⟨d,hde,hd,_⟩ := X.face_exit hh
    cases Sum.inr.inj hde
    exact ⟨hd.incident,hd.site.trans (Subtype.ext (by simp at he;rcases he with rfl|rfl <;> assumption))⟩
  have hsub : ({i,j} : Finset ↥X.labels) ⊆ inc X.firstEnd X.lastEnd k :=
    fun _ hv => (he _ hv).incident
  have hmob : Mobile K.a K.b K.z (Assessed K.a K.b (Quote (inside k) K p q (some t) none)) := h
  apply Mobile.map (Mobile.group_pair L.loopless hsub (card_pair hij) hs hmob)
  rintro I f w D _ _ ⟨B,hB,hh,hL,r,s,m,hr,_,hm,hc⟩
  have hr' : r = true := by
    cases r
    · have := hr rfl
      omega
    rfl
  subst r
  let b (l : I) := X.faceBits k (D l) (m l)
  let N (l : I) := append X.a X.b (fiber k) (Source.reserve (.inr t) s false) (b l) (m l)
  have hv (l) (v : ↥(fiber k)) : Even (deg (m l) v + L.load (D l) v) := by
    have hu := collected_load (L:=L) (p:=p) (fun d hd => (he d hd).site) hs (C:=B l)
      (hL.even l none) v
    simp_rw [hB] at hu
    rw [Nat.even_add,hu]
    exact Nat.even_add.mp ((hm l).parity v)
  have hb (l) := X.face_valid (hm l).symm (hm l).supp (hv l)
  refine ⟨b,N,fun l => X.faceBits_old _ _,fun l => (hb l).1,?_,?_⟩
  · intro l
    apply extend_local X.physical hd (hm l).symm
      (fun u v h => (hm l).supp _ _ (mt (fun h' => X.host h') h))
    · intro v
      rw [Nat.even_add,← Nat.not_odd_iff_even (n:=marks X.a X.b (fiber k) (b l) v.val),
          (hb l).2,Nat.not_odd_iff_even]
      exact Nat.even_add.mp (hv l v)
    intro T hn hz
    apply (hm l).connected T hn
    · intro hp
      obtain ⟨d,h₁,h₂⟩ := hh l
      have hu := hz (.inr d) (by rw [show outgoing X.a X.b (fiber k) = _ from hout];simp at h₁ ⊢;tauto) p
        (by simp at h₁;rcases h₁ with rfl|rfl <;> assumption) hp
      simp [copies,b,X.faceBits_old,h₂] at hu
    intro hq
    have hu := hz (.inr t) (by rw [show outgoing X.a X.b (fiber k) = _ from hout];simp) q ht hq
    rw [reserved_bit] at hu
    cases s <;> cases h' : D l t <;> simp [charge,Circle.reserved,b,X.faceBits_old,hB,h'] at hu ⊢
  have len (l : I) : length (N l) =
      length (m l) + charge true (B l none) + charge s (B l (some t)) := by
    apply X.three_length hout hij hit hjt
    · intro d; simp [b,hB,X.faceBits_old]
    · simpa only [b,X.faceBits_old] using hh l
    exact split_flag (B l) (hL.even l none) hsub
  simp_rw [len,mul_left_comm (w _ ) (3:ℝ),← mul_sum]
  rw [Fintype.card_coe] at hc
  unfold base
  linarith

end Gap.Ear.Wiring

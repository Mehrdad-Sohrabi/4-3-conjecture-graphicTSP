import Poly.CoupleMulti

/-! # Merging two actual cycles at the crossing edges -/
namespace Poly.Coupling.Multi
variable {V E W F : Type} {G : Multi V E} {H : Multi W F}
    {p q : V} {r s : W}

def flip (t b : Bool) := if t then !b else b

theorem twice (t b : Bool) : flip t (flip t b) = b := by cases t <;> cases b <;> rfl

theorem aligned (b c : Bool) : flip (decide (b ≠ c)) c = b := by cases b <;> cases c <;> rfl

theorem recover (t b : Bool) : decide (b ≠ flip t b) = t := by cases t <;> cases b <;> rfl

variable [DecidableEq V] [Fintype V] [Fintype E]

def Open.closeEquiv (h : G.Open p q) : (G.add p q).Coloring ≃ G.Coloring where
  toFun c := ⟨c.val,fun e => c.property (some e)⟩
  invFun c := ⟨c.val,by
    rintro (_|e)
    · exact h.same c
    exact c.property e⟩
  left_inv _ := rfl
  right_inv _ := rfl

def Open.hubEquiv (h : G.Open p q) : (G.hub p q).Coloring ≃ G.Coloring where
  toFun c := ⟨fun i => c.val (some i),fun e => c.property (some (some e))⟩
  invFun c := ⟨fun i => i.elim (c.val p) c.val,by
    rintro (_|_|e)
    · rfl
    · exact (h.same c).symm
    exact c.property e⟩
  left_inv c := by
    apply Subtype.ext
    funext i
    cases i with
    | none => exact c.property none
    | some => rfl
  right_inv _ := rfl

theorem Open.count_close (h : G.Open p q) : (G.add p q).count = G.count := by
  apply Nat.pow_right_injective (show 2 ≤ 2 by decide)
  change 2 ^ (G.add p q).count = 2 ^ G.count
  rw [← color_count,← color_count,Nat.card_congr h.closeEquiv]

theorem Open.count_hub (h : G.Open p q) : (G.hub p q).count = G.count := by
  apply Nat.pow_right_injective (show 2 ≤ 2 by decide)
  change 2 ^ (G.hub p q).count = 2 ^ G.count
  rw [← color_count,← color_count,Nat.card_congr h.hubEquiv]

variable [DecidableEq W] [Fintype W] [Fintype F]

/-- A coloring of the joined graph, with one independent bit, is equivalent
to independent colorings of its two sides. Flip every color on the right
precisely when the first pair of terminals disagrees. The second pair then
agrees by the degree parity lemma. -/
def glueEquiv (hg : G.Open p q) (hh : H.Open r s) :
    (G.glue H p q r s).Coloring × Bool ≃ G.Coloring × H.Coloring where
  toFun z := (⟨fun i => z.1.val (.inl i),fun e => z.1.property (some (some (.inl e)))⟩,
    ⟨fun j => flip z.2 (z.1.val (.inr j)),
      fun e => congrArg (flip z.2) (z.1.property (some (some (.inr e))))⟩)
  invFun z :=
    let t := decide (z.1.val p ≠ z.2.val r)
    (⟨Sum.elim z.1.val (flip t ∘ z.2.val),by
       rintro (_|_|e|e)
       · exact (aligned _ _).symm
       · change z.1.val q = flip t (z.2.val s)
         rw [← hg.same z.1,← hh.same z.2]
         exact (aligned _ _).symm
       · exact z.1.property e
       exact congrArg (flip t) (z.2.property e)⟩,t)
  left_inv z := by
    have hp : z.1.val (.inl p) = z.1.val (.inr r) := z.1.property none
    have ht : decide (z.1.val (.inl p) ≠ flip z.2 (z.1.val (.inr r))) = z.2 := by
      rw [hp,recover]
    apply Prod.ext _ ht
    apply Subtype.ext
    funext i
    cases i with
    | inl => rfl
    | inr j =>
      change flip (decide (z.1.val (.inl p) ≠ flip z.2 (z.1.val (.inr r))))
        (flip z.2 (z.1.val (.inr j))) = _
      rw [ht,twice]
  right_inv z := by
    refine Prod.ext ?_ ?_
    · rfl
    apply Subtype.ext
    funext i
    exact twice _ _

theorem count_glue (hg : G.Open p q) (hh : H.Open r s) :
    (G.glue H p q r s).count + 1 = G.count + H.count := by
  apply Nat.pow_right_injective (show 2 ≤ 2 by decide)
  change 2 ^ ((G.glue H p q r s).count + 1) = 2 ^ (G.count + H.count)
  have he := Nat.card_congr (glueEquiv hg hh)
  rw [Nat.card_prod,Nat.card_prod,color_count,color_count,color_count,
    Nat.card_eq_fintype_card,Fintype.card_bool] at he
  rw [pow_succ,pow_add,he]

/-- Both virtual edges are used. Removing each and splicing the exposed
terminals produces a 2-factor with one fewer component than their sum. -/
theorem two_active (hg : (G.add p q).Factor) (hh : (H.add r s).Factor) :
    (G.glue H p q r s).Factor ∧
    (G.glue H p q r s).count + 1 = (G.add p q).count + (H.add r s).count := by
  have u := (G.add_iff p q).mp hg
  have v := (H.add_iff r s).mp hh
  exact ⟨u.glue v,by rw [u.count_close,v.count_close,count_glue u v]⟩

/-- Neither virtual edge is used. -/
theorem two_inactive (hg : G.Factor) (hh : H.Factor) :
    (G.union H).Factor ∧ (G.union H).count = G.count + H.count :=
  ⟨hg.union hh,count_union G H⟩

/-- A hub is incident with the two selected labels in their agreed order.
The two spokes can meet the same vertex on their own side. -/
theorem three_active (hg : (G.hub p q).Factor) (hh : (H.hub r s).Factor) :
    (G.glue H p q r s).Factor ∧
    (G.glue H p q r s).count + 1 = (G.hub p q).count + (H.hub r s).count := by
  have u := (G.hub_iff p q).mp hg
  have v := (H.hub_iff r s).mp hh
  exact ⟨u.glue v,by rw [u.count_hub,v.count_hub,count_glue u v]⟩

end Poly.Coupling.Multi

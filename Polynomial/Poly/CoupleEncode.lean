import Poly.CoupleTransport
import Poly.CoupleTime

/-!
# Polynomial-time coupling for arbitrary encoded rows

A terminal 1 bit makes every binary string a canonical numeral, including
strings ending in zero. Pair its numeral with the boundary state's numeral.
After coupling, retain the row identifiers and remove the terminal bits.
The output is exactly the prescribed encoding of the original row pairs.
-/

namespace Poly.Coupling.Machine
open GraphicTSP GraphicTSP.PolyTime Turing.MultiTapeTM ComputableInPolyTime
variable {α β σ γ : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {encS : σ ↪ List Bool} {input : γ ↪ List Bool}

def serial (enc : α ↪ List Bool) (x : α) := ofBits (enc x ++ [true])
def strip (x : Tag) := x.2.bits.reverse.tail.reverse

theorem serial_bits (enc : α ↪ List Bool) (x : α) :
    (serial enc x).bits = enc x ++ [true] := by
  rw [serial,bits_ofBits,List.rdropWhile_append]
  simp

theorem serial_inj (enc : α ↪ List Bool) : Function.Injective (serial enc) := by
  intro x y he
  have h := congrArg Nat.bits he
  rw [serial_bits,serial_bits] at h
  exact enc.injective (List.append_cancel_right h)

def label (e : α ↪ List Bool) (es : σ ↪ List Bool) (state : α → σ) (x : α) : Tag :=
  (serial es (state x),serial e x)

theorem strip_label (e : α ↪ List Bool) (es : σ ↪ List Bool) (state : α → σ) (x : α) :
    strip (label e es state x) = e x := by
  simp [strip,label,serial_bits]

theorem serial_time (e : α ↪ List Bool) : ComputableInPolyTime (serial e) e encNat :=
  bitsToNat.comp (bitsAppend (show ComputableInPolyTime e e encBits from .of_eq (fun _ => rfl))
    (const [true]))

theorem strip_time : ComputableInPolyTime strip encTag encBits :=
  bitsReverse.comp (bitsTail.comp (bitsReverse.comp (natBits.comp (snd _ _))))

theorem label_time {state : γ → α → σ}
    (hs : ComputableInPolyTime (fun z : γ × α => state z.1 z.2) (encPair input encA) encS) :
    ComputableInPolyTime (fun z : γ × α => label encA encS (state z.1) z.2)
      (encPair input encA) encTag :=
  ((serial_time encS).comp hs).prod ((serial_time encA).comp (snd _ _))

theorem map_time {p : γ → Law α} {f : γ → α → β}
    (hp : ComputableInPolyTime p input (encLaw encA))
    (hf : ComputableInPolyTime (fun z : γ × α => f z.1 z.2) (encPair input encA) encB) :
    ComputableInPolyTime (fun z => (p z).map (f z)) input (encLaw encB) := by
  have h := law_parts.comp hp
  have h₁ := (snd input (encCell encA))
  have h₂ := make_time (hf.comp ((fst _ _).prod (value_time h₁))) (mass_time h₁)
  exact law_make.comp (((fst _ _).comp h).prod
    (mapWithInput (f:=fun z => relabel (f z)) ((snd _ _).comp h) h₂))

theorem mapped_code {f : α → β} (h : ∀ x, encA x = encB (f x)) (p : Law α) :
    encLaw encA p = encLaw encB (p.map f) := by
  have hl (xs : Rows α) :
      encList (encCell encA) xs = encList (encCell encB) (xs.map (relabel f)) := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      have hc : encCell encA x = encCell encB (relabel f x) := by
        change encPair encA encNat (x.value,x.mass) = encPair encB encNat (f x.value,x.mass)
        simp [encPair_apply,h]
      rw [List.map_cons,encList_cons,encList_cons,hc,ih]
  change encPair encNat (encList (encCell encA)) (p.den,p.cells) =
    encPair encNat (encList (encCell encB)) (p.den,p.cells.map (relabel f))
  rw [encPair_apply,encPair_apply]
  exact congrArg _ (hl _)

variable [DecidableEq σ]

theorem encoded_result (e : α ↪ List Bool) (d : β ↪ List Bool) (es : σ ↪ List Bool)
    (left : α → σ) (right : β → σ) (p : Law α) (q : Law β) :
    encLaw (encPair e d) (couple left right p q) =
      encLaw (encPair encBits encBits)
        ((couple Prod.fst Prod.fst (p.map (label e es left))
          (q.map (label d es right))).map (Prod.map strip strip)) := by
  have h (x y) : (label d es right y).1 = (label e es left x).1 ↔ right y = left x :=
    (serial_inj es).eq_iff
  rw [relabel_couple left right _ _ _ _ h]
  have hh {δ ε ζ : Type} (x : Law δ) (f : δ → ε) (g : ε → ζ) :
      (x.map f).map g = x.map (g ∘ f) := by simp [Law.map,Function.comp_def]
  rw [hh]
  apply mapped_code
  intro x
  simp [encPair_apply,strip_label]

/-- The laws and both state procedures may read the same input. -/
theorem couple_with_input {left : γ → α → σ} {right : γ → β → σ}
    {p : γ → Law α} {q : γ → Law β}
    (hp : ComputableInPolyTime p input (encLaw encA))
    (hq : ComputableInPolyTime q input (encLaw encB))
    (hl : ComputableInPolyTime (fun z : γ × α => left z.1 z.2) (encPair input encA) encS)
    (hr : ComputableInPolyTime (fun z : γ × β => right z.1 z.2) (encPair input encB) encS) :
    ComputableInPolyTime (fun z => couple (left z) (right z) (p z) (q z))
      input (encLaw (encPair encA encB)) := by
  have l := map_time (f:=fun z => label encA encS (left z)) hp (label_time (state:=left) hl)
  have r := map_time (f:=fun z => label encB encS (right z)) hq (label_time (state:=right) hr)
  have h := couple_time.comp (l.prod r)
  have hs : ComputableInPolyTime (Prod.map strip strip)
      (encPair encTag encTag) (encPair encBits encBits) :=
    (strip_time.comp (fst _ _)).prod (strip_time.comp (snd _ _))
  exact (map_time (f:=fun _ => Prod.map strip strip) h
    (hs.comp (snd _ _))).of_enc_eq (fun z =>
      encoded_result encA encB encS (left z) (right z) (p z) (q z))

/-- Binary masses and arbitrary encoded rows, under any polynomial-time
boundary maps. There is no assumption of validity or balanced masses. -/
theorem couple_general {left : α → σ} {right : β → σ}
    (hl : ComputableInPolyTime left encA encS)
    (hr : ComputableInPolyTime right encB encS) :
    RunsInPolyTime (encPair (encLaw encA) (encLaw encB)) (encLaw (encPair encA encB))
      (fun z => couple left right z.1 z.2) :=
  runsInPolyTime_of_computableInPolyTime
    (couple_with_input (left:=fun _ => left) (right:=fun _ => right)
      (fst _ _) (snd _ _) (hl.comp (snd _ _)) (hr.comp (snd _ _)))

end Poly.Coupling.Machine

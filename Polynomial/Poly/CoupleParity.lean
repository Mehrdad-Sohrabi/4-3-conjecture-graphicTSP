import Poly.CoupleExpand

/-! # Parity under physical edge subdivision -/

namespace Poly.Coupling.Multi
open Finset
variable {V E W D : Type} (M : Multi V E)

noncomputable def valence (i : V) :=
  Nat.card {e // M.a e = i} + Nat.card {e // M.b e = i}

theorem valence_eq [Fintype E] [DecidableEq V] (i : V) :
    M.valence i = M.degree i := by
  simp [valence,degree,sum_add_distrib,Nat.card_eq_fintype_card,Fintype.card_subtype]

theorem off_valence [Fintype E] (i : V) : M.missing.valence (some i) = M.valence i := by
  classical
  rw [valence_eq,valence_eq]
  simp [degree,missing]

theorem off_none [Fintype E] : M.missing.valence none = 0 := by
  classical
  rw [valence_eq]
  simp [degree,missing]

theorem on_valence [Fintype E] [DecidableEq E] (e : E) (i : V) :
    (M.selected e).valence (some i) = M.valence i := by
  classical
  let H : Multi (Option V) E :=
    ⟨some ∘ M.a,fun j => if j = e then none else some (M.b j)⟩
  change (H.add none (some (M.b e))).valence _ = _
  rw [valence_eq,valence_eq,degree_add]
  simp only [reduceCtorEq,ite_false,add_zero,Option.some.injEq]
  have he : (if M.b e = i then 1 else 0) =
      ∑ j : E, if e = j then (if M.b e = i then 1 else 0) else 0 := by simp
  rw [he,degree,degree,← sum_add_distrib]
  refine sum_congr rfl ?_
  intro j _
  by_cases hj : j = e
  · subst j
    simp [H]
  simp [H,hj,Ne.symm hj]

theorem on_none [Fintype E] [DecidableEq E] (e : E) :
    (M.selected e).valence none = 2 := by
  classical
  rw [valence_eq,selected,degree_add]
  simp [degree]

def deficit [DecidableEq V] (b : Bool) (p q i : V) :=
  if b then (if p = i then 1 else 0) + (if q = i then 1 else 0) else 0

def Ends [DecidableEq V] (b : Bool) (p q : V) :=
  ∀ i, (M.valence i + deficit b p q i) % 2 = 0

variable {M} {b : Bool} {p q : V}

theorem open_ends [Fintype E] [DecidableEq V] (h : M.Open p q) : M.Ends true p q := by
  intro i
  have := h i
  rw [valence_eq]
  simp only [deficit,ite_true,← add_assoc,this]
 

theorem factor_ends [Fintype E] [DecidableEq V] (h : M.Factor) (p q : V) : M.Ends false p q := by
  intro i
  simp [deficit,valence_eq,h i]

theorem Expansion.ends [DecidableEq V] {H : Multi W D} {f : V → W} {s t : ℕ}
    (h : M.Expansion H f s t) (hp : M.Ends b p q) :
    ∀ [DecidableEq W], H.Ends b (f p) (f q) := by
  induction h with
  | nil =>
    intro d
    rename_i hV
    have hd : d = hV := Subsingleton.elim _ _
    subst d
    exact hp
  | @off W D _ _ H f _ _ h ih =>
    intro d
    classical
    have h' := @ih (Classical.typeDecidableEq W)
    intro i
    cases i with
    | none => simp [off_none,deficit]
    | some i =>
      rw [off_valence]
      by_cases hp' : f p = i <;> by_cases hq' : f q = i <;>
        simpa [deficit,hp',hq'] using h' i
  | @on W D _ _ _ H f _ _ h e ih =>
    intro d
    classical
    have h' := @ih (Classical.typeDecidableEq W)
    intro i
    cases i with
    | none => simp [on_none,deficit]
    | some i =>
      rw [on_valence]
      by_cases hp' : f p = i <;> by_cases hq' : f q = i <;>
        simpa [deficit,hp',hq'] using h' i

end Poly.Coupling.Multi

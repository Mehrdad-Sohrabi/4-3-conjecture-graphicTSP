import Poly.MatchCore

/-! # Two dimension descent arguments

The same direction space is used for the list of requested equalities and
for the current face. A strict inclusion is witnessed explicitly by
the vector r − μ χM. Only proof terms use linear algebra.
-/
namespace Poly.Matching
open Finset
variable {E : Type} [DecidableEq E]
variable {H : System E} {x : Point E} {M C : Finset E} {t : ℚ}

def dirs (x : Point E) (P : Finset E → Prop) : Submodule ℚ (E → ℚ) where
  carrier := {v | (∀ e, x.r e = 0 → v e = 0) ∧ ∀ C, P C → row C v = 0}
  zero_mem' := by simp [row]
  add_mem' := by
    rintro a b ⟨ha,h⟩ ⟨hb,h'⟩
    exact ⟨fun e he => by simp [ha _ he,hb _ he],fun C hc => by
      simpa only [row,Pi.add_apply,sum_add_distrib] using
        (show row C a + row C b = 0 by rw [h _ hc,h' _ hc,add_zero])⟩
  smul_mem' := by
    rintro k a ⟨ha,h⟩
    exact ⟨fun e he => by simp [ha _ he],fun C hc => by
      simpa only [row,Pi.smul_apply,smul_eq_mul,← mul_sum] using
        (show k * row C a = 0 by rw [h _ hc,mul_zero])⟩

noncomputable def dim (x : Point E) (P : Finset E → Prop) :=
  Module.finrank ℚ (dirs x P)

omit [DecidableEq E] in
theorem dim_le [Fintype E] (x : Point E) (P : Finset E → Prop) :
    dim x P ≤ Fintype.card E :=
  (Submodule.finrank_le (dirs x P)).trans (Module.finrank_pi ℚ).le

def Tight (H : System E) (x : Point E) (C : Finset E) :=
  H.odd C ∧ slack x C = 0

theorem Supported.zero (hs : Supported x M) {e} (he : x.r e = 0) (t : ℚ) :
    (x.sub M t).r e = 0 := by
  have hne : e ∉ M := fun h => (ne_of_gt (hs _ h)) he
  simp [Point.sub,he,bit,hne]

theorem in_dirs {P : Finset E → Prop} (hs : Supported x M)
    (h : ∀ C, P C → slack x C = 0 ∧ hits M C = 1) :
    (x.sub M x.mass).r ∈ dirs x P := by
  refine ⟨fun _ he => hs.zero he _,fun C hc => ?_⟩
  rw [row_sub,(h C hc).2,sub_eq_zero.mp (h C hc).1]
  simp

theorem request_drop [Fintype E] {R : List (Finset E)} (hp : 0 < x.mass)
    (hs : Supported x M) (hr : ∀ C ∈ R, slack x C = 0 ∧ hits M C = 1)
    (hc : slack x C = 0) (hh : 1 < hits M C) :
    dim x (· ∈ C::R) < dim x (· ∈ R) := by
  apply Submodule.finrank_lt_finrank_of_lt
  refine ⟨?_,?_⟩
  · rintro v ⟨hv,h⟩
    exact ⟨hv,fun S hS => h _ (List.mem_cons_of_mem _ hS)⟩
  intro hle
  have h := (hle (in_dirs (P:=(· ∈ R)) hs hr)).2 C List.mem_cons_self
  rw [row_sub,sub_eq_zero.mp hc] at h
  have : (1:ℚ) < hits M C := by exact_mod_cast hh
  nlinarith

/-- Either the cap was reached or a row with at least two selected
edges has become tight. -/
def Blocked (H : System E) (x : Point E) (M : Finset E) (t : ℚ) :=
  t = cap x M ∨ ∃ C, H.odd C ∧ 1 < hits M C ∧ slack (x.sub M t) C = 0

theorem survives {s : ℚ} (hm : Perfect H M) (hp : Pass H (x.sub M s)) (hpos : 0 < s)
    (hc : Tight H x C) (t : ℚ) : Tight H (x.sub M t) C := by
  refine ⟨hc.1,?_⟩
  rw [slack_sub,hc.2,respected hm hc.1 hc.2 hp hpos]
  simp

theorem face_drop [Fintype E] {s : ℚ} (hm : Perfect H M) (hs : Supported x M)
    (hp : Pass H (x.sub M s)) (hpos : 0 < s) (hb : Blocked H x M t)
    (hl : 0 < (x.sub M t).mass) :
    dim (x.sub M t) (Tight H (x.sub M t)) < dim x (Tight H x) := by
  apply Submodule.finrank_lt_finrank_of_lt
  refine ⟨?_,?_⟩
  · rintro v ⟨hv,h⟩
    exact ⟨fun e he => hv e (hs.zero he _),fun C hc => h C (survives hm hp hpos hc _)⟩
  intro hle
  have h := hle (in_dirs (P:=Tight H x) hs (fun C hc =>
    ⟨hc.2,respected hm hc.1 hc.2 hp hpos⟩))
  change 0 < x.mass - t at hl
  rcases hb with he|⟨C,hc,hh,hc'⟩
  · rcases cap_mem x M with hμ|⟨e,he',hr⟩
    · linarith
    have hz := h.1 e (by simp [Point.sub,bit,he',hr,he])
    simp [Point.sub,bit,he'] at hz
    linarith
  have hz := h.2 C ⟨hc,hc'⟩
  rw [row_sub] at hz
  rw [slack_sub,slack] at hc'
  have hgt : (1:ℚ) < hits M C := by exact_mod_cast hh
  nlinarith [mul_pos hl (sub_pos.mpr hgt)]

end Poly.Matching

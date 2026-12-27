import Poly.RemoteRunFlag

/-! # Local conditions for a two-colour assignment on an ordinary cycle -/
namespace Poly.Layout.Physical.Remote
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime Finset Gap Gap.Ear Gap.Contraction
open Poly.Layout Dispatch Trim Poly.Layout.Physical Gap.Ear.Wiring Gap.Missing Gap.Accounts
open Turing.MultiTapeTM ComputableInPolyTime
open scoped Classical

open Poly.Kernel Gap.Labelled Gap.Circle.Stem
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G}
    {X : Wiring C.packing G} {d : Record} {w : Solution} {r k : C.Piece}
    {v : Fin n} {S : List ℕ} {T : Rows} {P : Fin n → Finset X.Wire}
    {L : ∀ k, Option (X.Pivot k)}

variable {h : Recorded d C} {hw : Written d C X w}

variable {ho : Downward X} {hL : Oriented h hw r S L} {p : Coupling.Law (List Bool)}
    {Q : Rows} {l : X.Pivot k}

theorem pair_even {e f : X.Wire} (D : X.Wire → Bool) (hn : e ≠ f)
    (he : X.insideAt k v = {e,f}) :
    Even (Accounts.marks X.a X.b (fiber k) D v) ↔ D e = D f := by
  change Missing.inner X.a X.b (fiber k) v = {e,f} at he
  rw [Accounts.marks,he,card_filter,sum_insert (by simpa using hn :
    e ∉ ({f} : Finset X.Wire)),sum_singleton]
  cases D e <;> cases D f <;> decide

theorem constant_at (l : X.Pivot k) {D : X.Wire → Bool} (hv : v ∈ fiber k)
    (hh : Even (Accounts.marks X.a X.b (fiber k) D v))
    {e f : X.Wire} (he : e ∈ X.insideAt k v) (hf : f ∈ X.insideAt k v) :
    D e = D f := by
  by_cases hn : e = f
  · rw [hn]
  have hu : X.insideAt k v = {e,f} :=
    (eq_of_subset_of_card_le (insert_subset he (singleton_subset_iff.mpr hf))
      (by rw [l.two _ hv,card_pair hn])).symm
  exact (pair_even D hn hu).mp hh

theorem local_color (l : X.Pivot k) {D : X.Wire → Bool}
    (hoff : ∀ v ∈ fiber k, v ≠ X.a l.e → v ≠ X.a l.d →
      ∀ e ∈ X.insideAt k v, ∀ f ∈ X.insideAt k v, D e = D f)
    (hfirst : ¬Even (Accounts.marks X.a X.b (fiber k) D (X.a l.e))) :
    ∀ i j : Bool, ∀ v ∈ fiber k, Even (Accounts.marks X.a X.b (fiber k)
      (fun e => if D e then i else j) v) ↔ (i = j ∨ (v = X.a l.e ↔ v = X.a l.d)) := by
  have he (v : Fin n) (hs : v ≠ X.a l.e) (ht : v ≠ X.a l.d) :
      Even (Accounts.marks X.a X.b (fiber k) D v) := by
    by_cases hv : v ∈ fiber k
    · obtain ⟨e,f,hn,ha⟩ := card_eq_two.mp (l.two v hv)
      exact (pair_even D hn ha).mpr (hoff v hv hs ht e (by rw [ha];simp) f (by rw [ha];simp))
    have hz : Missing.inner X.a X.b (fiber k) v = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro e hi
      simp only [Missing.inner,Labelled.inc,mem_filter] at hi
      grind
    simp [Accounts.marks,hz]
  have hx := even_total (S:=fiber k) (B:=D) (a:=X.a) (b:=X.b) (fun e => (X.physical e).ne)
  rw [← add_sum_erase _ _ (mem_univ (X.a l.e)),← add_sum_erase _ _
    (mem_erase.mpr ⟨l.ne.symm,mem_univ (X.a l.d)⟩)] at hx
  have h₀ : Even (∑ v ∈ (univ.erase (X.a l.e)).erase (X.a l.d),
      Accounts.marks X.a X.b (fiber k) D v) :=
    even_sum _ (fun v hv => he v (mem_erase.mp (mem_erase.mp hv).2).1 (mem_erase.mp hv).1)
  rw [Nat.even_add,Nat.even_add,iff_true_intro h₀,iff_true] at hx
  intro i j v hv
  have h : Even (Accounts.marks X.a X.b (fiber k) D v) ↔ (v = X.a l.e ↔ v = X.a l.d) := by
    by_cases ha : v = X.a l.e
    · subst v
      simp [hfirst,l.ne]
    by_cases hb : v = X.a l.d
    · subst v
      simp [mt hx.mpr hfirst,l.ne.symm]
    simp [ha,hb,he v ha hb]
  obtain ⟨e,f,hn,hu⟩ := card_eq_two.mp (l.two v hv)
  rw [pair_even _ hn hu,← h,pair_even _ hn hu]
  cases i <;> cases j <;> cases D e <;> cases D f <;> decide

end Poly.Layout.Physical.Remote

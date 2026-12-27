import Poly.TrimExact
import Gap.EarSproutLayout

/-! # Reachability on labelled rows

The search can restrict the vertex set. Each sweep stores a sublist of the
given vertex list, including on malformed inputs. No binary order can
force the creation of an unbounded unary list.
-/
namespace Poly.Layout
open Trim GraphicTSP GraphicTSP.PolyTime Turing.MultiTapeTM ComputableInPolyTime
open Finset

abbrev Query := (Rows × ℕ) × List ℕ
abbrev EQ := encPair (encPair ER encUnary) EL

def step (p : Query) (s : List ℕ) (_ : ℕ) :=
  p.2.filter fun i => s.contains i || i == p.1.2 || s.any fun j => (row p.1.1 j).contains i

def reachIn (p : Query) := p.2.foldl (step p) []
def reach (A : Rows) (i : ℕ) := reachIn ((A,i),List.range A.length)

theorem step_time : ComputableInPolyTime
    (fun p : (Query × List ℕ) × ℕ => step p.1.1 p.1.2 p.2)
    (encPair (encPair EQ EL) encUnary) EL := by
  unfold step EQ EL ER
  fun_prop

theorem reachIn_time : ComputableInPolyTime reachIn EQ EL := by
  refine foldl_bounded (step:=step) id' (snd _ _) (const []) step_time
    (fun x _ s => s.Sublist x.2) (fun _ => List.nil_sublist _)
    (fun _ _ _ _ _ _ => List.filter_sublist) 1 1 ?_
  intro x l s _ h
  have h₁ := Prune.length_encList_le_of_sublist encUnary h
  have h₂ := length_le_encPair_right (encPair ER encUnary) EL x
  simp only [pow_one,one_mul]
  exact h₁.trans (h₂.trans (Nat.le_succ _))

@[fun_prop] theorem reach_time {α : Type} {e : α ↪ List Bool} {A : α → Rows} {i : α → ℕ}
    (ha : ComputableInPolyTime A e ER) (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun x => reach (A x) (i x)) e EL :=
  reachIn_time.comp ((ha.prod hi).prod (range.comp ((length_list EL).comp ha)))

variable {p : Query} {s : List ℕ} {i k : ℕ}

theorem step_mem : i ∈ step p s k ↔ i ∈ p.2 ∧
    ((i ∈ s ∨ i = p.1.2) ∨ ∃ j ∈ s, i ∈ row p.1.1 j) := by simp [step]

theorem fin_sub {a b : List ℕ} : a.toFinset ⊆ b.toFinset ↔ a ⊆ b := by
  simp [Finset.subset_iff,List.subset_def]

theorem closed (hi : i ∈ p.2) (h : i = p.1.2 ∨ ∃ j ∈ reachIn p, i ∈ row p.1.1 j) :
    i ∈ reachIn p := by
  have main (xs s : List ℕ) (hs : s ⊆ p.2)
      (hl : p.2.toFinset.card ≤ s.toFinset.card + xs.length) :
      let t := xs.foldl (step p) s
      i = p.1.2 ∨ (∃ j ∈ t, i ∈ row p.1.1 j) → i ∈ t := by
    induction xs generalizing s with
    | nil =>
      have he : s.toFinset = p.2.toFinset := eq_of_subset_of_card_le
        (fin_sub.mpr hs) (by simpa using hl)
      exact fun _ => List.mem_toFinset.mp (he.symm ▸ List.mem_toFinset.mpr hi)
    | cons v vs ih =>
      have ht : step p s v ⊆ p.2 := List.filter_sublist.subset
      have hsub : s ⊆ step p s v := fun _ hb => step_mem.mpr ⟨hs hb,Or.inl (Or.inl hb)⟩
      by_cases hss : step p s v ⊆ s
      · have eqs : ∀ l : List ℕ, l.foldl (step p) (step p s v) = step p s v := by
          intro l
          induction l with
          | nil => rfl
          | cons u us ih' =>
            have he : step p (step p s v) u = step p s v := by
              apply List.filter_congr
              intro a ha
              apply Bool.eq_iff_iff.mpr
              simp only [Bool.or_eq_true,List.contains_iff_mem,List.any_eq_true]
              exact or_congr (or_congr ⟨@hss a,@hsub a⟩ Iff.rfl)
                ⟨fun ⟨b,hb,e⟩ => ⟨b,hss hb,e⟩,fun ⟨b,hb,e⟩ => ⟨b,hsub hb,e⟩⟩
            rw [List.foldl_cons,he,ih']
        simp only [List.foldl_cons,eqs]
        rintro (he|⟨j,hj,hm⟩)
        · exact step_mem.mpr ⟨hi,Or.inl (Or.inr he)⟩
        exact step_mem.mpr ⟨hi,Or.inr ⟨j,hss hj,hm⟩⟩
      have hlt := card_lt_card (show s.toFinset ⊂ (step p s v).toFinset from
        ⟨fin_sub.mpr hsub,mt fin_sub.mp hss⟩)
      rw [List.length_cons] at hl
      exact ih _ ht (by omega)
  exact main p.2 [] (by simp) (by simpa using List.toFinset_card_le (l:=p.2)) h

theorem sound (P : ℕ → Prop)
    (hi : ∀ a ∈ p.2, a = p.1.2 → P a)
    (hm : ∀ a ∈ p.2, ∀ b, P b → a ∈ row p.1.1 b → P a) :
    ∀ a ∈ reachIn p, P a := by
  have main (ks s : List ℕ) (hs : ∀ a ∈ s, P a) :
      ∀ a ∈ ks.foldl (step p) s, P a := by
    induction ks generalizing s with
    | nil => exact hs
    | cons k ks ih =>
      apply ih
      intro a h
      obtain ⟨ha,(h|h)|⟨b,hb,h⟩⟩ := step_mem.mp h
      · exact hs _ h
      · exact hi a ha h
      exact hm a ha b (hs _ hb) h
  exact main _ _ (by simp)

variable {n : ℕ} {A : Rows} {M : SimpleGraph (Fin n)}

theorem reach_iff (ha : Codes A M) (i j : Fin n) :
    j.val ∈ reach A i.val ↔ M.Reachable i j := by
  constructor
  · intro h
    have hh := sound (p:=((A,i.val),List.range A.length))
      (fun a => ∃ v : Fin n, v.val = a ∧ M.Reachable i v)
      (fun _ _ he => ⟨i,he.symm,SimpleGraph.Reachable.rfl⟩)
      (by
        rintro a ha' _ ⟨v,rfl,hv⟩ hadj
        let w : Fin n := ⟨a,by rw [ha.1] at ha';exact List.mem_range.mp ha'⟩
        exact ⟨w,rfl,hv.trans ((ha.2 v w).mp hadj).reachable⟩) j.val h
    obtain ⟨v,hv,hv'⟩ := hh
    exact (Fin.ext hv : v = j) ▸ hv'
  intro h
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact closed (List.mem_range.mpr (ha.1.symm ▸ i.isLt)) (.inl rfl)
  | @tail a b _ he ih =>
    exact closed (List.mem_range.mpr (ha.1.symm ▸ b.isLt)) (.inr ⟨_,ih,(ha.2 _ _).mpr he⟩)

end Poly.Layout

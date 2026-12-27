import Poly.TrimTime

/-! Alternating signs travel between the two half-edge incidences at
each vertex except the chosen root. Each pass tests a fixed list of
signed directed edges. -/
namespace Poly.Trim
open Gap Gap.Slots Finset

abbrev Arc := (ℕ × ℕ) × Bool
abbrev Source := Rows × ℕ
abbrev Flood := Source × List Arc

def tag (i j : ℕ) (b : Bool) : Arc := ((i,j),b)
def space (n : ℕ) : List Arc := (List.range n).flatMap fun i =>
  (List.range n).flatMap fun j => [tag i j false,tag i j true]

def seed (x : Source) (a : Arc) : Bool :=
  a.1.1 == x.2 && (row x.1 a.1.1).contains a.1.2 && !a.2

def move (x : Source) (a b : Arc) : Bool :=
  (a.1.1 == b.1.2 && a.1.2 == b.1.1 && a.2 == b.2) ||
  (a.1.1 == b.1.1 && b.1.1 != x.2 && a.1.2 != b.1.2 &&
    (row x.1 b.1.1).contains b.1.2 && a.2 != b.2)

def wave (p : Flood) (s : List Arc) (_ : Arc) :=
  p.2.filter fun a => s.contains a || seed p.1 a || s.any fun b => move p.1 b a

def close (p : Flood) := p.2.foldl (wave p) []
def spread (A : Rows) (w : ℕ) := close ((A,w),space A.length)
def pool (A : Rows) (H : List ℕ) (i : ℕ) :=
  H.filter fun w => (spread A w).any fun a => a.1.1 == i

def bump (A : Rows) (H : List ℕ) (i j : ℕ) : ℚ :=
  let p := pool A H i
  if p.isEmpty || !(row A i).contains j then 0 else
    if (spread A (p.headD 0)).contains (tag i j true) then 1/2 else -(1/2)

variable {p : Flood} {s : List Arc} {a b k : Arc}

theorem wave_mem : a ∈ wave p s k ↔ a ∈ p.2 ∧
    ((a ∈ s ∨ seed p.1 a) ∨ ∃ b ∈ s, move p.1 b a) := by simp [wave]

theorem sub_iff {l t : List Arc} : l.toFinset ⊆ t.toFinset ↔ l ⊆ t := by
  simp [Finset.subset_iff,List.subset_def]

theorem close_closed (ha : a ∈ p.2) (h : seed p.1 a ∨ ∃ b ∈ close p, move p.1 b a) :
    a ∈ close p := by
  have main (xs s : List Arc) (hs : s ⊆ p.2)
      (hl : p.2.toFinset.card ≤ s.toFinset.card + xs.length) :
      let t := xs.foldl (wave p) s
      seed p.1 a ∨ (∃ b ∈ t, move p.1 b a) → a ∈ t := by
    induction xs generalizing s with
    | nil =>
      have he : s.toFinset = p.2.toFinset := eq_of_subset_of_card_le
        (sub_iff.mpr hs) (by simpa using hl)
      exact fun _ => List.mem_toFinset.mp (he.symm ▸ List.mem_toFinset.mpr ha)
    | cons v vs ih =>
      have ht : wave p s v ⊆ p.2 := List.filter_sublist.subset
      have hsub : s ⊆ wave p s v := fun _ hb => wave_mem.mpr ⟨hs hb,Or.inl (Or.inl hb)⟩
      by_cases hss : wave p s v ⊆ s
      · have eqs : ∀ l : List Arc, l.foldl (wave p) (wave p s v) = wave p s v := by
          intro l
          induction l with
          | nil => rfl
          | cons u us ih =>
            have he : wave p (wave p s v) u = wave p s v := by
              have hm (a : Arc) : (wave p s v).contains a = s.contains a :=
                Bool.eq_iff_iff.mpr (by simp only [List.contains_iff_mem]; exact ⟨@hss _,@hsub _⟩)
              have hn (a : Arc) : (wave p s v).any (fun b => move p.1 b a) =
                  s.any (fun b => move p.1 b a) := by
                apply Bool.eq_iff_iff.mpr
                simp only [List.any_eq_true]
                exact ⟨fun ⟨b,hb,e⟩ => ⟨b,hss hb,e⟩,fun ⟨b,hb,e⟩ => ⟨b,hsub hb,e⟩⟩
              unfold wave at *
              simp only [hm,hn]
            rw [List.foldl_cons,he,ih]
        simp only [List.foldl_cons,eqs]
        rintro (hseed|⟨b,hb,hm⟩)
        · exact wave_mem.mpr ⟨ha,Or.inl (Or.inr hseed)⟩
        exact wave_mem.mpr ⟨ha,Or.inr ⟨b,hss hb,hm⟩⟩
      have hlt := card_lt_card (show s.toFinset ⊂ (wave p s v).toFinset from
        ⟨sub_iff.mpr hsub,mt sub_iff.mp hss⟩)
      rw [List.length_cons] at hl
      exact ih _ ht (by omega)
  exact main p.2 [] (by simp) (by simpa using List.toFinset_card_le (l:=p.2)) h

theorem close_sound (P : Arc → Prop)
    (hi : ∀ a ∈ p.2, seed p.1 a → P a)
    (hm : ∀ a ∈ p.2, ∀ b, P b → move p.1 b a → P a) :
    ∀ a ∈ close p, P a := by
  have main (ks s : List Arc) (hs : ∀ a ∈ s, P a) :
      ∀ a ∈ ks.foldl (wave p) s, P a := by
    induction ks generalizing s with
    | nil => exact hs
    | cons k ks ih =>
      apply ih
      intro a h
      obtain ⟨ha,(h|h)|⟨b,hb,h⟩⟩ := wave_mem.mp h
      · exact hs a h
      · exact hi a ha h
      exact hm a ha b (hs b hb) h
  exact main _ _ (by simp)

end Poly.Trim

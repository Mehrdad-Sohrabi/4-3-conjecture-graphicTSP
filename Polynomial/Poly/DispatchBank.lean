import Poly.DispatchEngine

/-! # Sparse updates of the requests on hanging components

Use canonical name order. A single update records one edge and one
set of members. There is no enumeration of the possible shores. -/
namespace Poly.Layout.Dispatch
open Trim Gap Gap.Contraction Gap.Links GraphicTSP GraphicTSP.PolyTime
open Turing.MultiTapeTM ComputableInPolyTime Finset

abbrev Patch := List ℕ × Pair
abbrev Bank := List Patch
abbrev EChange := encPair EL EP
abbrev EBank := encList EChange

def canon (d : Record) (s : List ℕ) := (pieces d).filter (fun i => s.contains i)
def fetch (b : Bank) (s : List ℕ) :=
  ((b.filter (fun z => z.1 == s)).headD ([],0,0)).2
def ask (d : Record) (b : Bank) (s : List ℕ) := fetch b (canon d s)

variable {α : Type} {e : α ↪ List Bool} {a : α → Record} {b : α → Bank}
    {s : α → List ℕ}

@[fun_prop] theorem canon_time (ha : ComputableInPolyTime a e ERecord)
    (hs : ComputableInPolyTime s e EL) :
    ComputableInPolyTime (fun t => canon (a t) (s t)) e EL := by
  unfold canon EL
  fun_prop

@[fun_prop] theorem fetch_time (hb : ComputableInPolyTime b e EBank)
    (hs : ComputableInPolyTime s e EL) :
    ComputableInPolyTime (fun t => fetch (b t) (s t)) e EP := by
  have hh : ComputableInPolyTime (fun t => (b t).filter (fun z => z.1 == s t)) e EBank := by
    unfold EBank EChange EL EP
    fun_prop
  exact (listHeadDWithInput hh (const ([],0,0))).snd'

@[fun_prop] theorem ask_time (ha : ComputableInPolyTime a e ERecord)
    (hb : ComputableInPolyTime b e EBank) (hs : ComputableInPolyTime s e EL) :
    ComputableInPolyTime (fun t => ask (a t) (b t) (s t)) e EP :=
  fetch_time hb (canon_time ha hs)

open scoped Classical
attribute [local instance 2500] SetLike.instFintype
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G} {d : Record}
    {s : List ℕ} {b : Bank} {K H D T : Finset C.Piece} {v : Edge C.packing G}

theorem canon_eq (h : Recorded d C) (s : List ℕ) :
    listing d C (partSet d C s) = canon d s := by
  unfold listing canon
  apply List.filter_congr
  intro i hi
  obtain ⟨k,rfl⟩ := (mem_pieces h).mp hi
  simp [partSet,(name_inj h).eq_iff]

theorem listing_inj (h : Recorded d C) : Function.Injective (listing d C) := by
  intro S T he
  rw [← listing_exact h S,he,listing_exact h]

noncomputable def book (d : Record) (C : Cover G) (b : Bank) : Ear.Requests C.Piece (Edge C.packing G) :=
  fun S => divide (fetch b (listing d C S)) d G C (listing d C S)

theorem canon_mem (h : Recorded d C) (x : Fin n) :
    leader d x.val ∈ canon d s ↔ leader d x.val ∈ s := by
  rw [← name_owner h]
  simp [canon,name_mem h]

theorem key_canon (h : Recorded d C) (u : Edge C.packing G) :
    key d (canon d s) (code u) = key d s (code u) := by
  simp only [key,outside,List.contains_iff_mem,code,sorted]
  split <;> simp only [canon_mem h]

theorem boundary_canon (h : Recorded d C) :
    boundary (graphInput G,d) (canon d s) = boundary (graphInput G,d) s := by
  unfold boundary
  apply List.filter_congr
  intro i hi
  obtain ⟨v,rfl⟩ := (in_exterior h).mp hi
  apply Bool.eq_iff_iff.mpr
  rw [hits_iff h,hits_iff h,← canon_eq h,listing_exact h]

theorem book_get (h : Recorded d C) (b : Bank) (s : List ℕ) :
    book d C b (partSet d C s) = divide (ask d b s) d G C s := by
  funext u
  unfold book ask divide side anchor
  dsimp only
  rw [canon_eq h,boundary_canon h,key_canon h]
  have hx : anchor (fetch b (canon d s)) (graphInput G,d) s ∈ boundary (graphInput G,d) s ∨
      anchor (fetch b (canon d s)) (graphInput G,d) s = (0,0) := by
    unfold anchor
    dsimp only
    split
    · exact .inl (List.contains_iff_mem.mp (by assumption))
    cases boundary (graphInput G,d) s <;> simp
  let z := anchor (fetch b (canon d s)) (graphInput G,d) s
  have hz : key d (canon d s) z = key d s z := by
    rcases hx with h₁|h₁
    · obtain ⟨v,hv⟩ := (in_exterior h).mp (List.mem_filter.mp h₁).1
      change code v = z at hv
      rw [← hv,key_canon h]
    change z = _ at h₁
    simp [h₁,key,outside]
  exact congrArg (fun a => key d s (code u) == a) hz

theorem book_valid (h : Recorded d C) (hg : TwoConnected G)
    (hn : 3 ≤ Fintype.card (Fin n)) (ht : ∃ y, y ∉ T) (b : Bank) :
    Ear.Valid C.exterior T (book d C b) := by
  intro S hs hx
  have hu := Ear.host_access (M:=C.packing) (hg.connected hn) ht S hs hx
  unfold book
  rw [← listing_exact h S] at hu
  have hh := proper (fetch b (listing d C S)) h hg hn hu
  rwa [listing_exact h] at hh

theorem book_compatible (h : Recorded d C) (b : Bank) :
    Ear.Layer.Compatible C.mixed (book d C b) := by
  intro S j ha
  rw [← listing_exact h S] at ha
  have hh := respects (fetch b (listing d C S)) h ha
  rw [listing_exact h] at hh
  exact hh

theorem book_store (b : Bank) (H : Finset C.Piece) (w : Pair) :
    book d C ((listing d C H,w)::b) H = divide w d G C (listing d C H) := by
  simp [book,fetch]

theorem book_other (h : Recorded d C) (b : Bank) {S H : Finset C.Piece} (w : Pair)
    (hne : S ≠ H) : book d C ((listing d C H,w)::b) S = book d C b S := by
  simp [book,fetch,(listing_inj h).eq_iff,Ne.symm hne]

theorem book_update (h : Recorded d C) (hg : TwoConnected G)
    (hn : 3 ≤ Fintype.card (Fin n)) (b : Bank) (hs : H ⊆ K)
    (hv : Ear.boundary C.exterior H v) :
    Ear.Updates C.exterior K (book d C b) (book d C ((listing d C H,code v)::b)) := by
  intro S
  by_cases he : S = H
  · subst S
    obtain ⟨i,hi,j,hj,_⟩ := hv
    exact .inr ⟨hs,book_valid h hg hn ⟨j,hj⟩ _ _ Subset.rfl ⟨i,hi⟩⟩
  exact .inl (book_other h b _ he).symm

end Poly.Layout.Dispatch

import Poly.RemoteRunPort

/-! # Resolving the pivot orientation chosen by the machine -/
namespace Poly.Layout.Physical.Remote
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime Finset Gap Gap.Ear Gap.Contraction
open Poly.Layout Dispatch Trim Poly.Layout.Physical Gap.Ear.Wiring Gap.Missing Gap.Accounts
open Turing.MultiTapeTM ComputableInPolyTime
open scoped Classical

variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G}
    {X : Wiring C.packing G} {d : Record} {w : Solution} {r k : C.Piece}
    {v : Fin n} {S : List ℕ} {T : Rows} {P : Fin n → Finset X.Wire}
    {L : ∀ k, Option (X.Pivot k)}

structure Located (h : Recorded d C) (hw : Written d C X w) (r : C.Piece)
    {k : C.Piece} (l : X.Pivot k) : Prop where
  left : port d (dropTable (job d C r) w) (name d C k) = (X.a l.e).val
  right : otherPort d (dropTable (job d C r) w) (name d C k) = (X.a l.d).val
  first : slot (dropTable (job d C r) w) (X.a l.e).val = ((encoding h hw).idx l.e).val
  last : slot (dropTable (job d C r) w) (X.a l.d).val = ((encoding h hw).idx l.d).val

structure Oriented (h : Recorded d C) (hw : Written d C X w) (r : C.Piece)
    (S : List ℕ) (L : ∀ k, Option (X.Pivot k)) : Prop where
  marked : ∀ k, name d C k ∈ S ↔ (L k).isSome
  located : ∀ {k} {l : X.Pivot k}, L k = some l → Located h hw r l

theorem locate (h : Recorded d C) (hw : Written d C X w) (ho : X.Down k)
    (l : X.Pivot k) :
    ∃ l : X.Pivot k, Located h hw r l := by
  let R := dropTable (job d C r) w
  let t := name d C k
  obtain ⟨l,hl⟩ : ∃ a : X.Pivot k, port d R t = (X.a a.e).val := by
    have ht := site_exact (r:=r) h hw ho l
    have hh := head_witness 0 ⟨_,(ht _).mpr (.inl rfl)⟩
    rcases (ht _).mp hh with he|hd
    · exact ⟨l,he⟩
    exact ⟨flip l,hd⟩
  refine ⟨l,hl,?_,slot_eq h hw ho l _ l.first,slot_eq h hw ho l _ l.last⟩
  have ht := site_exact (r:=r) h hw ho l
  have hn : (X.a l.d).val ≠ port d R t := hl.symm ▸ Fin.val_injective.ne l.ne.symm
  have hh : otherPort d R t ∈ (sites d R t).filter (fun u => u != port d R t) :=
    head_witness 0 ⟨_,List.mem_filter.mpr ⟨(ht _).mpr (.inr rfl),bne_iff_ne.mpr hn⟩⟩
  obtain ⟨ha,hb⟩ := List.mem_filter.mp hh
  exact ((ht _).mp ha).resolve_left (fun he => bne_iff_ne.mp hb (he.trans hl.symm))

theorem orientation (h : Recorded d C) (hw : Written d C X w) (ho : Downward X)
    (hp : ∀ k, name d C k ∈ S → Nonempty (X.Pivot k)) :
    ∃ L, Oriented h hw r S L := by
  have aux (k : C.Piece) : ∃ a : Option (X.Pivot k), (name d C k ∈ S ↔ a.isSome) ∧
      ∀ l, a = some l → Located h hw r l := by
    by_cases hk : name d C k ∈ S
    · obtain ⟨l⟩ := hp k hk
      obtain ⟨a,ha⟩ := locate (r:=r) h hw (ho k) l
      exact ⟨some a,by simp [hk],fun _ he => (Option.some.inj he) ▸ ha⟩
    exact ⟨none,by simp [hk],by simp⟩
  choose L hL using aux
  exact ⟨L,fun k => (hL k).1,fun {k l} => (hL k).2 l⟩

end Poly.Layout.Physical.Remote

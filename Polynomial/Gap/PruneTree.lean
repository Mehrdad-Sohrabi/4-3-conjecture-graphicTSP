import Gap.LinksPruned
import Gap.QuotientCharge

/-! # Pruning with prescribed members

Take the union of all root paths to mandatory vertices. This gives a
canonical realization of repeated deletion of nonmandatory leaves.
-/
namespace Gap.Links.Tree
open Finset
open scoped Classical
noncomputable section

variable {V : Type} (B : Tree V) (D : V → Prop)

def Kept (v : V) : Prop := v = B.root ∨ ∃ w, D w ∧ B.Below v w
abbrev KeptV := {v // B.Kept D v}

lemma keep (v : V) (hv : D v) : B.Kept D v := .inr ⟨v,hv,B.refl v⟩

lemma keep_parent (v : V) (hv : B.Kept D v) : B.Kept D (B.parent v) := by
  rcases hv with rfl|⟨w,hw,h⟩
  · exact .inl B.fixed
  exact .inr ⟨w,hw,(B.parent_step v).trans h⟩

def pruned : Tree (B.KeptV D) where
  parent v := ⟨B.parent v.val,B.keep_parent D v.val v.property⟩
  root := ⟨B.root,.inl rfl⟩
  depth v := B.depth v.val
  fixed := Subtype.ext B.fixed
  down v hv := B.down v.val (fun h => hv (Subtype.ext h))

lemma proj_iter (v : B.KeptV D) (n : ℕ) :
    ((B.pruned D).parent^[n] v).val = B.parent^[n] v.val := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact congrArg B.parent ih

lemma below_iff (v w : B.KeptV D) :
    (B.pruned D).Below v w ↔ B.Below v.val w.val := by
  constructor
  · rintro ⟨n,hn⟩
    exact ⟨n,(B.proj_iter D w n).symm.trans (congrArg Subtype.val hn)⟩
  rintro ⟨n,hn⟩
  exact ⟨n,Subtype.ext ((B.proj_iter D w n).trans hn)⟩

lemma kept_leaf (v : B.KeptV D) (hv : v ≠ (B.pruned D).root)
    (hn : ¬(B.pruned D).hasChild v) : D v.val := by
  obtain ⟨w,hw,hh⟩ := v.property.resolve_left (fun h => hv (Subtype.ext h))
  by_contra h
  let z : B.KeptV D := ⟨w,B.keep D w hw⟩
  have hz := (B.below_iff D v z).mpr hh
  obtain ⟨u,hu,hp,_⟩ := hz.branch (fun eq => h (eq ▸ (show D z.val from hw)))
  exact hn ⟨u,hu,hp⟩

lemma nontrivial {v : V} (hv : D v) (hn : v ≠ B.root) : Nontrivial (B.KeptV D) :=
  ⟨⟨⟨v,B.keep D v hv⟩,(B.pruned D).root,fun h => hn (congrArg Subtype.val h)⟩⟩

end
end Gap.Links.Tree

import Poly.OuterSplit
import Poly.OuterEncoding

/-! # The split graph as a labelled incidence graph -/
namespace Poly.Outer
open GraphicTSP Finset Gap.Missing
variable {V E : Type} {a b : E → V} {G : MGraph} {R : Table}

structure Requests (d : Encoding a b G) (R : Table) (P : V → Finset E) : Prop where
  mem : ∀ v j, j ∈ R.getD (d.name v) [] ↔ ∃ e ∈ P v, (d.idx e).val = j

variable {d : Encoding a b G} {P : V → Finset E}

theorem label_inj {v w : ℕ} {s t : Bool} (he : label v s = label w t) : v = w ∧ s = t := by
  cases s <;> cases t <;> simp [label] at * <;> omega

def extended (k : V ↪ ℕ) : (V × Bool) ↪ ℕ where
  toFun v := label (k v.1) v.2
  inj' _ _ h := Prod.ext (k.injective (label_inj h).1) (label_inj h).2

theorem split_nodup (hd : G.verts.Nodup) (R : Table) : (split (G,R)).verts.Nodup := by
  have hh (s) : (G.verts.map fun v => label v s).Nodup :=
    hd.map (fun _ _ he => (label_inj he).1)
  refine List.nodup_append.mpr ⟨hh _,hh _,?_⟩
  intro j hj k hk he
  subst k
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp hj
  obtain ⟨w,_,he⟩ := List.mem_map.mp hk
  exact Bool.noConfusion (label_inj he).2

theorem split_vertices (d : Encoding a b G) (R : Table) (i : ℕ) :
    i ∈ (split (G,R)).verts ↔ ∃ u, extended d.name u = i := by
  simp only [split,List.mem_append,List.mem_map,d.vertices]
  constructor
  · rintro (⟨x,⟨v,rfl⟩,rfl⟩|⟨x,⟨v,rfl⟩,rfl⟩)
    · exact ⟨(v,false),rfl⟩
    exact ⟨(v,true),rfl⟩
  rintro ⟨⟨v,_|_⟩,rfl⟩
  · exact Or.inl ⟨_,⟨v,rfl⟩,rfl⟩
  exact Or.inr ⟨_,⟨v,rfl⟩,rfl⟩

namespace Requests
variable (h : Requests d R P)
include h

theorem active (v : V) : d.name v ∈ sites G R ↔ (P v).Nonempty := by
  simp only [sites,List.mem_filter,d.vertex,true_and,Bool.not_eq_true']
  constructor
  · intro hn
    obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil _ (show R.getD (d.name v) [] ≠ []
      from fun he => by rw [he] at hn; contradiction)
    obtain ⟨e,he,_⟩ := (h.mem v _).mp hi
    exact ⟨e,he⟩
  rintro ⟨e,he⟩
  have hi := (h.mem v _).mpr ⟨e,he,rfl⟩
  exact List.isEmpty_eq_false_iff.mpr (List.ne_nil_of_mem hi)

theorem pin_eq [DecidableEq E] (v : V) (e : E) :
    move R (d.name v) (d.idx e).val = extended d.name (pin P v e) := by
  have hi : (R.getD (d.name v) []).contains (d.idx e).val = decide (e ∈ P v) := by
    rw [Bool.eq_iff_iff,List.contains_iff_mem,h.mem,decide_eq_true_eq]
    constructor
    · rintro ⟨k,hk,he⟩
      exact (d.idx.injective (Fin.ext he)) ▸ hk
    exact fun hh => ⟨e,hh,rfl⟩
  rw [move,hi]
  rfl

def slot : Label P → (split (G,R)).Edge
  | .inl e => ⟨(d.idx e).val,(d.idx e).isLt.trans_le
      ((Nat.le_add_right _ _).trans (shape G R).ge)⟩
  | .inr u => ⟨G.edges.length + (sites G R).idxOf (d.name u.val),
      (Nat.add_lt_add_left (List.idxOf_lt_length_of_mem ((h.active u.val).mpr u.property)) _).trans_eq
        (shape G R).symm⟩

theorem slot_inj : Function.Injective h.slot := by
  rintro (e|u) (f|v) he
  · have hh := congrArg Fin.val he
    exact congrArg Sum.inl (d.idx.injective (Fin.ext hh))
  · have hh : (d.idx e).val = G.edges.length + (sites G R).idxOf (d.name v.val) :=
      congrArg Fin.val he
    omega
  · have hh : G.edges.length + (sites G R).idxOf (d.name u.val) = (d.idx f).val :=
      congrArg Fin.val he
    omega
  have hh : G.edges.length + (sites G R).idxOf (d.name u.val) =
      G.edges.length + (sites G R).idxOf (d.name v.val) := congrArg Fin.val he
  have hu := List.idxOf_lt_length_of_mem ((h.active u.val).mpr u.property)
  have hv := List.idxOf_lt_length_of_mem ((h.active v.val).mpr v.property)
  apply congrArg Sum.inr
  apply Subtype.ext
  apply d.name.injective
  have ht := congrArg (fun i => (sites G R).getD i 0) (Nat.add_left_cancel hh)
  simpa only [List.getD_eq_getElem _ _ hu,List.getD_eq_getElem _ _ hv,
    List.getElem_idxOf hu,List.getElem_idxOf hv] using ht

theorem slot_surj : Function.Surjective h.slot := by
  intro i
  by_cases hi : i.val < G.edges.length
  · refine ⟨.inl (d.idx.symm ⟨i.val,hi⟩),Fin.ext ?_⟩
    change (d.idx (d.idx.symm _)).val = _
    rw [Equiv.apply_symm_apply]
  have hj := i.isLt.trans_eq (shape G R)
  have hk : i.val - G.edges.length < (sites G R).length := by omega
  have hm := List.getElem_mem hk
  have hx := (List.mem_filter.mp hm).1
  obtain ⟨v,hv⟩ := (d.vertices _).mp hx
  have hw := (h.active v).mp (hv.symm ▸ hm)
  refine ⟨.inr ⟨v,hw⟩,Fin.ext ?_⟩
  change G.edges.length + (sites G R).idxOf (d.name v) = i.val
  have hd : (sites G R).Nodup := d.nodup.filter _
  rw [hv,hd.idxOf_getElem _ hk]
  omega

noncomputable def positions := Equiv.ofBijective h.slot ⟨h.slot_inj,h.slot_surj⟩

end Requests
end Poly.Outer

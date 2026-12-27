import Poly.Blocks

/-! # Viewing one block as a simple graph on its actual vertices -/
namespace Poly.Block
open GraphicTSP Finset
noncomputable section
variable {n : ℕ} {G : SimpleGraph (Fin n)} {b : Entry} {r : ℕ} {bs : Entries}

abbrev Verts (b : Entry) := ↥b.2.1.toFinset
abbrev Indices (b : Entry) := ↥b.2.2.toFinset

structure Chart (G : SimpleGraph (Fin n)) (b : Entry) : Prop where
  nodup : b.2.1.Nodup
  listed : b.2.2.Nodup
  size : 2 ≤ b.2.1.length
  vertices : b.2.1 ⊆ (ofSimpleGraph G).verts
  ok : ∀ i ∈ b.2.2, i < (ofSimpleGraph G).edges.length ∧
      ((ofSimpleGraph G).endsN i).1 ∈ b.2.1 ∧ ((ofSimpleGraph G).endsN i).2 ∈ b.2.1

theorem chart (hb : BlocksOK (ofSimpleGraph G) r bs) (hm : b ∈ bs) : Chart G b := by
  obtain ⟨_,hv,hs,hn,he,_⟩ := hb.1 b hm
  exact ⟨hv,(List.nodup_flatMap.mp (hb.2.1.nodup_iff.mpr List.nodup_range)).1 b hm,hn,hs,he⟩

namespace Chart
variable (L : Chart G b)

def edge (e : Indices b) : (ofSimpleGraph G).Edge :=
  ⟨e.val,(L.ok e.val (List.mem_toFinset.mp e.property)).1⟩

theorem inj : Function.Injective L.edge :=
  fun _ _ h => Subtype.ext (congrArg Fin.val h)

def src (e : Indices b) : Verts b :=
  ⟨((ofSimpleGraph G).endsN e.val).1,List.mem_toFinset.mpr (L.ok _ (List.mem_toFinset.mp e.property)).2.1⟩
def dst (e : Indices b) : Verts b :=
  ⟨((ofSimpleGraph G).endsN e.val).2,List.mem_toFinset.mpr (L.ok _ (List.mem_toFinset.mp e.property)).2.2⟩

theorem ends (e : Indices b) :
    (ofSimpleGraph G).ends (L.edge e) = ((L.src e).val,(L.dst e).val) := by
  have ht := MGraph.endsN_eq (H:=ofSimpleGraph G) (L.edge e).isLt
  exact ht.symm

def host : SimpleGraph (Verts b) where
  Adj u v := ∃ e : Indices b, (L.src e = u ∧ L.dst e = v) ∨ (L.src e = v ∧ L.dst e = u)
  symm := ⟨fun _ _ ⟨e,h⟩ => ⟨e,h.symm⟩⟩
  loopless := by
    constructor
    intro i hi
    obtain ⟨e,h⟩ := hi
    have hh := (wf_ofSimpleGraph G).fst_ne_snd (L.edge e)
    rw [L.ends] at hh
    exact hh (congrArg Subtype.val (show L.src e = L.dst e by grind))

def names : Edges L.host (Indices b) where
  a := L.src
  b := L.dst
  valid e := ⟨e,Or.inl ⟨rfl,rfl⟩⟩
  full _ _ h := h
  unique e f h := by
    apply L.inj
    apply (labels G).unique
    simp only [labels,leftEnd,rightEnd,Fin.ext_iff,L.ends]
    rcases h with ⟨h,k⟩|⟨h,k⟩
    · exact Or.inl ⟨congrArg Subtype.val h,congrArg Subtype.val k⟩
    exact Or.inr ⟨congrArg Subtype.val h,congrArg Subtype.val k⟩

theorem order (L : Chart G b) : Fintype.card (Verts b) = b.2.1.length := by
  rw [Fintype.card_coe,List.toFinset_card_of_nodup L.nodup]

end Chart
end
end Poly.Block

import Poly.CoupleCost
import Poly.CoupleGraph

/-!
# Physical graph representation

The abstract component invariant is exactly the class count in the
implementation by vertex labels and edge arrays, even for isolated
vertices and parallel edge labels.
-/

namespace Poly.Coupling.Physical
open GraphicTSP GraphicTSP.MGraph Finset

variable {V E : Type} {M : Multi V E} {G : MGraph} {F : List Bool}

structure Record (G : MGraph) (F : List Bool) (M : Multi V E) where
  verts : V ≃ {v // v ∈ G.verts.toFinset}
  edges : E ≃ {e // G.bits F e = true}
  ends : ∀ i, G.ends (edges i).val = ((verts (M.a i)).val,(verts (M.b i)).val)

namespace Record

variable (r : Record G F M)

include r in
theorem size_eq [Fintype E] : G.size (G.ind (G.bits F)) = Fintype.card E := by
  rw [Fintype.card_congr r.edges,Fintype.card_subtype]
  simp [size,ind]

def name (i : V) := (r.verts i).val

theorem inj : Function.Injective r.name := fun _ _ h => r.verts.injective (Subtype.ext h)

theorem mem (i : V) : r.name i ∈ G.verts := List.mem_toFinset.mp (r.verts i).property

theorem degree_eq [DecidableEq V] [Fintype E] (hG : G.WF) (i : V) :
    G.degOf (G.ind (G.bits F)) (r.name i) = M.degree i := by
  let f (e : G.Edge) := if G.Incident e (r.name i) then 1 else 0
  have hf : G.degOf (G.ind (G.bits F)) (r.name i) =
      ∑ e : {e // G.bits F e = true}, f e.val := by
    rw [← Finset.sum_subtype (univ.filter (fun e => G.bits F e = true)) (by simp) f]
    rw [Finset.sum_filter]
    refine sum_congr rfl ?_
    intro e _
    unfold ind f
    split_ifs <;> rfl
  rw [hf,Multi.degree]
  symm
  refine Fintype.sum_equiv r.edges _ _ ?_
  intro e
  have hh := hG.fst_ne_snd (r.edges e).val
  rw [r.ends] at hh
  have hne : M.a e ≠ M.b e := fun h => hh (congrArg r.name h)
  simp only [f,Incident,r.ends]
  change _ = if r.name (M.a e) = r.name i ∨ r.name (M.b e) = r.name i then 1 else 0
  simp only [r.inj.eq_iff]
  split_ifs <;> grind

theorem to_class {i j : V} (h : M.step i j) :
    G.classOf (G.bits F) (r.name i) = G.classOf (G.bits F) (r.name j) := by
  obtain ⟨e,rfl,rfl⟩ := h
  apply (classOf_eq_classOf_iff (r.mem _)).mpr
  exact Relation.EqvGen.rel _ _ ⟨(r.edges e).val,(r.edges e).property,r.ends e⟩

theorem of_class (i j : V) (h :
    G.classOf (G.bits F) (r.name i) = G.classOf (G.bits F) (r.name j)) :
    Quot.mk M.step i = Quot.mk M.step j := by
  let P (k : ℕ) := ∀ v, r.name v = k → Quot.mk M.step i = Quot.mk M.step v
  have he (v : V) : P (r.name v) ↔ Quot.mk M.step i = Quot.mk M.step v := by
    refine ⟨fun h => h v rfl,fun h u hu => ?_⟩
    rwa [r.inj hu]
  have hl := (classOf_eq_classOf_iff (r.mem _)).mp h
  apply (he j).mp
  refine (hl.iff_of_forall (P:=P) ?_).mp ((he i).mpr rfl)
  intro e he'
  obtain ⟨u,hu⟩ := r.edges.surjective ⟨e,he'⟩
  have hu' : (r.edges u).val = e := congrArg Subtype.val hu
  rw [← hu',r.ends]
  change P (r.name (M.a u)) ↔ P (r.name (M.b u))
  rw [he,he,Quot.sound (show M.step (M.a u) (M.b u) from ⟨u,rfl,rfl⟩)]

noncomputable def classes (r : Record G F M) : Quot M.step ≃
    ↥(G.verts.toFinset.image (G.classOf (G.bits F))) := by
  let f (i : V) : ↥(G.verts.toFinset.image (G.classOf (G.bits F))) :=
    ⟨_,mem_image_of_mem _ (r.verts i).property⟩
  let u : Quot M.step → ↥(G.verts.toFinset.image (G.classOf (G.bits F))) :=
    Quot.lift f (fun _ _ h => Subtype.ext (r.to_class h))
  refine Equiv.ofBijective u ⟨?_,?_⟩
  · intro i j
    induction i using Quot.ind with
    | _ i =>
      induction j using Quot.ind with
      | _ j => exact fun h => r.of_class i j (congrArg Subtype.val h)
  rintro ⟨a,ha⟩
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
  obtain ⟨v,hv⟩ := r.verts.surjective ⟨i,hi⟩
  refine ⟨Quot.mk M.step v,Subtype.ext ?_⟩
  exact congrArg (G.classOf (G.bits F)) (congrArg Subtype.val hv)

include r in
theorem count_eq : G.numClasses (G.bits F) = M.count := by
  rw [Multi.count,Nat.card_congr r.classes,Nat.card_eq_fintype_card,Fintype.card_coe]
  rfl

end Record
end Poly.Coupling.Physical

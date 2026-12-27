import Poly.LocalGraph

/-! # Embedding a matrix tour of a block in the original edge array -/
namespace Poly.Block.Chart
open GraphicTSP Finset
variable {n : ℕ} {G : SimpleGraph (Fin n)} {b : Entry} (L : Chart G b)
variable {t : Verts b → Verts b → ℕ}

noncomputable def embed (t : Verts b → Verts b → ℕ) (d : (ofSimpleGraph G).Edge) :=
  if h : d.val ∈ b.2.2.toFinset then L.names.mult t ⟨d.val,h⟩ else 0

theorem read (t : Verts b → Verts b → ℕ) (e : Indices b) :
    L.embed t (L.edge e) = L.names.mult t e := by
  simp [embed,edge,e.property]

theorem back {e : (ofSimpleGraph G).Edge} (h : 0 < L.embed t e) :
    ∃ d : Indices b, L.edge d = e := by
  unfold embed at h
  split at h
  · rename_i hd
    exact ⟨⟨e.val,hd⟩,rfl⟩
  omega

theorem sum_embed (t : Verts b → Verts b → ℕ)
    (f : (ofSimpleGraph G).Edge → ℕ → ℕ) (hf : ∀ i, f i 0 = 0) :
    ∑ e, f e (L.embed t e) = ∑ d, f (L.edge d) (L.names.mult t d) := by
  trans ∑ e ∈ univ.image L.edge, f e (L.embed t e)
  · symm
    refine sum_subset (subset_univ _) (fun e _ h => ?_)
    have he : L.embed t e = 0 := by
      by_contra! hn
      obtain ⟨d,rfl⟩ := L.back (Nat.pos_of_ne_zero hn)
      exact h (mem_image.mpr ⟨d,mem_univ _,rfl⟩)
    rw [he,hf]
  rw [sum_image L.inj.injOn]
  simp_rw [L.read]

theorem embed_size (ht : Gap.Tour L.host t) :
    ((ofSimpleGraph G).size (L.embed t) : ℝ) = Gap.length t := by
  have h := L.sum_embed t (fun _ a => a) (fun _ => rfl)
  rw [MGraph.size,h]
  exact L.names.size ht

theorem embed_odd (ht : Gap.Tour L.host t) :
    (ofSimpleGraph G).IsConnOdd (L.embed t) b.2.1 [] := by
  refine ⟨?_,?_,?_⟩
  · intro e he
    obtain ⟨d,rfl⟩ := L.back he
    rw [L.ends]
    exact ⟨List.mem_toFinset.mp (L.src d).property,List.mem_toFinset.mp (L.dst d).property⟩
  · intro i hi j hj
    let S := fun d => 0 < L.embed t d
    let R := fun u v : Verts b => (ofSimpleGraph G).Linked S u.val v.val
    have hr : Equivalence R := ⟨fun i => MGraph.Linked.refl S i.val,
      fun h => MGraph.Linked.symm h, fun h k => MGraph.Linked.trans h k⟩
    refine L.names.connected ht hr ?_ ⟨i,List.mem_toFinset.mpr hi⟩ ⟨j,List.mem_toFinset.mpr hj⟩
    intro e he
    have hd : S (L.edge e) := by unfold S; rwa [L.read]
    have hy := MGraph.linked_ends hd
    rw [L.ends] at hy
    exact hy
  · intro v hv
    let i : Verts b := ⟨v,List.mem_toFinset.mpr hv⟩
    have h : (ofSimpleGraph G).degOf (L.embed t) v = Gap.deg t i := by
      rw [MGraph.degOf,← L.names.degree ht i]
      rw [L.sum_embed t (fun e m => if (ofSimpleGraph G).Incident e v then m else 0)
        (fun _ => by simp)]
      refine sum_congr rfl fun e _ => ?_
      apply if_congr _ rfl rfl
      rw [MGraph.incident_iff,L.ends,Subtype.ext_iff,Subtype.ext_iff]
      rfl
    rw [h,Nat.even_iff.mp (ht.even i)]
    simp

end Poly.Block.Chart

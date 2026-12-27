import Poly.MatchOddCut
import GraphicTSP.Found.Matching.Edmonds.Correct

/-! # Connecting labelled multigraphs and the certified blossom algorithm -/
namespace Poly.Matching.Graph
open GraphicTSP GraphicTSP.Matching Finset
variable {G : MGraph} (hG : G.WF)

abbrev Vertex (G : MGraph) := ↥G.verts.toFinset

def vertices (G : MGraph) : List (Vertex G) :=
  G.verts.attach.map fun v => ⟨v.val,List.mem_toFinset.mpr v.property⟩

theorem vertices_size (G : MGraph) : (vertices G).length = G.verts.length := by
  simp [vertices]

theorem vertices_cover (v : Vertex G) : v ∈ vertices G :=
  List.mem_map.mpr ⟨⟨v.val,List.mem_toFinset.mp v.property⟩,List.mem_attach _ _,rfl⟩

def left (hG : G.WF) (e : G.Edge) : Vertex G :=
  ⟨(G.ends e).1,List.mem_toFinset.mpr (hG.fst_mem e)⟩

def right (hG : G.WF) (e : G.Edge) : Vertex G :=
  ⟨(G.ends e).2,List.mem_toFinset.mpr (hG.snd_mem e)⟩

def H (hG : G.WF) := Cuts.system (left hG) (right hG)

def rowOf (G : MGraph) (S : List ℕ) : Finset G.Edge := univ.filter (Crosses G S)

def inverse (G : MGraph) (S : List ℕ) : Finset (Vertex G) :=
  univ.filter fun v => v.val ∈ S

theorem inverse_card {S : List ℕ} (hS : IsOddSet G S) :
    (inverse G S).card = S.length := by
  have he : (inverse G S).image Subtype.val = S.toFinset := by
    ext u
    constructor
    · intro h
      obtain ⟨v,hv,rfl⟩ := mem_image.mp h
      exact List.mem_toFinset.mpr (mem_filter.mp hv).2
    intro hu
    have h := List.mem_toFinset.mp hu
    exact mem_image.mpr ⟨⟨u,List.mem_toFinset.mpr (hS.2.1 u h)⟩,mem_filter.mpr
      ⟨mem_univ _,h⟩,rfl⟩
  rw [← card_image_of_injective _ Subtype.val_injective,he,List.toFinset_card_of_nodup hS.1]

include hG

theorem inverse_row (S : List ℕ) : rowOf G S = Cuts.edges (left hG) (right hG) (inverse G S) := by
  ext e
  simp [rowOf,Cuts.edges,left,right,Crosses,inverse]

theorem singleton_star {v : ℕ} (hv : v ∈ G.verts) : (H hG).star (rowOf G [v]) := by
  refine ⟨⟨v,List.mem_toFinset.mpr hv⟩,?_⟩
  ext e
  simp [rowOf,crosses_singleton hG.fst_ne_snd,MGraph.Incident,left,right,Subtype.ext_iff]

theorem star_degree_aux (M : Finset G.Edge) (v : Vertex G) (F : G.Edge → Prop)
    (hh : ∀ e, F e ↔ e ∈ M) :
    hits M (univ.filter fun e => left hG e = v ∨ right hG e = v) =
      degIn G F v.val := by
  classical
  unfold degIn hits
  congr 1
  ext e
  rw [mem_inter,mem_filter,mem_filter]
  simp [left,right,Subtype.ext_iff,MGraph.Incident,and_comm,hh]

theorem star_degree (M : Finset G.Edge) (v : Vertex G) :
    hits M (univ.filter fun e => left hG e = v ∨ right hG e = v) =
      degIn G (· ∈ M) v.val :=
  star_degree_aux hG M v _ (fun _ => Iff.rfl)

theorem perfect_iff (M : Finset G.Edge) :
    Perfect (H hG) M ↔ IsPerfectMatching G (· ∈ M) := by
  constructor
  · intro h v hv
    rw [← star_degree hG M ⟨v,List.mem_toFinset.mpr hv⟩]
    exact h.star _ ⟨_,rfl⟩
  intro h
  constructor
  · rintro C ⟨v,rfl⟩
    rw [star_degree]
    exact h _ (List.mem_toFinset.mp v.property)
  rintro C ⟨S,hs,rfl⟩
  let T := S.image Subtype.val
  have ht : IsOddSet G T.toList := by
    refine ⟨T.nodup_toList,?_,?_⟩
    · intro v hv
      obtain ⟨x,_,rfl⟩ := mem_image.mp (mem_toList.mp hv)
      exact List.mem_toFinset.mp x.property
    simpa [T,card_image_of_injective _ Subtype.val_injective] using hs
  classical
  have haux (F : G.Edge → Prop) (h₁ : IsPerfectMatching G F)
      (hh : ∀ e, F e ↔ e ∈ M) : 1 ≤ hits M (Cuts.edges (left hG) (right hG) S) := by
    have hc := odd_card_crosses_of_isPerfectMatching hG h₁ ht
    have he : hits M (Cuts.edges (left hG) (right hG) S) =
        (univ.filter fun e => F e ∧ Crosses G T.toList e).card := by
      unfold hits
      congr 1
      ext e
      have hv (v : Vertex G) : v.val ∈ T ↔ v ∈ S :=
        by simp [T]
      have h₁ := hv (left hG e)
      have h₂ := hv (right hG e)
      simp only [left,right] at h₁ h₂
      rw [mem_inter,Cuts.edges,mem_filter,mem_filter]
      simp [left,right,Crosses,h₁,h₂,and_comm,hh]
    rw [he]
    exact hc.pos
  exact haux _ h (fun _ => Iff.rfl)

theorem even_card (hpm : ∃ M, IsPerfectMatching G M) : Even (Fintype.card (Vertex G)) := by
  classical
  obtain ⟨M,h⟩ := hpm
  have hs := sum_degIn_verts hG M
  rw [sum_congr rfl (fun v hv => h v (List.mem_toFinset.mp hv)),sum_const,smul_eq_mul,mul_one] at hs
  rw [Fintype.card_coe,hs]
  exact even_two_mul _

end Poly.Matching.Graph

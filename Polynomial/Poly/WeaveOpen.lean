import Poly.WeaveExit

namespace Poly.Weave
open Poly.Block Poly.Block.Matrix Poly.Repair Poly.Trim Poly.Layout GraphicTSP GraphicTSP.Input
open GraphicTSP.Search GraphicTSP.PolyTime Turing.MultiTapeTM ComputableInPolyTime
open Gap Finset
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {t A : Rows} {s : List ℕ} {p : Common}
  {S : Finset (Fin n)} {base : Fin n} {h : Fin n → ℕ}
open Poly.Coupling.Physical Gap.Labelled
variable {H : MGraph} {x : List ℕ} {σ : Type} {T : σ → ℕ → ℕ} {w : Witness σ}
variable {d : Border}

theorem IsEscape (hd : Exits G S h d) (hn : d ≠ []) :
    ∃ i ∈ S, ∃ j ∉ S, 0 < tourMatrix n (put n (wires n d) (ones d)) i j ∧ h j < h i := by
  obtain ⟨e,he⟩ := List.length_pos_iff_exists_mem.mp (List.length_pos_iff.mpr hn)
  obtain ⟨i,hi,j,hj,rfl,_,hl⟩ := hd _ he
  obtain ⟨a,ha⟩ := List.mem_iff_get.mp he
  let z := hd.realize
  have hx : z.a a = i := Fin.ext (congrArg Prod.fst ha)
  have hy : z.b a = j := Fin.ext (congrArg Prod.snd ha)
  refine ⟨i,hi,j,hj,?_,hl⟩
  rw [z.written,← hx,← hy]
  exact matrix_uses _ _ _ a (Nat.zero_lt_one.trans_eq (ones_eq (n:=n) (d:=d) a).symm)

theorem augmented (z : Inside G S H) (hw : Accept H T w) (hd : Exits G S h d)
    (hr : base ∈ S ∨ d ≠ [])
    (hp : ∀ i : Fin n, Even ((if i ∈ S then T w.1 i.val else 0) +
      exitsAt d i.val + load n p H.verts i)) :
    Feasible G base h S (load n p H.verts) (tourMatrix n (extend n H w.2 d)) := by
  constructor
  · intro i j
    rw [extended,extended,z.written,hd.realize.written]
    exact congrArg₂ (· + ·) (matrix_symm _ _ _ i j) (matrix_symm _ _ _ i j)
  · intro i j hij
    rw [extended,z.constrained i j hij,hd.realize.constrained i j hij,zero_add]
  · intro i
    have he : deg (tourMatrix n (extend n H w.2 d)) i =
        deg (tourMatrix n (put n H w.2)) i + exitsAt d i.val := by
      rw [← exits_eq,← hd.realize.write_degree]
      simp only [deg,extended,sum_add_distrib]
    rw [he]
    have hh := hp i
    by_cases hi : i ∈ S
    · rw [ite_eq_left hi,Nat.even_iff] at hh
      have hg := hw.2.1 i.val (mem_elems.mp (z.sites.symm ▸ hi))
      rw [z.write_degree,Nat.even_iff]
      omega
    rw [ite_eq_right hi] at hh
    rwa [z.outside i hi]
  intro U hu hne hno
  by_cases he : U = S
  · subst U
    obtain ⟨i,hi,j,hj,hp',hl⟩ := IsEscape hd (hr.resolve_left hno)
    exact ⟨i,hi,j,hj,by rw [extended];exact Nat.add_pos_right _ hp',.inr hl⟩
  obtain ⟨i,hi,j,hj,hp',hs⟩ := z.connected hw.1 hu hne he
  exact ⟨i,hi,j,hj,by rw [extended];exact Nat.add_pos_left hp' _,.inl hs⟩

end Poly.Weave

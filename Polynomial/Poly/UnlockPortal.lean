import Poly.UnlockRegister

/-! # Ambient cost, parity and connectivity of a reconstructed offer -/
namespace Poly.Unlock.Register
open GraphicTSP Poly.Trim Poly.Block Poly.Weave Gap Gap.Labelled Finset
open scoped Classical

variable {n : ℕ} {G M : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    {H : MGraph} (z : Inside G S H) {w : List ℕ} {m : ↥S → ↥S → ℕ}

def Saves (n : ℕ) (H : MGraph) (w : List ℕ) {S : Finset (Fin n)} (m : ↥S → ↥S → ℕ) :=
  ∀ x y : ↥S, tourMatrix n (put n H w) x.val y.val = m x y

include z

lemma save_deg (h : Saves n H w m) (x : ↥S) :
    Gap.deg (tourMatrix n (put n H w)) x.val = Gap.deg m x := by
  unfold Gap.deg
  rw [← sum_subset (subset_univ S) (f:=tourMatrix n (put n H w) x.val) ?_,
    sum_subtype S (p:=fun v => v ∈ S) (by simp)]
  · exact sum_congr rfl fun y _ => h x y
  intro y _ hy
  have he : Gap.deg (tourMatrix n (put n H w)) y = 0 := z.outside y hy
  rw [z.written,matrix_symm]
  rw [z.written,Gap.deg] at he
  exact Nat.eq_zero_of_le_zero ((single_le_sum (f:=fun i => matrix z.a z.b (H.mult w) y i)
    (fun _ _ => Nat.zero_le _) (mem_univ x.val)).trans_eq he)

lemma save_cost (h : Saves n H w m) :
    Gap.length (tourMatrix n (put n H w)) = Gap.length m := by
  rw [Gap.length,Gap.length,← sum_subset (subset_univ S)
    (f:=Gap.deg (tourMatrix n (put n H w))) (fun j _ hj => z.outside j hj),
    sum_subtype S (p:=fun v => v ∈ S) (by simp)]
  simp only [save_deg z h]
  exact inferInstance

omit z in
lemma save_connect (h : Saves n H w m)
    (hc : ∀ U : Finset ↥S, U.Nonempty → U ≠ univ → 0 < Gap.cut m U)
    {U : Finset (Fin n)} (hu : U ⊆ S) (hne : U.Nonempty) (hn : U ≠ S) :
    ∃ x ∈ U, ∃ y ∉ U, 0 < tourMatrix n (put n H w) x y ∧ y ∈ S := by
  let T := univ.filter fun x : ↥S => x.val ∈ U
  have ht (x : ↥S) : x ∈ T ↔ x.val ∈ U := by simp [T]
  obtain ⟨x,hx⟩ := hne
  have he : T.Nonempty := ⟨⟨x,hu hx⟩,(ht _).mpr hx⟩
  have ho : T ≠ univ := by
    intro he'
    apply hn
    exact Subset.antisymm hu fun y hy => (ht ⟨y,hy⟩).mp (by rw [he'];simp)
  have hp := hc T he ho
  by_contra! hf
  apply hp.ne'
  unfold Gap.cut
  refine sum_eq_zero fun i hi => sum_eq_zero fun j hj => ?_
  rw [← h]
  exact Nat.eq_zero_of_le_zero <| le_of_not_gt fun hh =>
    hf _ ((ht i).mp hi) _ (mt (ht j).mpr (mem_compl.mp hj)) hh j.property

variable {p : Common} {u : Station} {base : Fin n} {level : Fin n → ℕ}
omit z


theorem usable (hz : Permitted G S base level p u)
    (h : Saves n u.1.1 w m) (hw : w ∈ tables u)
    (hp : ∀ x : ↥S, Even (Gap.deg m x + exitsAt p.2.2 x.val.val))
    (hc : ∀ U : Finset ↥S, U.Nonempty → U ≠ univ → 0 < Gap.cut m U) :
    Eligible G base level p S (offer n p u) (3 * (Gap.length m + (pay p u).length)) := by
  obtain ⟨hd,hr⟩ := hz.paid
  let d := pay p u
  let H := u.1.1
  let z := hz.room
  refine ⟨extend n H w d,List.mem_map.mpr ⟨w,hw,rfl⟩,⟨?_,?_,?_,?_⟩,?_⟩
  · intro i j
    rw [extended,extended,z.written,hd.realize.written]
    exact congrArg₂ (· + ·) (matrix_symm _ _ _ i j) (matrix_symm _ _ _ i j)
  · intro i j hij
    rw [extended,z.constrained i j hij,hd.realize.constrained i j hij,zero_add]
  · intro i
    have he : Gap.deg (tourMatrix n (extend n H w d)) i =
        Gap.deg (tourMatrix n (put n H w)) i + exitsAt d i.val := by
      rw [← exits_eq,← hd.realize.write_degree]
      simp only [Gap.deg,extended,sum_add_distrib,d]
    rw [he]
    have hz' := hz.parity i (Gap.deg (tourMatrix n (put n H w)) i) (by
      intro hi
      rw [save_deg z h ⟨i,hi⟩];exact hp _)
    by_cases hi : i ∈ S
    · rwa [ite_eq_left hi] at hz'
    rw [ite_eq_right hi] at hz'
    rwa [z.outside i hi]
  · intro U hu hne hno
    by_cases he : U = S
    · subst U
      obtain ⟨i,hi,j,hj,hp',hl⟩ := IsEscape hd (hr.resolve_left hno)
      exact ⟨i,hi,j,hj,by rw [extended];exact Nat.add_pos_right _ hp',.inr hl⟩
    obtain ⟨i,hi,j,hj,hp',hs⟩ := save_connect h hc hu hne he
    exact ⟨i,hi,j,hj,by rw [extended];exact Nat.add_pos_left hp' _,.inl hs⟩
  rw [← save_cost z h,← exits_price hd]
  simp only [Gap.length,Gap.deg,extended,sum_add_distrib,Nat.cast_add,add_div]
  exact le_rfl

end Poly.Unlock.Register

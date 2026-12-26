import Gap.Segments

/-! # Two triangles with three arms, final case of Section 9.3

The first arm joins the two terminals. The arms may have different
lengths. The hypothesis on total length follows from disjoint simple
arms and is proved below.
-/
noncomputable section
namespace Gap.Prism
open Finset Segments
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {s t a b c d : V} {p : G.Walk s t} {q : G.Walk a c} {r : G.Walk b d}

structure Frame (p : G.Walk s t) (q : G.Walk a c) (r : G.Walk b d) : Prop where
  sa : G.Adj s a
  sb : G.Adj s b
  ab : G.Adj a b
  tc : G.Adj t c
  td : G.Adj t d
  cd : G.Adj c d
  st : s ≠ t
  ac : a ≠ c
  bd : b ≠ d
  covers : ∀ v, v ∈ p.support ∨ v ∈ q.support ∨ v ∈ r.support

omit [DecidableEq V] in
theorem Frame.finish (F : Frame p q r) (S : Finset V) (hn : S.Nonempty)
    (hp : Span p S) (hq : Span q S) (hr : Span r S)
    (hc : t ∈ S ↔ c ∈ S) (hd : t ∈ S ↔ d ∈ S) : S = univ := by
  have hall (v) : v ∈ S ↔ t ∈ S := by
    rcases F.covers v with hv|hv|hv
    · exact hp _ hv
    · exact (hq _ hv).trans hc.symm
    · exact (hr _ hv).trans hd.symm
  obtain ⟨v,hv⟩ := hn
  exact eq_univ_of_forall fun w => (hall w).mpr ((hall v).mp hv)

theorem even_state (F : Frame p q r) :
    ∃ m, Tour G m ∧ length m = 4 + (p.length : ℝ) + q.length + (2 * r.length - 2) := by
  have h := ((((((edge F.sb).add (edge F.ab)).add (edge F.td)).add
    (edge F.cd)).add (full p)).add (full q)).add (broken r (by
      cases r <;> first | exact (F.bd rfl).elim | simp))
  obtain ⟨m,hm,hl⟩ := closed h (by
    rintro S ⟨⟨⟨⟨⟨⟨hsb,hab⟩,htd⟩,hcd⟩,hp⟩,hq⟩,hr⟩ hn
    have he := hp s p.start_mem_support
    exact F.finish S hn hp hq (hr (by tauto)) (htd.trans hcd.symm) htd)
    (by intro i;omega)
  exact ⟨m,hm,by rw [hl];ring⟩

theorem first_odd (F : Frame p q r) :
    ∃ m, OpenTour G s t m ∧
      length m = 4 + (2 * (p.length : ℝ) - 2) + (2 * q.length - 2) + r.length := by
  have h := ((((((edge F.sa).add (edge F.ab)).add (edge F.tc)).add
    (edge F.cd)).add (broken p (by cases p <;> first | exact (F.st rfl).elim | simp))).add
    (broken q (by cases q <;> first | exact (F.ac rfl).elim | simp))).add (full r)
  obtain ⟨m,hm,hl⟩ := opened h (by
    rintro S ⟨⟨⟨⟨⟨⟨hsa,hab⟩,htc⟩,hcd⟩,hp⟩,hq⟩,hr⟩ hn
    have he := hr b r.start_mem_support
    have hac := hab.trans (he.trans hcd.symm)
    exact F.finish S hn (hp (hsa.trans (hac.trans htc.symm))) (hq hac) hr htc (htc.trans hcd))
    F.st (by intro i;omega)
  exact ⟨m,hm,by rw [hl];ring⟩

theorem second_odd (F : Frame p q r) :
    ∃ m, OpenTour G s t m ∧ length m = 3 + (p.length : ℝ) + q.length + r.length := by
  have h := (((((edge F.sa).add (edge F.sb)).add (edge F.cd)).add
    (full p)).add (full q)).add (full r)
  obtain ⟨m,hm,hl⟩ := opened h (by
    rintro S ⟨⟨⟨⟨⟨hsa,hsb⟩,hcd⟩,hp⟩,hq⟩,hr⟩ hn
    have hst := hp s p.start_mem_support
    have hac := hq a q.start_mem_support
    have htc := hst.symm.trans (hsa.trans hac)
    exact F.finish S hn hp hq hr htc (htc.trans hcd)) F.st (by intro i;omega)
  exact ⟨m,hm,by rw [hl];ring⟩

theorem strict (F : Frame p q r)
    (hd : (p.support ++ q.support ++ r.support).Nodup) :
    ∃ x y, Tour G x ∧ OpenTour G s t y ∧
      length x + 2 * length y ≤ 4 * (Fintype.card V : ℝ) - 7 := by
  have hs := card_le_univ (p.support ++ q.support ++ r.support).toFinset
  rw [List.toFinset_card_of_nodup hd,List.length_append,List.length_append,
    p.length_support,q.length_support,r.length_support] at hs
  have hn : (p.length : ℝ) + q.length + r.length + 3 ≤ Fintype.card V :=
    by exact_mod_cast (show p.length + q.length + r.length + 3 ≤ Fintype.card V by omega)
  obtain ⟨x,hx,h₀⟩ := even_state F
  obtain ⟨y,hy,h₁⟩ := first_odd F
  obtain ⟨z,hz,h₂⟩ := second_odd F
  rcases le_total (length y) (length z) with h | h
  · exact ⟨x,y,hx,hy,by linarith⟩
  · exact ⟨x,z,hx,hz,by linarith⟩

end Gap.Prism

import Gap.AdaptiveInterface

/-! # Lifting adaptive matching fees through a three-edge cut -/
noncomputable section
namespace Gap.Adaptive.Cut
open Finset GraphicTSP GraphicTSP.Matching Obstruction Peripheral Flexible
open scoped Classical
variable {J : MGraph} {U : Finset ℕ} {a : ℕ} {X Y : Type}

def transport (hU : ThreeShore J U) (ha : a ∉ U) (m : Turn (graph J U a)) (hv : m.v ∈ U) : Turn J where
  v := m.v
  mem := List.mem_toFinset.mp (hU.1 hv)
  left := old m.left
  right := old m.right
  spare := old m.spare
  lr := old_inj.ne m.lr
  ls := old_inj.ne m.ls
  rs := old_inj.ne m.rs
  incident f := by
    by_cases h : f ∈ touched J U
    · obtain ⟨e,rfl⟩ := exists_old a h
      simp only [old_inj.eq_iff,← local_incident ha hv,m.incident]
    have hh : ¬ J.Incident f m.v := fun hi => h (local_touch hv hi)
    have ne (e : (graph J U a).Edge) : f ≠ old e := fun he => h (he.symm ▸ old_mem e)
    simp [hh,ne]

lemma lift_fees (H : Cubic3 J) (hU : ThreeShore J U) (ha : a ∉ U)
    {C : X → Turn (graph J U a)} {D : Y → Turn (graph J U a)}
    (hC : ∀ x, (C x).v ∈ U) (hD : ∀ y, (D y).v ∈ U)
    (h : Favourable C D) :
    Favourable (fun x => transport hU ha (C x) (hC x))
      (fun y => transport hU ha (D y) (hD y)) := by
  let W := J.verts.toFinset \ U
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < U.card from lt_of_lt_of_le (by decide : 0 < 2) hU.2.1)
  have hout : u ∉ W := fun he => (mem_sdiff.mp he).2 hu
  obtain ⟨I,inst,p,B,x,y,hp,hfee⟩ := h
  obtain ⟨K,instK,q,F,hq⟩ := law (contract H (reverse H.wf hU) hout)
  obtain ⟨d,_,hd,hm⟩ := label ha hp
  obtain ⟨g,_,hg,hn⟩ := label hout hq
  have eq : boundary J W = boundary J U := boundary_complement H.wf U
  have balance (f) : mass p d f = mass q g f := by rw [hm,hn,eq]
  let Z (i : Match d g) (f : J.Edge) :=
    if f ∈ touched J U then draw (B i.val.1) f else draw (F i.val.2) f
  have left (i : Match d g) (e : (graph J U a).Edge) : Z i (old e) = B i.val.1 e := by
    simp [Z,old_mem,draw_old]
  have right (i : Match d g) (e : (graph J W u).Edge) : Z i (old e) = F i.val.2 e := by
    unfold Z
    split
    · rename_i he
      have hh : old e ∈ boundary J U := by
        have hw := mem_touch.mp (old_mem e)
        have hu := mem_touch.mp he
        simp only [W,mem_sdiff] at hw
        rw [Cubic3.cross_mem]
        tauto
      have h₁ := hd i.val.1 _ hh
      have h₂ := hg i.val.2 _ (show old e ∈ boundary J W from eq.symm ▸ hh)
      rw [i.property,h₂,draw_old] at h₁
      exact by cases h : draw (B i.val.1) (old e) <;> cases h' : F i.val.2 e <;> grind
    exact draw_old _ _
  refine ⟨Match d g,inferInstance,Coupling.law p q d g,Z,
    fun i => x i.val.1,fun i => y i.val.1,
    ⟨Coupling.nonneg hp.nonneg hq.nonneg,Coupling.one hp.nonneg hp.total balance,?_,?_⟩,?_⟩
  · intro i v hv
    by_cases h : v ∈ U
    · exact projected ha (hp.perfect i.val.1) (fun e => by rw [left]) h
    exact projected hout (hq.perfect i.val.2) (fun e => by rw [right])
      (mem_sdiff.mpr ⟨List.mem_toFinset.mpr hv,h⟩)
  · intro f
    by_cases hm : f ∈ touched J U
    · obtain ⟨e,rfl⟩ := exists_old a hm
      simp only [left]
      exact (Coupling.event_left hp.nonneg balance (fun i => B i e)).trans (hp.marginals e)
    have hh : f ∈ touched J W := by
      rw [mem_touch] at hm ⊢
      exact .inl (mem_sdiff.mpr ⟨List.mem_toFinset.mpr (H.wf.fst_mem f),fun h => hm (.inl h)⟩)
    obtain ⟨e,rfl⟩ := exists_old u hh
    simp only [right]
    exact (Coupling.event_right hq.nonneg balance (fun i => F i e)).trans (hq.marginals e)
  · simp only [transport,fee,left]
    exact (Coupling.left hp.nonneg balance (fun i =>
      fee (B i) (C (x i)).spare + fee (B i) (D (y i)).spare)).trans_lt hfee

end Gap.Adaptive.Cut

import Poly.UnlockTwin
import Poly.UnlockSearch

/-! # A surviving ring guarantees a successful edge-deletion trial -/
namespace Poly.Unlock
open Finset Gap Gap.Adaptive Gap.Labelled Gap.Terminal Gap.Source Gap.Slots Gap.Shore Gap.Lines
open Poly.Trim Poly.Block
open scoped Classical
variable {n : ℕ} {A : Rows} {G H F : SimpleGraph (Fin n)}
    {p a x y i j u v : Fin n} {S T C : Finset (Fin n)}

lemma break_self (G : SimpleGraph (Fin n)) (a : Fin n) : breakAt G a a = G := by
  ext i j
  constructor
  · exact fun h => h.1
  intro h
  exact ⟨h,fun e => h.ne (e.1.trans e.2.symm),fun e => h.ne (e.1.trans e.2.symm)⟩

lemma off (hpa : p ≠ a) (h : Conditions G C p a)
    (f : Shore.Fork G C p u v) (g : Shore.Fork G C a x y) :
    ∃ i j, (let H := breakAt (breakAt G p i) a j; Reduced G H p a ∧ ∀ i, i ≠ p → i ≠ a → i ≠ u → i ≠ v → i ≠ x → i ≠ y →
      ∀ j, G.Adj i j → H.Adj i j) := by

  by_cases he : (∃ S : Finset (Fin n), p ∈ S ∧ a ∉ S ∧ d G S = 2) ∨ ¬ G.Adj a p
  · obtain ⟨i,j,hi,hj,hne,hs,ht,ha⟩ := Shore.two hpa h f g (he.imp_right (fun hh => ⟨fun e => hh (e ▸ g.left),fun e => hh (e ▸ g.right)⟩))
    have hpi : G.Adj p i := hi.elim (fun e => e.symm ▸ f.left) (fun e => e.symm ▸ f.right)
    have haj : G.Adj a j := hj.elim (fun e => e.symm ▸ g.left) (fun e => e.symm ▸ g.right)
    have hx : i ≠ a ∧ j ≠ p := by
      rcases he with ⟨A,hp,ho,h2⟩|hn
      · have hiA : i ∈ A := by by_contra hi; have := hs A hp hi;omega
        have hjA : j ∉ A := by
          intro hh
          have ht' := ht Aᶜ (mem_compl.mpr ho) (by simpa)
          rw [Shore.flip] at ht'
          omega
        exact ⟨ne_of_mem_of_not_mem hiA ho,(ne_of_mem_of_not_mem hp hjA).symm⟩
      exact ⟨fun hia => hn (hia ▸ hpi.symm),fun hjp => hn (hjp ▸ haj)⟩
    have haj' : (breakAt G p i).Adj a j :=
      ⟨haj,fun e => hpa e.1.symm,fun e => hx.2 e.2⟩
    refine ⟨i,j,⟨(break_le _ _ _).trans (break_le _ _ _),ha.delete hs ht h.base hpi haj',?_,?_⟩,?_⟩
    · rw [← Shore.singleton,Shore.away haj' hpa hx.2,ends hpi f.deg]
    · rw [← Shore.singleton,ends haj' (by rw [Shore.away hpi hpa.symm hx.1,g.deg])]
    intro k hkp hka hku hkv hkx hky l hl
    exact ⟨⟨hl,fun he => hkp he.1,fun he => (show k ≠ i by grind) he.1⟩,
      fun he => hka he.1,fun he => (show k ≠ j by grind) he.1⟩
  have h3 := thick h (fun hh => he (Or.inl hh))
  have hap : G.Adj a p := Classical.byContradiction (fun h => he (Or.inr h))
  have hs : Safe G p a := fun A hi hj => h3 A _ h.pC hi _ h.aC hj
  refine ⟨a,a,?_⟩
  dsimp only
  rw [break_self]
  refine ⟨⟨break_le _ p a,hs.delete h.base hap.symm,?_,?_⟩,?_⟩
  · rw [← Shore.singleton,ends hap.symm f.deg]
  · have hb := break_eq hap.symm {a}
    simp [hpa] at hb
    rw [← Shore.singleton]
    have := g.deg
    omega

  intro k hkp hka _ _ _ _ l hl
  exact ⟨hl,fun he => hkp he.1,fun he => hka he.1⟩

variable (hc : Codes A G) (h : Gap.Adaptive.Marked G p a C F)
include h hc

lemma preserved {x y : Fin n} (hr : Reduced G (breakAt (breakAt G p x) a y) p a) (hi : i ∈ C)
    (keep : ∀ j, F.Reachable i j → j ≠ p ∧ j ≠ a ∧ ∀ v, G.Adj j v → (breakAt (breakAt G p x) a y).Adj j v) :
    Pass A G p a := by
  let H := breakAt (breakAt G p x) a y
  obtain ⟨r,n,ho,he,hw⟩ := h.cycle hi
  refine use_trim hc p a x y (intact_trial (sub_codes hc p a x y) hr.2.1 (down h.sub hr.1) h.distinct hr.2.2.1 hr.2.2.2 (r:=r) (k:=n) ⟨ho,he,?_⟩)
  intro k hk
  obtain ⟨hp,ha,hs⟩ := keep _ (hw _ hk).1
  refine ⟨Or.inr (Or.inr ?_),hs _ (h.host (hw _ hk).2)⟩
  have hh : neigh H (r k) = neigh G (r k) := by
    ext v
    rw [mem_neigh,mem_neigh]
    exact ⟨fun e => hr.1 e,hs v⟩
  rw [hh,h.corners _ (h.red _ _ (hw _ hk).2) hp ha]

lemma one_out (hp : (neigh G p).card = 3) (ha : (neigh G a).card = 2) (hac : a ∉ C) : Pass A G p a := by
  obtain ⟨i,hi,hout⟩ := h.other (h.all_cubic hp (fun hm => (hac hm).elim)) (h.cubic _ hp)
  obtain ⟨u,v,f,hu,hv⟩ := h.fork hp
  obtain ⟨x,hx,hs⟩ : ∃ x, F.Adj p x ∧ Safe G p x :=
    (Shore.one h.conditions f).elim (fun he => ⟨u,hu,he⟩) (fun he => ⟨v,hv,he⟩)
  have hxa := ne_of_mem_of_not_mem (h.red _ _ hx.symm) hac
  have hr : Reduced G (breakAt G p x) p a :=
    ⟨break_le _ _ _,hs.delete h.base (h.host hx),
      by rw [← Shore.singleton,Shore.ends (h.host hx) f.deg],
      by rw [← Shore.singleton,Shore.away (h.host hx) h.distinct.symm hxa,Shore.singleton,ha]⟩
  apply preserved hc h (x:=x) (y:=a) (by rw [break_self]; exact hr) hi
  rw [break_self]
  intro j hj
  have hjp : j ≠ p := fun e => hout (e ▸ hj.symm)
  have hjx : j ≠ x := fun e => hout (hx.reachable.trans (e ▸ hj.symm))
  exact ⟨hjp,ne_of_mem_of_not_mem (h.part hi (orbit_mem.mpr hj)) hac,
    fun _ he => ⟨he,fun e => hjp e.1,fun e => hjx e.1⟩⟩

lemma outside (hp : (neigh G p).card = 3) (ha : (neigh G a).card = 3) (hi : i ∈ C)
    (hp' : ¬ F.Reachable p i) (ha' : ¬ F.Reachable a i) : Pass A G p a := by
  obtain ⟨u,v,f,hu,hv⟩ := h.fork hp
  obtain ⟨x,y,g,hx,hy⟩ := h.fork ha
  obtain ⟨l,r,hr,keep⟩ := off h.distinct h.conditions f g
  apply preserved hc h hr hi
  intro j hj
  have hjp : j ≠ p := fun e => hp' (e ▸ hj.symm)
  have hja : j ≠ a := fun e => ha' (e ▸ hj.symm)
  exact ⟨hjp,hja,keep j hjp hja
    (fun e => hp' (hu.reachable.trans (e ▸ hj.symm)))
    (fun e => hp' (hv.reachable.trans (e ▸ hj.symm)))
    (fun e => ha' (hx.reachable.trans (e ▸ hj.symm)))
    (fun e => ha' (hy.reachable.trans (e ▸ hj.symm)))⟩

lemma same (hp : (neigh G p).card = 3) (ha : (neigh G a).card = 3)
    (he : F.Reachable p a) : Pass A G p a := by
  obtain ⟨i,hi,hn⟩ := h.other (h.all_cubic hp (fun _ => ha)) (h.cubic _ hp)
  exact outside hc h hp ha hi hn (fun hj => hn (he.trans hj))

end Poly.Unlock

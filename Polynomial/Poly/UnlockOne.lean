import Poly.UnlockVictory
namespace Poly.Unlock
open Finset Gap Gap.Adaptive Gap.Labelled Gap.Terminal Gap.Source Gap.Slots Gap.Shore Gap.Lines
open Poly.Trim Poly.Layout
open scoped Classical
variable {n : ℕ} {A : Rows} {G H F : SimpleGraph (Fin n)}
    {p a x y q w u v : Fin n} {S T C : Finset (Fin n)}

namespace One
open Gap.Adaptive.SingleSite
variable (hA : Codes A G) (h : SingleSite G p a C)
include h hA

lemma adjacent (hpa : G.Adj p a) (hxa : x ≠ a) (he : G.Adj p x)
    (hx : x ∈ C) (hs : Safe G p x)
    (ht : ∀ i, G.Adj p i → G.Adj i x → i ≠ a → (neigh G i).card = 3) :
    Wins A G p a := by
  let H := breakAt G p x
  have hr := h.reduced hxa he hs
  have hc := hr.2.1
  have hdegree : (neigh H x).card = 2 := by
    have hh := break_eq he {x}
    rw [Shore.singleton,Shore.singleton,h.ordinary x hx hxa] at hh
    simp [he.ne] at hh
    change (neigh (breakAt G p x) x).card = 2
    omega
  by_cases hn : ∃ i, (neigh H i).card = 3
  · by_cases hh : Twin H p x
    · obtain ⟨T,hT,hp,ha⟩ := h.locate he hh (Or.inr ⟨rfl,rfl⟩ : (x = a ∧ a = x) ∨ (x = x ∧ a = a))
      obtain ⟨r,k,har,hend⟩ := hT.arm hc h.sub he hp ha ht hdegree
      have hh : Shortcut G p a x r k := ⟨har,he,hend,hpa,hxa,h.cubic⟩
      exact hh.victory hA h.base.base h.sub h.terminal
    have ht := no_twin_trial (omit_codes hA p x) hc (Shore.down h.sub hr.1)
      he.ne hr.2.2.1 hdegree hn hh
    obtain ⟨B,hB,hg⟩ := restore_spec hA hpa h.terminal he hr.1 ht
    have hclose (D : Rows) : closeRow (A,p.val,x.val) D =
        closeRow (omitEdge A p.val x.val,p.val,x.val) D := by
      simp only [closeRow,hA.1,(omit_codes hA p x).1]
    rw [hclose] at hB
    exact by_pool hA x (List.mem_append.mpr (.inl (List.mem_cons_of_mem _ hB))) hg
  have hu (i) : (neigh H i).card = 2 := by
    have hs : (neigh H i).card ≤ 3 := Shore.down h.sub hr.1 _
    obtain ⟨j,hj⟩ : ∃ j, j ≠ i := by by_cases hi : p = i; exact ⟨a,hi ▸ h.ne.symm⟩;exact ⟨p,hi⟩
    have hd := hc {i} _ (mem_univ _) (mem_singleton_self _) j (mem_univ _)
      (mt mem_singleton.mp hj)
    rw [Shore.singleton] at hd
    have := not_exists.mp hn i
    change 2 ≤ (neigh H i).card at hd
    omega
  have hsize : 4 ≤ n := by
    have hh := card_lt_univ_of_notMem (s:=neigh G p) (x:=p) (by simp)
    rw [Fintype.card_fin,h.cubic] at hh
    exact hh
  exact by_pool hA x (List.mem_append.mpr (.inl List.mem_cons_self))
    (cycle_spec hA (omit_codes hA p x) hr.1 hpa h.terminal hc hu hsize)

lemma nonadjacent (hpa : ¬G.Adj p a) (hxa : x ≠ a) (hxy : x ≠ y)
    (he : G.Adj p x) (hy : G.Adj p y) (hy' : y ∈ C) (hs : Safe G p x)
    (ha : ∃ u ∈ C, ∃ v ∈ C, u ≠ v ∧ G.Adj a u ∧ G.Adj a v) :
    Wins A G p a := by
  let H := breakAt G p x
  have hr := h.reduced hxa he hs
  have hya : y ≠ a := fun he => hpa (he ▸ hy)
  have cubic (i) (hi : i ∈ C) (hip : i ≠ p) (hia : i ≠ a) (hix : i ≠ x) :
      (neigh H i).card = 3 := by
    have hh := Shore.away he hip hix.symm
    rw [Shore.singleton,Shore.singleton] at hh
    exact hh.trans (h.ordinary _ hi hia)
  have hy3 := cubic _ hy' hy.ne.symm hya hxy.symm
  have no : ¬Twin H p a := by
    intro ht
    obtain ⟨T,hT,hp,hx⟩ := h.locate he ht (Or.inl ⟨rfl,rfl⟩ : (a = a ∧ x = x) ∨ (a = x ∧ x = a))
    have hout (i) (hi : i ∈ C) (hip : i ≠ p) (hia : i ≠ a) : i ∉ T := by
      intro hm
      have hix := ne_of_mem_of_not_mem hm hx
      have hc : i ∈ T.filter (Core H p a) := mem_filter.mpr
        ⟨hm,Or.inr (Or.inr (cubic _ hi hip hia hix))⟩
      have eq : T.filter (Core H p a) = {p,a} := hT.terminal_set hp h.ne
      rw [eq,mem_insert,mem_singleton] at hc
      exact hc.elim hip hia
    have key (i) (hi : i ∈ C) (hai : G.Adj a i) : i ∉ T ∧ H.Adj a i := by
      have hip : i ≠ p := fun he => hpa (he ▸ hai.symm)
      exact ⟨hout i hi hip hai.ne.symm,hai,fun hh => h.ne hh.1.symm,fun hh => hxa hh.1.symm⟩
    obtain ⟨u,hu,v,hv,huv,hau,hav⟩ := ha
    have hj : H.Adj p y := ⟨hy,fun hh => hxy hh.2.symm,fun hh => he.ne hh.1⟩
    have hl := three_edges h.ne huv hp (hT.2.1.mp hp) (key _ hu hau).1 (key _ hv hav).1
      (hout y hy' hy.ne.symm hya) hj (key _ hu hau).2 (key _ hv hav).2
    exact (by have h₂ : d H T = 2 := hT.1;omega)
  apply Pass.wins
  apply use_trim hA p a x a
  have hg := sub_codes hA p a x a
  rw [break_self] at hg ⊢
  exact no_twin_trial hg hr.2.1 (Shore.down h.sub hr.1) h.ne hr.2.2.1 hr.2.2.2 ⟨y,hy3⟩ no

theorem one_strict (f : Shore.Fork G C p u v)
    (ha : ¬ G.Adj p a → ∃ i ∈ C, ∃ j ∈ C, i ≠ j ∧ G.Adj a i ∧ G.Adj a j)
    (htri : ∀ x ∈ C, G.Adj p x → ∀ i, G.Adj p i → G.Adj i x → i ≠ a → i ∈ C) :
    Wins A G p a := by
  obtain ⟨x,y,hxa,hxy,he,hy,hx,hy',hs⟩ := h.choose f
  by_cases hpa : G.Adj p a
  · exact adjacent hA h hpa hxa he hx hs
      (fun i hi hi' hn => h.ordinary i (htri x hx he i hi hi' hn) hn)
  exact nonadjacent hA h hpa hxa hxy he hy hy' hs (ha hpa)

end One

variable (hA : Codes A G) (h : Gap.Adaptive.Marked G p a C F)
include h hA

lemma one_corner (hp : (neigh G p).card = 3) (ha : (neigh G a).card = 2)
    (hac : a ∈ C) : Wins A G p a := by
  have s : SingleSite G p a C := by
    refine ⟨⟨h.cubic _ hp,hac,h.base,?_⟩,h.sub,hp,ha,h.cubic,?_⟩
    · intro S h₁ h₂ i hi hm
      exact h.third S h₁ h₂ i hm
        (h.corners i hi (ne_of_mem_of_not_mem hm h₁) (ne_of_mem_of_not_mem hm h₂))
    intro i hi hn
    by_cases he : i = p
    · exact he.symm ▸ hp
    exact h.corners _ hi he hn
  obtain ⟨u,v,huv,hu,hv⟩ := h.two_neighbours (h.cubic _ hp)
  obtain ⟨w,z,hwz,hw,hz⟩ := h.two_neighbours hac
  exact One.one_strict hA s ⟨by rw [Shore.singleton,hp],h.host hu,h.host hv,huv,
    h.red _ _ hu.symm,h.red _ _ hv.symm⟩
    (fun _ => ⟨w,h.red _ _ hw.symm,z,h.red _ _ hz.symm,hwz,h.host hw,h.host hz⟩)
    (fun x _ hpx i hi hi' _ => h.triangles i x p hi' hpx.symm hi)

lemma one_site (hp : (neigh G p).card = 3) (ha : (neigh G a).card = 2) : Wins A G p a := by
  by_cases hac : a ∈ C
  · exact one_corner hA h hp ha hac
  exact (one_out hA h hp ha hac).wins

theorem marked_wins : Wins A G p a := by
  rcases h.alternatives p with hp|hp <;> rcases h.alternatives a with ha|ha
  · exact (use_trial (piece_spec hA ⟨h.distinct,h.base,h.sub,hp,ha,h.third⟩ h.noncycle)).wins
  · exact (one_site hA h.rev ha hp).flip
  · exact one_site hA h hp ha
  by_cases he : F.Reachable p a
  · exact (same hA h hp ha he).wins
  by_cases hr : ∀ i ∈ C, F.Reachable p i ∨ F.Reachable a i
  · exact (two hA ⟨h,hp,ha,he,hr⟩).wins
  push Not at hr
  obtain ⟨i,hi,h₁,h₂⟩ := hr
  exact (outside hA h hp ha hi h₁ h₂).wins

theorem marked : Good G p a (solve (A,p.val,a.val)) :=
  choose_spec hA (marked_wins hA h)

end Poly.Unlock

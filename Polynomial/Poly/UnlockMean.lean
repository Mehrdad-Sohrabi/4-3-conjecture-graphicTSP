import Poly.SuppressTour
import Poly.UnlockAutomatic
import Poly.PackingMasksRead

/-! # The arm discount averaged over the polynomial list of closed rows -/
namespace Poly.Unlock
open GraphicTSP GraphicTSP.MGraph Poly.Coupling Poly.Coupling.Stack Poly.Coupling.Stack.Bits
open Poly.Coupling.Physical Poly.Suppress Finset

lemma discounted {α : Type} {p : Law α} (hp : Coupling.Valid p)
    (f a b c : α → ℕ) {n : ℕ} (hm : 3 * p.mean (fun z => (f z : ℚ)) + 2 ≤ 4 * n)
    (ha : p.mean (fun z => (a z : ℚ)) = 2/3)
    (hb : p.mean (fun z => (b z : ℚ)) = 2/3)
    (hc : p.mean (fun z => (c z : ℚ)) = 2/3) :
    ∃ z ∈ p.cells, 3*f z.value + 4 + 3*a z.value ≤ 4*n + 3*b z.value + 3*c z.value := by
  by_contra! hn
  have h : p.mean (fun z => ((4*n+1:ℕ):ℚ) + b z + b z + b z + c z + c z + c z) ≤
      p.mean (fun z => (f z:ℚ) + f z + f z + 4 + a z + a z + a z) := by
    apply Law.mean_mono
    intro z hz
    specialize hn z hz
    norm_cast
    omega
  simp only [Law.mean_add,hp.mean_const,ha,hb,hc] at h
  push_cast at h
  linarith

def odd (J : MGraph) (e : J.Edge) (m : List ℕ) := J.mult m e % 2

lemma odd_average {J : MGraph} {p : Law Bits.Vector} {r : List ℕ} {s : ℕ}
    (hp : BitLaw p s) (hl : r.length = J.edges.length) (ha : ∀ i ∈ r, i < s) (e : J.Edge) :
    p.mean (fun z => (odd J e (J.tourOfCover (Bits.read r z)) : ℚ)) = 2/3 := by
  let d (z : Bits.Vector) : Bool := bit e.val (Bits.read r z)
  have hm : p.prob d true = 2/3 := by
    have hi : e.val < r.length := hl.symm ▸ e.isLt
    have he : d = bit r[e.val] := by
      funext z
      simp [d,bit,Bits.read,List.getD_eq_getElem?_getD,hi]
    rw [he,hp.marg _ (ha _ (List.getElem_mem hi))]
  rw [← hm,Law.prob_mean]
  apply Law.mean_congr
  intro z _
  have he : decide (odd J e (J.tourOfCover (Bits.read r z.value)) = 1) = d z.value :=
    congrFun (keeps_bits J (true,Bits.read r z.value)) e
  simp only [← he,decide_eq_true_eq]
  unfold odd
  split <;> norm_cast <;> omega

lemma discount_menu {J : MGraph} (h : Body J) (he : ∃ i ∈ J.verts, J.deg i = 3) (a b c : J.Edge) :
    ∃ m ∈ menu J, J.IsTour (J.mult m) ∧ 3*m.sum + 4 + 3*odd J a m ≤
      4*J.card + 3*odd J b m + 3*odd J c m := by
  have hb : J.IsBridgeless :=
    ⟨h.strong.connected h.wf (B:=∅) (by simp) (by simp),
      fun e => h.strong.connected h.wf (B:={e}) (by simp) (by simp)⟩
  have hk := cubic_core h.wf hb h.high he
  let H := Suppress.core J []
  let p := Source.evaluate H
  have ht : Trace J (H,routes J) := trace h.wf []
  have hp : BitLaw p H.edges.length := (certified (Cut.induction_spec hk).bill.sound.1).2.1
  let m := fun z => J.tourOfCover (Bits.read (routes J) z)
  have hm : 3*p.mean (fun z => ((m z).sum:ℚ)) + 2 ≤ 4*J.card := by
    have hx := cost_on_core h.wf hb.1 ht hk
    have hl := (Cut.evaluate_spec Cut.hub_rule Cut.splice_rule hk).2.2.2
    have hh : (0:ℚ) ≤ Cut.largeCount (Cut.tree (Suppress.core J [])) := by positivity
    dsimp only [H] at hx
    unfold p m H
    linarith
  obtain ⟨z,hz,hs⟩ := discounted hp.valid (fun z => (m z).sum)
    (fun z => odd J a (m z)) (fun z => odd J b (m z)) (fun z => odd J c (m z))
    hm (odd_average hp ht.width ht.address a) (odd_average hp ht.width ht.address b)
      (odd_average hp ht.width ht.address c)
  exact ⟨m z.value,List.mem_cons_of_mem _ (List.mem_map.mpr ⟨z,hz,rfl⟩),
    admissible h.wf hb.1 ht hk z hz,hs⟩

open Gap Gap.Slots Gap.Shore Poly.Repair Poly.Block

variable {n : ℕ} {G : SimpleGraph (Fin n)} {p a x y : Fin n}

lemma odd_label (ha : G.Adj p a) :
    ∃ e : (ofSimpleGraph G).Edge, ∀ m : List ℕ, (ofSimpleGraph G).IsTour ((ofSimpleGraph G).mult m) →
      odd (ofSimpleGraph G) e m = tourMatrix n (mat (ofSimpleGraph G) m) p a % 2 := by
  obtain ⟨e,he⟩ := (labels G).full _ _ ha
  refine ⟨e,fun m hm => ?_⟩
  rw [mat_eq]
  have hh := congrFun (PackingMasks.unpack_mult G ((ofSimpleGraph G).mult m)) e
  let t := unpack G ((ofSimpleGraph G).mult m)
  change t ((labels G).a e) ((labels G).b e) = _ at hh
  unfold odd
  rw [← hh]
  rcases he with ⟨ha,hb⟩|⟨ha,hb⟩
  · rw [ha,hb]
  rw [ha,hb];exact congrArg (· % 2) ((unpack_tour hm).symm _ _)

lemma discount_physical (hb : ConnectedOn G univ 2) (hd : Subcubic G)
    (h₃ : (neigh G p).card = 3) (hy : G.Adj p y) (ha : G.Adj p a) (hx : G.Adj p x) :
    ∃ m ∈ menu (ofSimpleGraph G), let t := tourMatrix n (mat (ofSimpleGraph G) m)
                                 Gap.Tour G t ∧ Gap.length t ≤ m.sum ∧
                                  3*m.sum + 4 + 3*(t p y % 2) ≤
                                  4*n + 3*(t p a % 2) + 3*(t p x % 2) := by
  have h := record_body hb hd ha.ne
  obtain ⟨i,hi⟩ := odd_label hy
  obtain ⟨j,hj⟩ := odd_label ha
  obtain ⟨l,hl⟩ := odd_label hx
  obtain ⟨m,hm,ht,hc⟩ := discount_menu h
    ⟨p.val,List.mem_range.mpr p.isLt,(record_degree hb p).trans h₃⟩ i j l
  rw [hi m ht,hj m ht,hl m ht,card_ofSimpleGraph] at hc
  refine ⟨m,hm,?_,?_,hc⟩
  · rw [mat_eq];exact unpack_tour ht
  rw [mat_eq,unpack_cost]
  exact Nat.cast_le.mpr (size_mult_le m)

end Poly.Unlock

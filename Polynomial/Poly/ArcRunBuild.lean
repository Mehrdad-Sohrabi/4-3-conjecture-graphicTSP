import Poly.ArcRunMenu
import Poly.ArcRunRead
/-! # Every finitely indexed cycle plan is offered in the input numbering -/
namespace Poly.ArcRun
open Poly.Trim Gap Gap.Slots Gap.Ear Finset
open scoped Classical
variable {n m : ℕ} [NeZero m] {V : Type} [Fintype V] [DecidableEq V]
  {A : Rows} {G : SimpleGraph V}

theorem build (hm : 3 ≤ m) (e : Fin n ≃ V) (hA : Codes A (G.comap e))
    (hd : ∀ i, (neigh G i).card = 2) (f : Fin m ≃ V)
    (hf : ∀ i, G.Adj (f i) (f (finRotate _ i))) (x k y w : Fin m)
    (M : Fin m → Fin m → ℕ)
    (hM : ∀ i j : Fin m, entry ((x.val,k.val),y.val,w.val) m i.val j.val = M i j) :
    ∃ B ∈ menu A, Unlock.back e B = relabel f M := by
  have hmn : m = n := by
    simpa using Fintype.card_congr (f.trans e.symm)
  subst n
  have hg : ∀ i, (neigh (G.comap e) i).card = 2 := by
    intro i
    rw [Unlock.deg_names,hd]
  have h' : ∀ i, (G.comap e).Adj ((f.trans e.symm) i)
      ((f.trans e.symm) (finRotate _ i)) := by simpa using hf
  obtain ⟨a,ha,b,hb,hi⟩ := read_walk hm hA hg h'
  let L := walk A a b
  have hl : L.length = m := by simp [L,walk,hA.1]
  have hx (u : V) : L.idxOf (e.symm u).val = (f.symm u).val := by
    simpa [L] using hi (f.symm u)
  let p : Plan := ((x.val,k.val),y.val,w.val)
  refine ⟨draw L p,List.mem_flatMap.mpr ⟨(a,b),?_,List.mem_map.mpr
    ⟨p,Unlock.in_guesses hA x k y w,rfl⟩⟩,?_⟩
  · exact List.mem_flatMap.mpr ⟨a,ha,List.mem_map.mpr ⟨b,hb,rfl⟩⟩
  funext u v
  unfold Unlock.back draw
  rw [hl,Unlock.read_fill]
  dsimp only
  rw [hx,hx]
  exact hM _ _

end Poly.ArcRun

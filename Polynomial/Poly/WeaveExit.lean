import Poly.WeaveTerminal

/-! # Installing the physical exits of one member -/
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

def Exits (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (h : Fin n → ℕ) (d : Border) :=
  ∀ e ∈ d, ∃ i ∈ S, ∃ j ∉ S, e = (i.val,j.val) ∧ G.Adj i j ∧ h j < h i

def wires (n : ℕ) (d : Border) : MGraph := ⟨List.range n,d⟩
def ones (d : Border) := (List.range d.length).map (fun _ => 1 : ℕ → ℕ)
def exitsAt (d : Border) (i : ℕ) :=
  (d.map fun e => if e.1 = i ∨ e.2 = i then 1 else 0).sum

def extend (n : ℕ) (H : MGraph) (x : List ℕ) (d : Border) :=
  Block.Pieces.add n [put n H x,put n (wires n d) (ones d)]

theorem extend_time : ComputableInPolyTime
    (fun z : (ℕ × MGraph × List ℕ) × Border => extend z.1.1 z.1.2.1 z.1.2.2 z.2)
    (encPair (encPair encUnary (encPair encMGraph EL)) EBorder) ER := by
  let ei := encPair encUnary (encPair encMGraph EL)
  have h := fst ei EBorder
  have ho : ComputableInPolyTime (fun z : (ℕ × MGraph × List ℕ) × Border =>
      (z.1.1,wires z.1.1 z.2,ones z.2)) (encPair ei EBorder) ei := by
    unfold wires ones ei EBorder EL
    polytime
  have ht := cons' (put_time.comp h) (cons' (put_time.comp ho) (const []))
  exact Block.Pieces.add_time.comp (h.fst'.prod ht)

theorem Exits.realize (hd : Exits G S h d) : Inside G univ (wires n d) := by
  refine ⟨⟨List.nodup_range,?_⟩,fun _ hi => List.mem_range.mp hi,?_,?_⟩
  · intro e he
    obtain ⟨i,_,j,_,rfl,hij,_⟩ := hd _ he
    exact ⟨List.mem_range.mpr i.isLt,List.mem_range.mpr j.isLt,
      fun he => hij.ne (Fin.ext he)⟩
  · ext i; simp [wires]
  intro i j he
  obtain ⟨a,_,b,_,he',hab,_⟩ := hd _ he
  rwa [Fin.ext (Prod.mk.inj he').1,Fin.ext (Prod.mk.inj he').2]

theorem ones_eq (e : (wires n d).Edge) : (wires n d).mult (ones d) e = 1 := by
  have he : e.val < d.length := e.isLt
  simp [MGraph.mult,ones,List.getD_eq_getElem?_getD,he]
theorem exits_eq (d : Border) (i : Fin n) :
    (wires n d).degOf ((wires n d).mult (ones d)) i.val = exitsAt d i.val := by
  have tab : d.map (fun e => if e.1 = i.val ∨ e.2 = i.val then 1 else 0 : (ℕ × ℕ) → ℕ) =
      List.ofFn fun e : Fin d.length =>
        if (d.get e).1 = i.val ∨ (d.get e).2 = i.val then 1 else 0 := by
    apply List.ext_getElem <;> simp
  rw [exitsAt,tab,List.sum_ofFn]
  simp only [MGraph.degOf,ones_eq,MGraph.Incident]
  rfl

theorem exits_price (hd : Exits G S h d) :
    Gap.length (tourMatrix n (put n (wires n d) (ones d))) = (d.length : ℝ) := by
  rw [hd.realize.written,matrix_length]
  simp only [ones_eq,Nat.cast_one,sum_const,card_univ,nsmul_eq_mul,mul_one]
  simp [MGraph.Edge,wires]
  convert Fintype.card_fin d.length using 1
  exact Fintype.card_congr (Equiv.refl (Fin d.length))

theorem extended (n : ℕ) (H : MGraph) (x : List ℕ) (d : Border) (i j : Fin n) :
    tourMatrix n (extend n H x d) i j =
      tourMatrix n (put n H x) i j + tourMatrix n (put n (wires n d) (ones d)) i j := by
  simp [extend,Block.Pieces.add,tourMatrix,matrixEntry,i.isLt,j.isLt]

theorem extension_price (z : Inside G S H) (hw : Accept H T w) (hd : Exits G S h d) :
    Gap.length (tourMatrix n (extend n H w.2 d)) = (w.2.sum : ℝ) + d.length := by
  rw [← z.write_cost hw,← exits_price hd]
  simp only [Gap.length,deg,extended,sum_add_distrib,Nat.cast_add,add_div]

end Poly.Weave

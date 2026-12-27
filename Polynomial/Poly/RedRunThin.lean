import Poly.RedRunEdge

/-! # An inactive fixed corner at the common exit

Only the vertices strictly inside a detached shore need the cubic corner
condition. Thin terminals may themselves be inactive and have entrances.
-/
noncomputable section
namespace Gap.Ear.Wiring
open Poly.Unlock.Seam
open Finset Slots Labelled Accounts Missing Contraction Source Links Circle.Stem Adaptive
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {C : Cover G} (X : Wiring C.packing G) {k : C.Piece} {Z T : Finset V}
    {p q : ↥(fiber k)} {i j : X.Wire}

lemma red_prepare (hr : C.RingMember k) (hex : ¬ C.Exceptional k) 
    (hm : Narrow X.a X.b (fiber k) Z) (hcorner : ∀ v ∈ Z, C.Corner v → (X.insideAt k v).card ≠ 2) :
    ∃ x y : ↥(Blocks.shore (fiber k) Z), ∃ a b : ↥(fiber k), x ≠ y ∧
      a ∉ Blocks.shore (fiber k) Z ∧ b ∉ Blocks.shore (fiber k) Z ∧
      (inside k).Adj a x.val ∧ (inside k).Adj b y.val ∧
      Poly.Unlock.Seam.Prepared (Blocks.part (inside k) (Blocks.shore (fiber k) Z)) x y := by
  have hk := nonplain_ring k hr
  have hst := sturdy_of_member (X.member k C.subcubic (three k hk)) (three k hk)
  obtain ⟨x,y,e,d,hc,hx,hy,hne,dx,dy,heq⟩ :=
    hm.ends hst (fun e => (X.physical e).ne) (X.small k C.subcubic)
  have hs := X.prepare_narrow k hm hr hex x y hne dx dy heq
    hcorner
  let σ := Adaptive.relabel hm.sub.1
  have side {f : X.Wire} {w : ↥Z} (hf : f ∈ crosses X.a X.b (fiber k) Z)
      (hw : OuterSite X.a X.b Z f w.val) :
      ∃ a : ↥(fiber k), a ∉ Blocks.shore (fiber k) Z ∧ (inside k).Adj a (σ w).val := by
    obtain ⟨_,h₁,h₂,_⟩ := mem_filter.mp hf
    have hg := (X.interior k (e:=f) h₁ h₂).1
    rcases hw with ⟨hh,hz⟩|⟨hh,hz⟩
    · refine ⟨⟨_,h₂⟩,mt Blocks.mem_shore.mp hz,?_⟩
      change C.packing.Adj (X.b f) w.val
      rwa [← hh,C.packing.adj_comm]
    refine ⟨⟨_,h₁⟩,mt Blocks.mem_shore.mp hz,?_⟩
    change C.packing.Adj (X.a f) w.val
    rwa [← hh]
  obtain ⟨a,ha',ha⟩ := side (w:=x) (by rw [hc];simp) hx
  obtain ⟨b,hb',hb⟩ := side (w:=y) (by rw [hc];simp) hy
  exact ⟨σ x,σ y,a,b,σ.injective.ne hne,ha',hb',ha,hb,Poly.Unlock.Seam.Prepared.names σ.symm hs⟩

open Poly.Unlock Poly.Trim GraphicTSP

include X in
theorem red_table {n : ℕ} (f : Fin n ≃ ↥(fiber k)) {A : Rows}
    (hA : Codes A ((inside k).comap f)) (hr : C.RingMember k) (hex : ¬ C.Exceptional k)
    (hne : p ≠ q) (dp : (neigh (inside k) p).card = 2)
    (hq : ∀ i : ↥(fiber k), C.Corner i.val → i ≠ p → i ≠ q → (neigh (inside k) i).card = 3) :
    Table f (inside k) p q (whole (A,coords f p,coords f q)) := by
  by_cases haway : ∀ S : Finset ↥(fiber k), p ∉ S → q ∉ S →
      ∀ i ∈ S, (neigh (inside k) i).card = 3 → Shore.d (inside k) S ≠ 2
  · have hh := (member_machine (s:=p) (t:=q)).2 f hA hr hex hne
      hq haway
    apply table_names f
    apply choose_spec hA
    exact ⟨_,List.mem_cons_self,table_good hh⟩
  push Not at haway
  obtain ⟨S,hps,hqs,i,hi,hc,hcut⟩ := haway
  have hs : Rich (inside k) S := ⟨hcut,i,hi,hc⟩
  obtain ⟨Z,hZ,hm⟩ := X.shrink_rich (nonplain_ring k hr) hs hps
  have h₁ : p.val ∉ Z := fun h => hps (by simpa using hZ h)
  have h₂ : q.val ∉ Z := fun h => hqs (by simpa using hZ h)
  have h₃ (v : V) (hv : v ∈ Z) (hc : C.Corner v) : (X.insideAt k v).card ≠ 2 := by
    have hh := hq ⟨v,hm.sub.1 hv⟩ hc (fun he => h₁ (congrArg Subtype.val he ▸ hv))
      (fun he => h₂ (congrArg Subtype.val he ▸ hv))
    rw [X.vertex_measure k Subset.rfl] at hh
    exact ne_of_eq_of_ne hh (by decide)
  obtain ⟨x,y,a,b,hxy,ha,hb,hx,hy,hh⟩ := X.red_prepare hr hex hm h₃
  have hp' : p ∉ Blocks.shore (fiber k) Z := mt Blocks.mem_shore.mp h₁
  have hq'' : q ∉ Blocks.shore (fiber k) Z := mt Blocks.mem_shore.mp h₂
  have hd := (show Subcubic C.packing from C.subcubic).part (fiber k)
  have cuts := all_edges (X.minimal_shore hm).size hxy ha hb hx hy
  have hn : 3 ≤ Fintype.card ↥(fiber k) := by
    rw [Fintype.card_coe]
    exact three k (nonplain_ring k hr)
  have hc := member_twoConnected C.subcubic k
  exact shore_wins hA (Source.base (hc.connected hn) (hc.bridgeless hn)) hd hne dp.le
    (X.minimal_shore hm).size ha hb hp' hq'' hxy hx hy cuts hh

include X in
theorem red_thin_supply (hr : C.RingMember k) (hex : ¬ C.Exceptional k)
    (hne : p ≠ q) (dp : (neigh (inside k) p).card = 2)
    (hq : ∀ i : ↥(fiber k), C.Corner i.val → i ≠ p → i ≠ q → (neigh (inside k) i).card = 3) :
    Bud.Supplied (inside k) p q :=
  Bud.supplied (fun f _ hA => X.red_table f hA hr hex hne dp hq)

end Gap.Ear.Wiring

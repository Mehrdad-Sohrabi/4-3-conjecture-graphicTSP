import Gap.AdaptiveCoordinates

/-! # Strict savings when the chain lengths have a fixed parity pattern

If the parities on the completed chains differ from a constant by a
cut, then every complementary matching selects an even number of
physical labels in the closed state or in each three-terminal state.
Integrality then requires only one adaptive point. The cut can be empty.
-/

namespace Gap.Adaptive
open Finset GraphicTSP GraphicTSP.Matching Terminal
open scoped Classical
noncomputable section

variable {V E X Y : Type} [Fintype V] [DecidableEq V] [Fintype E] {G : SimpleGraph V}
variable {s r t : V} {J : MGraph} {φ : E → J.Edge} {A : Variations G t J φ X Y} {b : J.Edge}

def ChainParity (φ : E → J.Edge) : Prop :=
  ∃ (n : ℕ) (S : Finset ℕ), (∀ v ∈ S, v ∈ J.verts) ∧ ∀ j,
    Even ((univ.filter (fun e => φ e = j)).card + n +
      if (J.ends j).1 ∈ S ↔ (J.ends j).2 ∉ S then 1 else 0)

theorem ChainParity.uniform (n : ℕ)
    (he : ∀ j, Even ((univ.filter (fun e => φ e = j)).card + n)) : ChainParity φ :=
  ⟨n,∅,by simp,fun j => by simpa using he j⟩

theorem ChainParity.bijective (he : Function.Bijective φ) : ChainParity φ := by
  apply uniform 1
  intro j
  obtain ⟨e,rfl⟩ := he.2 j
  have : univ.filter (fun f => φ f = φ e) = {e} := by ext f; simp [he.1.eq_iff]
  rw [this,card_singleton]
  decide

private theorem factor_even (h : Primitive J) {B : J.Edge → Bool}
    (hb : IsPerfectMatching J (fun j => B j = false)) :
    Even (univ.filter (fun j => B j = true)).card := by
  let M (j : J.Edge) := B j = false
  let decM : DecidablePred M := fun e => Classical.propDecidable _
  have hM : IsPerfectMatching J M := hb
  have h₁ := sum_degIn_verts h.wf M
  have h₂ := sum_degIn_verts h.wf (fun _ => True)
  rw [sum_congr rfl (fun v hv => hM v (List.mem_toFinset.mp hv)),sum_const,
    smul_eq_mul,mul_one] at h₁
  rw [sum_congr rfl (fun v hv => (degIn_true v).trans
    (h.cubic v (List.mem_toFinset.mp hv))),sum_const,smul_eq_mul,filter_true] at h₂
  have he : (univ.filter (fun j => B j = true)).card + (univ.filter M).card =
      (univ : Finset J.Edge).card := by
    rw [← card_filter_add_card_filter_not (s := univ) (fun e => B e = true)]
    congr 2; ext j; simp [M]
  exact ⟨(univ.filter M).card,by omega⟩

theorem ChainParity.project (hp : ChainParity φ) (h : Primitive J)
    {B : J.Edge → Bool} (hb : IsPerfectMatching J (fun j => B j = false)) :
    Even (∑ e, if B (φ e) then (1 : ℕ) else 0) := by
  obtain ⟨n,S,hs,he⟩ := hp
  let T := univ.filter fun j => B j = true
  let c (j : J.Edge) := (J.ends j).1 ∈ S ↔ (J.ends j).2 ∉ S
  have hd (v) (hv : v ∈ S) : degIn J (fun j => B j = true) v = 2 := by
    have hz := TwoThirds.degIn_not_add (K := J) (fun j => B j = true) v
    simp only [Bool.not_eq_true] at hz
    rw [hb _ (hs v hv),h.cubic _ (hs v hv)] at hz
    omega
  have hc : Even ((T.filter c).card) := by
    have hz := sum_degIn h.wf.fst_ne_snd (fun j => B j = true) S
    rw [sum_congr rfl hd,sum_const,smul_eq_mul] at hz
    unfold T c
    rw [filter_filter,Nat.even_iff]
    have aux (i j k : ℕ) (h : i * 2 = 2 * j + k) : k % 2 = 0 := by omega
    have haux := aux _ _ _ hz
    convert haux using 2
    exact congrArg card (by ext; simp)
  have hh := even_sum (s := T) _ fun j _ => he j
  change Even (∑ j ∈ T, ((univ.filter (fun e => φ e = j)).card + n +
    if c j then 1 else 0)) at hh
  rw [sum_add_distrib,sum_add_distrib,← card_filter,sum_const,smul_eq_mul] at hh
  have hn : Even (T.card * n) := (factor_even h hb).mul_right n
  have hf := (Nat.even_add.mp (Nat.even_add.mp hh |>.mpr hc)).mpr hn
  rw [← sum_fiberwise univ φ]
  convert hf using 1
  unfold T
  rw [sum_filter]
  apply sum_congr rfl
  intro j _
  rw [sum_congr rfl (fun e he => by rw [(mem_filter.mp he).2] :
      ∀ e ∈ univ.filter (fun e => φ e = j),
        (if B (φ e) then 1 else 0) = (if B j then 1 else 0))]
  split <;> simp

omit [Fintype V] in
private theorem copy_even (O : Order G t E) {B : J.Edge → Bool}
    (heven : Even (∑ e, if B (φ e) then (1 : ℕ) else 0)) :
    ∃ m : ℕ, O.size φ B = (2 * m : ℕ) := by
  have hbits : Even (univ.filter (fun e => B (φ e) = true)).card := by
    rw [card_filter]
    exact heven
  obtain ⟨m,hm⟩ := (copies_parity O.reserve (fun e => B (φ e)) univ).mpr hbits
  refine ⟨m,?_⟩
  rw [two_mul,← hm,Nat.cast_sum]
  rfl

theorem two_terminal_chain_parity (h : Primitive J) (ha : TwoCompletion A s b)
    (he : ChainParity (aug φ b)) (hC : Rim A.C b) (u : X) (v : Y)
    (hs : Second b (A.C u).spare) :
    ∃ c o, Tour G c ∧ OpenTour G s t o ∧
      length c + 2 * length o ≤ 4 * (Fintype.card V : ℝ) - 6 := by
  obtain ⟨M,hM,hb,hu⟩ := hs.matching h
  obtain ⟨u',hu'⟩ := hC.not_all h hM hb
  obtain ⟨I,inst,p,B,k,hp,hp1,hB,hm,hk,heq⟩ := prescribed_mass h hM
  have hsave : (A.orient u' v).size φ (B k) = (A.orient u v).size φ (B k) - 2 := by
    have h₁ := (heq _).mpr hu
    have h₂ : B k (A.C u').spare = true := by simpa using mt (heq _).mp hu'
    rw [A.size_eq _ (hB k),A.size_eq _ (hB k)]
    simp only [fee,h₁,h₂,ite_true,Bool.false_eq_true,ite_false]
    ring
  let x (i : I) := if i = k then u' else u
  let O (i : I) := A.orient (x i) v
  let L (i : I) := (O i).size φ (B i)
  have hpoint (i : I) : p i * (3 * L i) =
      p i * (3 * (A.orient u v).size φ (B i)) - (if i = k then 6 * p k else 0) := by
    by_cases hi : i = k
    · subst i; simp [L,O,x,hsave]; ring
    · simp [L,O,x,hi]
  obtain ⟨c,o,hc,ho,hle⟩ := best_states p (fun i => B i b) L hp hp1 (hm b)
  rw [sum_congr rfl (fun i _ => hpoint i),sum_sub_distrib,
    (A.orient u v).mean p B hp1 hm,sum_ite_eq',ite_eq_left (mem_univ _),hk] at hle
  refine ⟨(O c).matrix φ (B c),(O o).matrix φ (B o),
    (ha.realize _ _ (hB c)).1 hc,(ha.realize _ _ (hB o)).2 ho,?_⟩
  rw [Order.length_matrix,Order.length_matrix]
  have heven := he.project h (hB c)
  rw [Fintype.sum_option] at heven
  simp only [aug,hc,Bool.false_eq_true,ite_false,zero_add] at heven
  obtain ⟨m,hcm⟩ := copy_even (φ := φ) (B := B c) (O c) heven
  obtain ⟨n,hn⟩ := (O o).size_nat φ (B o)
  unfold L at hle
  rw [hcm,hn,Nat.cast_mul,Nat.cast_ofNat] at hle ⊢
  have hr : (m : ℝ) + n + 2 < 2 * Fintype.card V := by linarith
  have hr' : m + n + 2 < 2 * Fintype.card V := by exact_mod_cast hr
  have hg : (m : ℝ) + n + 3 ≤ 2 * Fintype.card V :=
    by exact_mod_cast (show m + n + 3 ≤ 2 * Fintype.card V by omega)
  linarith

theorem three_terminal_chain_parity (h : Primitive J) {spoke : Fin 3 → J.Edge}
    (ha : ThreeCompletion A s r spoke) (hsr : s ≠ r) (hst : s ≠ t) (hrt : r ≠ t)
    (he : ChainParity (Sum.elim φ spoke)) (hC : Rim A.C b) (u : X) (v : Y)
    (hs : Second b (A.C u).spare) :
    ∃ x y z, OpenTour G s r x ∧ OpenTour G s t y ∧ OpenTour G r t z ∧
      length x + length y + length z ≤ 4 * (Fintype.card V : ℝ) - 6 := by
  obtain ⟨M,hM,hb,hu⟩ := hs.matching h
  obtain ⟨u',hu'⟩ := hC.not_all h hM hb
  obtain ⟨I,inst,p,B,q,hp,hp1,hB,hm,hkq,heq⟩ := prescribed_mass h hM
  have hsave : (A.orient u' v).size φ (B q) = (A.orient u v).size φ (B q) - 2 := by
    have h₁ := (heq _).mpr hu
    have h₂ : B q (A.C u').spare = true := by simpa using mt (heq _).mp hu'
    rw [A.size_eq _ (hB q),A.size_eq _ (hB q)]
    simp only [fee,h₁,h₂,ite_true,Bool.false_eq_true,ite_false]
    ring
  let x (i : I) := if i = q then u' else u
  let O (i : I) := A.orient (x i) v
  let L (i : I) := (O i).size φ (B i)
  have hpoint (i : I) : p i * (3 * L i) =
      p i * (3 * (A.orient u v).size φ (B i)) - (if i = q then 6 * p q else 0) := by
    by_cases hi : i = q
    · subst i; simp [L,O,x,hsave]; ring
    · simp [L,O,x,hi]
  let D (i) (j) := B i (spoke j)
  let m (i) := (O i).matrix φ (B i)
  have ht (i) : (if D i 0 then 1 else 0) + (if D i 1 then 1 else 0) +
      (if D i 2 then 1 else 0) = 2 := ha.pair (x i) v (hB i)
  obtain ⟨k,hk,hle⟩ := Hub.best_three p D L hp hp1 (fun _ => hm _) ht
  have hreal (i : I) (u w : V) (h : ∀ v, (if s = v ∧ D i 0 then 1 else 0) +
      (if r = v ∧ D i 1 then 1 else 0) + (if t = v ∧ D i 2 then 1 else 0) =
      if v = u ∨ v = w then 1 else 0) : OpenTour G u w (m i) :=
    ha.realize _ _ (hB i) u w h
  have on : ∀ i j : Fin 3, i ≠ j → D (k i) j = true := by
    intro i j hij
    have off := hk i
    have h := ht (k i)
    fin_cases i <;> fin_cases j <;> simp at off h hij ⊢ <;> grind
  have pair (u w v : V) (hne : u ≠ w) :
      (if u = v then (1 : ℕ) else 0) + (if w = v then 1 else 0) =
        if v = u ∨ v = w then 1 else 0 := by
    split_ifs <;> grind
  refine ⟨m (k 2),m (k 1),m (k 0),hreal _ _ _ ?_,hreal _ _ _ ?_,hreal _ _ _ ?_,?_⟩
  · intro v
    simpa only [hk 2, on 2 0 (by decide), on 2 1 (by decide), Bool.false_eq_true,
      and_false, and_true, ite_false, add_zero, zero_add] using pair _ _ v hsr
  · intro v
    simpa only [hk 1, on 1 0 (by decide), on 1 2 (by decide), Bool.false_eq_true,
      and_false, and_true, ite_false, add_zero, zero_add] using pair _ _ v hst
  · intro v
    simpa only [hk 0, on 0 1 (by decide), on 0 2 (by decide), Bool.false_eq_true,
      and_false, and_true, ite_false, add_zero, zero_add] using pair _ _ v hrt

  rw [sum_congr rfl (fun i _ => hpoint i),sum_sub_distrib,
    (A.orient u v).mean p B hp1 hm,sum_ite_eq',ite_eq_left (mem_univ _),hkq,
    Fin.sum_univ_three] at hle
  have ev (i) : ∃ m : ℕ, (O i).size φ (B i) = (2 * m : ℕ) := by
    have heven := he.project h (hB i)
    rw [Fintype.sum_sum_type,Fin.sum_univ_three] at heven
    simp only [Sum.elim_inl,Sum.elim_inr] at heven
    refine copy_even _ ?_
    exact (Nat.even_add.mp heven).mpr (by
      change Even ((if D i 0 then 1 else 0) + (if D i 1 then 1 else 0) +
        (if D i 2 then 1 else 0) : ℕ)
      rw [ht]
      decide)
  obtain ⟨a,ha⟩ := ev (k 0)
  obtain ⟨b,hb⟩ := ev (k 1)
  obtain ⟨c,hc⟩ := ev (k 2)
  unfold L at hle
  simp only [m,Order.length_matrix]
  rw [ha,hb,hc] at hle ⊢
  push_cast at hle ⊢
  have hr : (a : ℝ) + b + c + 2 < 2 * Fintype.card V := by linarith
  have hr' : a + b + c + 2 < 2 * Fintype.card V := by exact_mod_cast hr
  have hg : (a : ℝ) + b + c + 3 ≤ 2 * Fintype.card V :=
    by exact_mod_cast (show a + b + c + 3 ≤ 2 * Fintype.card V by omega)
  linarith

end
end Gap.Adaptive

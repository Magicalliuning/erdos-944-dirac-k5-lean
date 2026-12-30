module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Combinatorics.SimpleGraph.Subgraph
public import Mathlib.Data.Set.Card
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.FinCases

@[expose] public section

variable {V : Type*} {G : SimpleGraph V}

namespace SimpleGraph

variable (G) in
/-- A set of edges is critical if deleting them reduces the chromatic number. -/
def IsCriticalEdges (edges : Set (Sym2 V)) : Prop :=
  (G.deleteEdges edges).chromaticNumber < G.chromaticNumber

/--
A set of vertices is critical if deleting them reduces the chromatic number.
-/
def Subgraph.IsCriticalVerts (verts : Set V) (G' : G.Subgraph) : Prop :=
  (G'.deleteVerts verts).coe.chromaticNumber < G'.coe.chromaticNumber

/--
A vertex is critical if deleting it reduces the chromatic number.
-/
def Subgraph.IsCriticalVertex (v : V) (G' : G.Subgraph) : Prop := G'.IsCriticalVerts {v}

variable (G) in
/--
A graph `G` is `k`-critical (or vertex-critical) if its chromatic number is `k`,
and deleting any single vertex reduces the chromatic number.
-/
def IsCritical (k : ℕ) : Prop := G.chromaticNumber = k ∧ ∀ v, (⊤ : G.Subgraph).IsCriticalVertex v

end SimpleGraph

universe u
variable {V : Type u}

namespace Erdos944

open Erdos944

/--
The predicate that graph $G$ with chromatic number $k$ is such that every vertex is critical, yet
every critical set of edges has size $>r$
-/
def SimpleGraph.IsErdos944 (G : SimpleGraph V) (k r : ℕ) : Prop :=  G.IsCritical k ∧
    (∀ (edges : Set (Sym2 V)), G.IsCriticalEdges edges → r < edges.ncard)

end Erdos944

namespace Erdos944DiracK5

open SimpleGraph Erdos944

/-! ### Explicit 17-vertex circulant graph `Cay(ZMod 17, {±1, ±3, ±4, ±5})` -/

private def adj17 (x y : ZMod 17) : Bool :=
  let d := x - y
  d == 1 || d == 3 || d == 4 || d == 5 || d == 12 || d == 13 || d == 14 || d == 16

private lemma adj17_symm : ∀ x y : ZMod 17, adj17 x y = true → adj17 y x = true := by
  decide

private lemma adj17_irrefl : ∀ x : ZMod 17, adj17 x x ≠ true := by
  decide

private def G17 : SimpleGraph (ZMod 17) where
  Adj x y := adj17 x y = true
  symm := ⟨fun x y h => adj17_symm x y h⟩
  loopless := ⟨fun x h => adj17_irrefl x h⟩

private lemma adj17_shift (x y v : ZMod 17) : adj17 (x - v) (y - v) = adj17 x y := by
  simp [adj17, sub_sub_sub_cancel_right]

private def col4 (x : ZMod 17) : Fin 4 :=
  if x == 1 || x == 3 || x == 9 || x == 11 then 0
  else if x == 2 || x == 4 || x == 10 || x == 12 then 1
  else if x == 5 || x == 7 || x == 13 || x == 15 then 2
  else 3

private lemma col4_valid : ∀ x y : ZMod 17, x ≠ 0 → y ≠ 0 → adj17 x y = true → col4 x ≠ col4 y := by
  decide

/-! ### Finite independence checks in `G17` (verified by kernel `decide`) -/

private def nonNbr0 : List (ZMod 17) := [2, 6, 7, 8, 9, 10, 11, 15]

private lemma mem_nonNbr0 : ∀ x : ZMod 17, x ≠ 0 → adj17 0 x ≠ true → x ∈ nonNbr0 := by
  decide

private def hasNoIndep4 : Bool :=
  nonNbr0.all fun a =>
    nonNbr0.all fun b =>
      !(a.val < b.val && !adj17 a b) ||
        nonNbr0.all fun c =>
          !(b.val < c.val && !adj17 a c && !adj17 b c) ||
            nonNbr0.all fun d =>
              !(c.val < d.val && !adj17 a d && !adj17 b d && !adj17 c d)

private lemma hasNoIndep4_true : hasNoIndep4 = true := by
  decide

private lemma no_indep4_nonNbr0 (a b c d : ZMod 17)
    (ha : a ∈ nonNbr0) (hb : b ∈ nonNbr0) (hc : c ∈ nonNbr0) (hd : d ∈ nonNbr0)
    (hab_lt : a.val < b.val) (hbc_lt : b.val < c.val) (hcd_lt : c.val < d.val)
    (hab : adj17 a b ≠ true) (hac : adj17 a c ≠ true) (had : adj17 a d ≠ true)
    (hbc : adj17 b c ≠ true) (hbd : adj17 b d ≠ true) (hcd : adj17 c d ≠ true) :
    False := by
  have h1 := List.all_eq_true.mp hasNoIndep4_true a ha
  have h2 := List.all_eq_true.mp h1 b hb
  have hab_b : adj17 a b = false := Bool.eq_false_iff.mpr hab
  have hac_b : adj17 a c = false := Bool.eq_false_iff.mpr hac
  have had_b : adj17 a d = false := Bool.eq_false_iff.mpr had
  have hbc_b : adj17 b c = false := Bool.eq_false_iff.mpr hbc
  have hbd_b : adj17 b d = false := Bool.eq_false_iff.mpr hbd
  have hcd_b : adj17 c d = false := Bool.eq_false_iff.mpr hcd
  simp only [hab_lt, decide_true, hab_b, Bool.not_false, Bool.and_self, Bool.not_true,
    Bool.false_or] at h2
  have h3 := List.all_eq_true.mp h2 c hc
  simp only [hbc_lt, decide_true, hac_b, hbc_b, Bool.not_false, Bool.and_self, Bool.not_true,
    Bool.false_or] at h3
  have h4 := List.all_eq_true.mp h3 d hd
  simp only [hcd_lt, decide_true, had_b, hbd_b, hcd_b, Bool.not_false, Bool.and_self,
    Bool.not_true] at h4
  exact Bool.false_ne_true h4

private def posDiffs : List (ZMod 17) := [1, 3, 4, 5]

private def commonNonNbr (d : ZMod 17) : List (ZMod 17) :=
  nonNbr0.filter fun x => x != d && !adj17 d x

private lemma mem_commonNonNbr : ∀ d ∈ posDiffs, ∀ x : ZMod 17,
    x ≠ 0 → x ≠ d → adj17 0 x ≠ true → adj17 d x ≠ true → x ∈ commonNonNbr d := by
  decide

private lemma adj17_pos_or_neg : ∀ x y : ZMod 17,
    adj17 x y = true → (y - x ∈ posDiffs ∨ x - y ∈ posDiffs) := by
  decide

private def hasNoIndep3Common : Bool :=
  posDiffs.all fun d =>
    let L := commonNonNbr d
    L.all fun a =>
      L.all fun b =>
        !(a.val < b.val && !adj17 a b) ||
          L.all fun c =>
            !(b.val < c.val && !adj17 a c && !adj17 b c)

private lemma hasNoIndep3Common_true : hasNoIndep3Common = true := by
  decide

private lemma no_indep3_common (d : ZMod 17) (hd : d ∈ posDiffs)
    (a b c : ZMod 17)
    (ha : a ∈ commonNonNbr d) (hb : b ∈ commonNonNbr d) (hc : c ∈ commonNonNbr d)
    (hab_lt : a.val < b.val) (hbc_lt : b.val < c.val)
    (hab : adj17 a b ≠ true) (hac : adj17 a c ≠ true) (hbc : adj17 b c ≠ true) :
    False := by
  have h0 := List.all_eq_true.mp hasNoIndep3Common_true d hd
  have h1 := List.all_eq_true.mp h0 a ha
  have h2 := List.all_eq_true.mp h1 b hb
  have hab_b : adj17 a b = false := Bool.eq_false_iff.mpr hab
  have hac_b : adj17 a c = false := Bool.eq_false_iff.mpr hac
  have hbc_b : adj17 b c = false := Bool.eq_false_iff.mpr hbc
  simp only [hab_lt, decide_true, hab_b, Bool.not_false, Bool.and_self, Bool.not_true,
    Bool.false_or] at h2
  have h3 := List.all_eq_true.mp h2 c hc
  simp only [hbc_lt, decide_true, hac_b, hbc_b, Bool.not_false, Bool.and_self, Bool.not_true] at h3
  exact Bool.false_ne_true h3

/-! ### Extraction of sorted tuples from a `Finset (ZMod 17)` via `Finset.min'` -/

private lemma exists_min_val {S : Finset (ZMod 17)} (hS : S.Nonempty) :
    ∃ a ∈ S, ∀ x ∈ S.erase a, a.val < x.val := by
  let V := S.image ZMod.val
  have hV : V.Nonempty := hS.image _
  let m := V.min' hV
  have hm : m ∈ V := Finset.min'_mem V hV
  obtain ⟨a, haS, ham⟩ := Finset.mem_image.mp hm
  refine ⟨a, haS, fun x hx => ?_⟩
  have hxS : x ∈ S := (Finset.mem_erase.mp hx).2
  have hne : x ≠ a := (Finset.mem_erase.mp hx).1
  have hle : a.val ≤ x.val := by
    rw [ham]
    exact Finset.min'_le V x.val (Finset.mem_image.mpr ⟨x, hxS, rfl⟩)
  exact lt_of_le_of_ne hle (fun h => hne (ZMod.val_injective 17 h.symm))

private lemma exists_three_sorted {S : Finset (ZMod 17)} (hS : 3 ≤ S.card) :
    ∃ a b c : ZMod 17, a ∈ S ∧ b ∈ S ∧ c ∈ S ∧ a.val < b.val ∧ b.val < c.val := by
  obtain ⟨a, ha, ha_min⟩ := exists_min_val (Finset.card_pos.mp (by omega : 0 < S.card))
  have hS1 : 2 ≤ (S.erase a).card := by rw [Finset.card_erase_of_mem ha]; omega
  obtain ⟨b, hb1, hb_min⟩ := exists_min_val (Finset.card_pos.mp (by omega : 0 < (S.erase a).card))
  have hS2 : 1 ≤ ((S.erase a).erase b).card := by rw [Finset.card_erase_of_mem hb1]; omega
  obtain ⟨c, hc2⟩ := Finset.card_pos.mp (by omega : 0 < ((S.erase a).erase b).card)
  have hc1 : c ∈ S.erase a := (Finset.mem_erase.mp hc2).2
  exact ⟨a, b, c, ha, (Finset.mem_erase.mp hb1).2, (Finset.mem_erase.mp hc1).2,
    ha_min b hb1, hb_min c hc2⟩

private lemma exists_four_sorted {S : Finset (ZMod 17)} (hS : 4 ≤ S.card) :
    ∃ a b c d : ZMod 17, a ∈ S ∧ b ∈ S ∧ c ∈ S ∧ d ∈ S ∧
      a.val < b.val ∧ b.val < c.val ∧ c.val < d.val := by
  obtain ⟨a, ha, ha_min⟩ := exists_min_val (Finset.card_pos.mp (by omega : 0 < S.card))
  have hS1 : 3 ≤ (S.erase a).card := by rw [Finset.card_erase_of_mem ha]; omega
  obtain ⟨b, c, d, hb1, hc1, hd1, hbc, hcd⟩ := exists_three_sorted hS1
  exact ⟨a, b, c, d, ha, (Finset.mem_erase.mp hb1).2, (Finset.mem_erase.mp hc1).2,
    (Finset.mem_erase.mp hd1).2, ha_min b hb1, hbc, hcd⟩

/-! ### Core graph properties of `G17` -/

private lemma G17_not_colorable_four_deleteEdge (e : Sym2 (ZMod 17)) :
    ¬ (G17.deleteEdges {e}).Colorable 4 := by
  rintro ⟨c⟩
  have hfive : ∃ k : Fin 4, 5 ≤ (Finset.univ.filter (fun x : ZMod 17 => c x = k)).card := by
    by_contra hlt
    push Not at hlt
    have hsum : (Finset.univ : Finset (ZMod 17)).card =
        ∑ k : Fin 4, (Finset.univ.filter (fun x : ZMod 17 => c x = k)).card :=
      Finset.card_eq_sum_card_fiberwise (fun x _ => Finset.mem_univ (c x))
    have hle : ∑ k : Fin 4, (Finset.univ.filter (fun x : ZMod 17 => c x = k)).card ≤
        ∑ _k : Fin 4, 4 :=
      Finset.sum_le_sum (fun k _ => Nat.le_of_lt_succ (hlt k))
    simp only [Finset.card_univ, ZMod.card, Finset.sum_const, Fintype.card_fin, smul_eq_mul] at hsum hle
    omega
  obtain ⟨k, hk⟩ := hfive
  set S : Finset (ZMod 17) := Finset.univ.filter (fun x : ZMod 17 => c x = k)
  have hS_indep : ∀ x ∈ S, ∀ y ∈ S, s(x, y) ≠ e → adj17 x y ≠ true := by
    intro x hx y hy hne hadj
    have hcx : c x = k := (Finset.mem_filter.mp hx).2
    have hcy : c y = k := (Finset.mem_filter.mp hy).2
    have hdel : (G17.deleteEdges {e}).Adj x y :=
      deleteEdges_adj.mpr ⟨hadj, fun hmem => hne (Set.mem_singleton_iff.mp hmem)⟩
    exact c.valid hdel (hcx.trans hcy.symm)
  by_cases hpair : ∃ u ∈ S, ∃ v ∈ S, adj17 u v = true ∧ s(u, v) = e
  · obtain ⟨u, hu, v, hv, huv, he_eq⟩ := hpair
    have hdir : ∃ u₀ ∈ S, ∃ v₀ ∈ S, v₀ - u₀ ∈ posDiffs ∧ s(u₀, v₀) = e := by
      rcases adj17_pos_or_neg u v huv with h1 | h2
      · exact ⟨u, hu, v, hv, h1, he_eq⟩
      · exact ⟨v, hv, u, hu, h2, by rw [Sym2.eq_swap]; exact he_eq⟩
    obtain ⟨u₀, hu₀, v₀, hv₀, hd_mem, he_uv⟩ := hdir
    set d : ZMod 17 := v₀ - u₀
    have hd_ne0 : d ≠ 0 := by
      intro h0
      have : (0 : ZMod 17) ∈ posDiffs := h0 ▸ hd_mem
      exact absurd this (by decide)
    let S' : Finset (ZMod 17) := S.image (fun x => x - u₀)
    have hS'_card : 5 ≤ S'.card := by
      have hinj : Function.Injective (fun x : ZMod 17 => x - u₀) := fun x y h => sub_left_inj.mp h
      rw [Finset.card_image_of_injective S hinj]
      exact hk
    have h0_mem : (0 : ZMod 17) ∈ S' :=
      Finset.mem_image.mpr ⟨u₀, hu₀, sub_self u₀⟩
    have hd_in_S' : d ∈ S' :=
      Finset.mem_image.mpr ⟨v₀, hv₀, rfl⟩
    let T : Finset (ZMod 17) := (S'.erase 0).erase d
    have hT_card : 3 ≤ T.card := by
      have h1 : (S'.erase 0).card = S'.card - 1 := Finset.card_erase_of_mem h0_mem
      have hd_in_e : d ∈ S'.erase 0 := Finset.mem_erase.mpr ⟨hd_ne0, hd_in_S'⟩
      have h2 : T.card = (S'.erase 0).card - 1 := Finset.card_erase_of_mem hd_in_e
      omega
    have hS'_indep : ∀ x ∈ S', ∀ y ∈ S', s(x, y) ≠ s(0, d) → adj17 x y ≠ true := by
      intro x hx y hy hne hadj
      obtain ⟨x₀, hx₀, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨y₀, hy₀, rfl⟩ := Finset.mem_image.mp hy
      rw [adj17_shift] at hadj
      apply hS_indep x₀ hx₀ y₀ hy₀ ?_ hadj
      intro hEq
      rw [← he_uv, Sym2.eq_iff] at hEq
      apply hne
      rw [Sym2.eq_iff]
      rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨sub_self _, rfl⟩
      · exact Or.inr ⟨rfl, sub_self _⟩
    have hT_sub : ∀ x ∈ T, x ∈ commonNonNbr d := by
      intro x hx
      have hx_ne_d : x ≠ d := (Finset.mem_erase.mp hx).1
      have hx_e0 := (Finset.mem_erase.mp hx).2
      have hx_ne_0 : x ≠ 0 := (Finset.mem_erase.mp hx_e0).1
      have hx_S' : x ∈ S' := (Finset.mem_erase.mp hx_e0).2
      have h0x : adj17 0 x ≠ true := hS'_indep 0 h0_mem x hx_S' (by
        intro hEq; rw [Sym2.eq_iff] at hEq
        rcases hEq with ⟨_, rfl⟩ | ⟨h1, _⟩
        · exact hx_ne_d rfl
        · exact hd_ne0 h1.symm)
      have hdx : adj17 d x ≠ true := hS'_indep d hd_in_S' x hx_S' (by
        intro hEq; rw [Sym2.eq_iff] at hEq
        rcases hEq with ⟨h1, _⟩ | ⟨_, rfl⟩
        · exact hd_ne0 h1
        · exact hx_ne_0 rfl)
      exact mem_commonNonNbr d hd_mem x hx_ne_0 hx_ne_d h0x hdx
    obtain ⟨a, b, c', haT, hbT, hcT, hab_lt, hbc_lt⟩ := exists_three_sorted hT_card
    have hT_to_S' : ∀ x ∈ T, x ∈ S' := fun x hx => (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).2
    have hT_ne0 : ∀ x ∈ T, x ≠ 0 := fun x hx => (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
    have hpair_ne : ∀ x ∈ T, ∀ y ∈ T, s(x, y) ≠ s(0, d) := by
      intro x hx y hy hEq
      rw [Sym2.eq_iff] at hEq
      rcases hEq with ⟨rfl, _⟩ | ⟨_, rfl⟩
      · exact hT_ne0 0 hx rfl
      · exact hT_ne0 0 hy rfl
    exact no_indep3_common d hd_mem a b c'
      (hT_sub a haT) (hT_sub b hbT) (hT_sub c' hcT) hab_lt hbc_lt
      (hS'_indep a (hT_to_S' a haT) b (hT_to_S' b hbT) (hpair_ne a haT b hbT))
      (hS'_indep a (hT_to_S' a haT) c' (hT_to_S' c' hcT) (hpair_ne a haT c' hcT))
      (hS'_indep b (hT_to_S' b hbT) c' (hT_to_S' c' hcT) (hpair_ne b hbT c' hcT))
  · push Not at hpair
    have hS_full : ∀ x ∈ S, ∀ y ∈ S, adj17 x y ≠ true := by
      intro x hx y hy hadj
      exact hS_indep x hx y hy (hpair x hx y hy hadj) hadj
    obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    let S' : Finset (ZMod 17) := S.image (fun x => x - u₀)
    have hS'_card : 5 ≤ S'.card := by
      have hinj : Function.Injective (fun x : ZMod 17 => x - u₀) := fun x y h => sub_left_inj.mp h
      rw [Finset.card_image_of_injective S hinj]
      exact hk
    have h0_mem : (0 : ZMod 17) ∈ S' := Finset.mem_image.mpr ⟨u₀, hu₀, sub_self u₀⟩
    have hS'_full : ∀ x ∈ S', ∀ y ∈ S', adj17 x y ≠ true := by
      intro x hx y hy hadj
      obtain ⟨x₀, hx₀, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨y₀, hy₀, rfl⟩ := Finset.mem_image.mp hy
      rw [adj17_shift] at hadj
      exact hS_full x₀ hx₀ y₀ hy₀ hadj
    let T : Finset (ZMod 17) := S'.erase 0
    have hT_card : 4 ≤ T.card := by
      rw [Finset.card_erase_of_mem h0_mem]; omega
    have hT_sub : ∀ x ∈ T, x ∈ nonNbr0 := fun x hx =>
      mem_nonNbr0 x (Finset.mem_erase.mp hx).1 (hS'_full 0 h0_mem x (Finset.mem_erase.mp hx).2)
    obtain ⟨a, b, c', d, haT, hbT, hcT, hdT, hab_lt, hbc_lt, hcd_lt⟩ := exists_four_sorted hT_card
    have haS := (Finset.mem_erase.mp haT).2
    have hbS := (Finset.mem_erase.mp hbT).2
    have hcS := (Finset.mem_erase.mp hcT).2
    have hdS := (Finset.mem_erase.mp hdT).2
    exact no_indep4_nonNbr0 a b c' d
      (hT_sub a haT) (hT_sub b hbT) (hT_sub c' hcT) (hT_sub d hdT)
      hab_lt hbc_lt hcd_lt
      (hS'_full a haS b hbS) (hS'_full a haS c' hcS) (hS'_full a haS d hdS)
      (hS'_full b hbS c' hcS) (hS'_full b hbS d hdS) (hS'_full c' hcS d hdS)

private lemma G17_not_colorable_four : ¬ G17.Colorable 4 := by
  rintro ⟨c⟩
  apply G17_not_colorable_four_deleteEdge s(0, 0)
  exact ⟨c.comp (Hom.ofLE (deleteEdges_le _))⟩

private lemma G17_colorable_five : G17.Colorable 5 := by
  refine ⟨Coloring.mk (fun x => if x = 0 then (4 : Fin 5) else (col4 x).castSucc) ?_⟩
  intro x y hxy
  by_cases hx : x = 0 <;> by_cases hy : y = 0
  · subst hx; subst hy; exact absurd hxy (G17.loopless.irrefl 0)
  · simp only [hx, hy, ↓reduceIte]
    exact (Fin.castSucc_lt_last _).ne'
  · simp only [hx, hy, ↓reduceIte]
    exact (Fin.castSucc_lt_last _).ne
  · simp only [hx, hy, ↓reduceIte]
    intro heq
    exact col4_valid x y hx hy hxy (Fin.castSucc_injective _ heq)

/-! ### Universe-polymorphic lift to `ULift.{u} (ZMod 17)` -/

theorem k_eq_5_proof :
    ∃ (V : Type u) (G : SimpleGraph V), G.IsErdos944 5 1 := by
  let V : Type u := ULift.{u} (ZMod 17)
  let G : SimpleGraph V := G17.comap ULift.down
  have hcol5 : G.Colorable 5 := by
    obtain ⟨c⟩ := G17_colorable_five
    exact ⟨c.comp (Hom.comap ULift.down G17)⟩
  have hnot4 : ¬ G.Colorable 4 := by
    intro ⟨c⟩
    apply G17_not_colorable_four
    refine ⟨Coloring.mk (fun x => c (ULift.up x)) ?_⟩
    intro x y hxy
    exact c.valid hxy
  have hchi : G.chromaticNumber = 5 := by
    apply le_antisymm
    · exact chromaticNumber_le_iff_colorable.mpr hcol5
    · by_contra hlt
      push Not at hlt
      have hle4 : G.chromaticNumber ≤ (4 : ℕ) := Order.le_of_lt_add_one hlt
      exact hnot4 (chromaticNumber_le_iff_colorable.mp hle4)
  refine ⟨V, G, ⟨hchi, ?_⟩, ?_⟩
  · intro v
    dsimp [Subgraph.IsCriticalVertex, Subgraph.IsCriticalVerts]
    have htop_chi : (⊤ : G.Subgraph).coe.chromaticNumber = 5 := by
      have hiso : (⊤ : G.Subgraph).coe ≃g G := Subgraph.topIso (G := G)
      apply le_antisymm
      · obtain ⟨c⟩ := hcol5
        exact chromaticNumber_le_iff_colorable.mpr ⟨c.comp hiso.toHom⟩
      · by_contra hlt
        push Not at hlt
        have hle4 : (⊤ : G.Subgraph).coe.chromaticNumber ≤ (4 : ℕ) := Order.le_of_lt_add_one hlt
        obtain ⟨c⟩ := chromaticNumber_le_iff_colorable.mp hle4
        exact hnot4 ⟨c.comp hiso.symm.toHom⟩
    rw [htop_chi]
    have hdel4 : ((⊤ : G.Subgraph).deleteVerts {v}).coe.Colorable 4 := by
      refine ⟨Coloring.mk (fun x => col4 (x.1.down - v.down)) ?_⟩
      intro x y hxy
      have hx_ne : x.1.down - v.down ≠ 0 := by
        intro h0
        have : x.1 = v := ULift.ext (sub_eq_zero.mp h0)
        exact x.2.2 this
      have hy_ne : y.1.down - v.down ≠ 0 := by
        intro h0
        have : y.1 = v := ULift.ext (sub_eq_zero.mp h0)
        exact y.2.2 this
      have hxy' := Subgraph.deleteVerts_adj.mp hxy
      have hadj : adj17 (x.1.down - v.down) (y.1.down - v.down) = true := by
        rw [adj17_shift]
        exact hxy'.2.2.2.2
      exact col4_valid _ _ hx_ne hy_ne hadj
    have hle4 : ((⊤ : G.Subgraph).deleteVerts {v}).coe.chromaticNumber ≤ (4 : ℕ) :=
      chromaticNumber_le_iff_colorable.mpr hdel4
    exact lt_of_le_of_lt hle4 (by decide)
  · intro edges hcrit
    dsimp [IsCriticalEdges] at hcrit
    rw [hchi] at hcrit
    have hdel4 : (G.deleteEdges edges).Colorable 4 :=
      chromaticNumber_le_iff_colorable.mp (Order.le_of_lt_add_one hcrit)
    by_contra hle1
    push Not at hle1
    have hfin : edges.Finite := Set.toFinite edges
    by_cases hempty : edges = ∅
    · subst hempty
      rw [deleteEdges_empty] at hdel4
      exact hnot4 hdel4
    · have hpos : 0 < edges.ncard := (Set.ncard_pos hfin).mpr (Set.nonempty_iff_ne_empty.mpr hempty)
      have hone : edges.ncard = 1 := by omega
      obtain ⟨e, rfl⟩ := (Set.ncard_eq_one (s := edges)).mp hone
      obtain ⟨c⟩ := hdel4
      apply G17_not_colorable_four_deleteEdge (e.map ULift.down)
      refine ⟨Coloring.mk (fun x => c (ULift.up x)) ?_⟩
      intro x y hxy
      rw [deleteEdges_adj] at hxy
      apply c.valid
      rw [deleteEdges_adj]
      refine ⟨hxy.1, ?_⟩
      intro hmem
      apply hxy.2
      have heq : s(ULift.up x, ULift.up y) = e := Set.mem_singleton_iff.mp hmem
      have hmap := congrArg (Sym2.map ULift.down) heq
      simpa using hmap

end Erdos944DiracK5

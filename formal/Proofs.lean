import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Reusing failure records after a new skill

The statements and checks below use no external certificates.
See README.md for the theorem map and exact scope of each result.
-/

section

/-!
# How much of a failure table must survive a change of skill?

The specification comes first. There are two actions. The public data are
fixed before choosing the private table. A decoder sees only a fixed-size
message and the new skill. An action at the tolerance boundary is legal.
-/

set_option autoImplicit false

namespace FailureRecords

open Finset

/-! ## Specifications -/

def Good {X Q M : Type} (score : X → Q → Bool → ℝ) (ε : ℝ)
    (enc : X → M) (dec : M → Q → Bool) : Prop :=
  ∀ x v a, score x v a ≤ score x v (dec (enc x) v) + ε

def Conflict {X Q : Type} (score : X → Q → Bool → ℝ) (ε : ℝ) (x y : X) : Prop :=
  ∃ v, score x v false + ε < score x v true ∧
       score y v true + ε < score y v false

def DecisionClaim : Prop :=
  ∀ {X Q M : Type} (score : X → Q → Bool → ℝ) (ε : ℝ), 0 ≤ ε →
  ∀ enc : X → M, (∃ dec, Good score ε enc dec) ↔
    ∀ x y, enc x = enc y → ¬ Conflict score ε x y

abbrev Table (J : Type) := Bool → J → ℕ

def Admissible {J : Type} [Fintype J] (r : ℕ) (capacity : J → ℕ)
    (F : Table J) : Prop :=
  (∀ a, ∑ j, F a j = r) ∧ (∀ j, F false j + F true j = capacity j)

/-- Both actions have the same public success count and exposure.
    A skill rescues precisely the states in S. -/
noncomputable def value {J : Type} (s r : ℕ) (F : Table J) (S : Finset J)
    (a : Bool) : ℝ :=
  ((s : ℝ) + ∑ j ∈ S, (F a j : ℝ)) / (↑s + ↑r)

def Solves {J : Type} [Fintype J] {b : ℕ} (s r k : ℕ) (capacity : J → ℕ)
    (ε : ℝ) (enc : Table J → Fin (2 ^ b))
    (dec : Fin (2 ^ b) → Finset J → Bool) : Prop :=
  ∀ F, Admissible r capacity F →
    ∀ S : Finset J, S.card ≤ k → ∀ a,
      value s r F S a ≤ value s r F S (dec (enc F) S) + ε

def Covers {A : Type} (w : A → ℕ) (L u : ℕ) : Prop :=
  ∀ n : ℕ, n < L → ∃ S : Finset A, S.card ≤ u ∧ ∑ a ∈ S, w a = n

def Separated {I : Type} {m q : ℕ} (code : I → Fin m → Fin q) (t : ℕ) : Prop :=
  ∀ x y, x ≠ y → t ≤ #{i | code x i ≠ code y i}

/-- A pair of state labels per variable, a pair per anchor, and one padding state. -/
abbrev States (m : ℕ) (A : Type) := Option ((Fin m ⊕ A) × Bool)

def publicCap {A : Type} {m : ℕ} (w : A → ℕ) (q h P : ℕ) : States m A → ℕ
  | none => P + P
  | some (.inl _, _) => 2 * h * q
  | some (.inr a, _) => h * w a

def failures {A : Type} [Fintype A] (m q h P : ℕ) (w : A → ℕ) : ℕ :=
  P + m * (2 * h * q) + h * ∑ a, w a

def PackingClaim : Prop :=
  ∀ {I A : Type} [Fintype I] [Fintype A]
    {s m q t h P b u k : ℕ} (w : A → ℕ) (code : I → Fin m → Fin q) (ε : ℝ),
    Separated code t → Covers w (2 * t * q) u → t + u ≤ k → 0 < t →
    0 ≤ ε → 0 < s + failures m q h P w →
    ε * (↑s + ↑(failures m q h P w)) < (h : ℝ) * t →
    ∀ (enc : Table (States m A) → Fin (2 ^ b))
      (dec : Fin (2 ^ b) → Finset (States m A) → Bool),
      Solves s (failures m q h P w) k (publicCap w q h P) ε enc dec →
      Fintype.card I ≤ 2 ^ b

/-! ## Two actions and strict conflicts -/

theorem decision : DecisionClaim := by
  classical
  intro X Q M score ε hε enc
  constructor
  · rintro ⟨d, hd⟩ x y he ⟨v, hx, hy⟩
    have ht := hd x v true
    have hf := hd y v false
    rw [← he] at hf
    cases e : d (enc x) v with
    | false => rw [e] at ht; exact (not_lt.mpr ht) hx
    | true => rw [e] at hf; exact (not_lt.mpr hf) hy
  · intro hc
    let needs (z : M) (v : Q) :=
      ∃ x, enc x = z ∧ score x v false + ε < score x v true
    refine ⟨fun z v => if needs z v then true else false, ?_⟩
    intro x v a
    change score x v a ≤ score x v (if needs (enc x) v then true else false) + ε
    by_cases hn : needs (enc x) v
    · rw [if_pos hn]
      cases a with
      | true => exact le_add_of_nonneg_right hε
      | false =>
        obtain ⟨y, he, hy⟩ := hn
        exact le_of_not_gt (fun hx => hc y x he ⟨v, hy, hx⟩)
    · rw [if_neg hn]
      cases a with
      | false => exact le_add_of_nonneg_right hε
      | true => exact le_of_not_gt (fun hx => hn ⟨x, rfl, hx⟩)

/-- At equality even opposite preferences can share an empty message. -/
theorem boundary (ε : ℝ) (hε : 0 ≤ ε) :
    Good (fun x (_ : Unit) a => if x = a then ε else 0)
      ε (fun _ => ()) (fun _ _ => false) := by
  intro x v a
  cases x <;> cases a <;> simp [hε]

/-! ## Fixed public margins -/

variable {I A : Type} {m q t h P u k b s : ℕ}

def paired (w : A → ℕ) (h P : ℕ) (x : Fin m → Fin q) : Table (States m A)
  | _, none => P
  | a, some (.inl i, pos) =>
    if a = pos then h * (q + (x i).val) else h * (q - (x i).val)
  | a, some (.inr j, pos) => if a = pos then h * w j else 0

lemma split_counts (x : Fin q) (h : ℕ) :
    h * (q + x.val) + h * (q - x.val) = 2 * h * q := by
  rw [← Nat.mul_add, show q + x.val + (q - x.val) = 2 * q by omega]
  ring

theorem margins [Fintype A] (w : A → ℕ) (x : Fin m → Fin q) (h P : ℕ) :
    Admissible (failures m q h P w) (publicCap w q h P) (paired w h P x) := by
  constructor
  · intro a
    rw [Fintype.sum_option, Fintype.sum_prod_type, Fintype.sum_sum_type]
    have hx (i : Fin m) :
        ∑ d : Bool, paired w h P x a (some (.inl i, d)) = 2 * h * q := by
      cases a <;> simp [paired]
      · rw [Nat.add_comm]; exact split_counts _ _
      · exact split_counts _ _
    have hw (j : A) :
        ∑ d : Bool, paired w h P x a (some (.inr j, d)) = h * w j := by
      cases a <;> simp [paired]
    simp only [hx, hw, sum_const, card_univ, Fintype.card_fin,
      smul_eq_mul, ← mul_sum, failures, Nat.add_assoc]
    rfl
  · rintro (_ | ⟨i | j, d⟩)
    · rfl
    · cases d
      · simpa [paired, publicCap] using split_counts (x i) h
      · simpa [paired, publicCap, Nat.add_comm] using split_counts (x i) h
    · cases d <;> simp [paired, publicCap]

theorem state_count [Fintype A] :
    Fintype.card (States m A) = 2 * m + 2 * Fintype.card A + 1 := by
  simp [States, Fintype.card_prod]
  ring

/-! ## Choosing one variable column from each of t disjoint pairs -/

def signed (d : Bool) (n : ℕ) : ℤ := if d then (n : ℤ) else -(n : ℤ)

def orientation (x y : Fin m → Fin q) (i : Fin m) : Bool :=
  decide ((y i).val < (x i).val)

def signal (T : Finset (Fin m)) (d : Fin m → Bool) (x : Fin m → Fin q) : ℤ :=
  ∑ i ∈ T, signed (d i) (2 * (x i).val)

def midpoint (T : Finset (Fin m)) (d : Fin m → Bool)
    (x y : Fin m → Fin q) : ℤ :=
  ∑ i ∈ T, signed (d i) ((x i).val + (y i).val)

lemma orient_one (x y : Fin q) (hxy : x ≠ y) :
    let d := decide (y.val < x.val)
    let z := signed d (x.val + y.val)
    z + 1 ≤ signed d (2 * x.val) ∧
    signed d (2 * y.val) + 1 ≤ z ∧
    -(↑(2 * q) : ℤ) + 1 ≤ z ∧ z + 1 ≤ ↑(2 * q) := by
  by_cases h : y.val < x.val <;> simp [signed, h] <;> omega

private lemma intSum_le {J : Type} {s : Finset J} {f g : J → ℤ}
    (h : ∀ i ∈ s, f i ≤ g i) : ∑ i ∈ s, f i ≤ ∑ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact add_le_add (h i (mem_insert_self _ _))
      (ih fun j hj => h j (mem_insert_of_mem hj))

private lemma natSum_le {J : Type} {s : Finset J} {f g : J → ℕ}
    (h : ∀ i ∈ s, f i ≤ g i) : ∑ i ∈ s, f i ≤ ∑ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact Nat.add_le_add (h i (mem_insert_self _ _))
      (ih fun j hj => h j (mem_insert_of_mem hj))

private lemma absBound {z : ℤ} {r t : ℕ} (ht : 0 < t)
    (hl : -(r : ℤ) + t ≤ z) (hr : z + t ≤ (r : ℤ)) : z.natAbs < r := by
  omega

theorem orient_many (x y : Fin m → Fin q) (T : Finset (Fin m))
    (hT : ∀ i ∈ T, x i ≠ y i) (hc : T.card = t) (ht : 0 < t) :
    let d := orientation x y
    let z := midpoint T d x y
    z + t ≤ signal T d x ∧ signal T d y + t ≤ z ∧ z.natAbs < 2 * t * q := by
  have hx := intSum_le (s := T)
    (fun i hi => (orient_one (x i) (y i) (hT i hi)).1)
  have hy := intSum_le (s := T)
    (fun i hi => (orient_one (x i) (y i) (hT i hi)).2.1)
  have hl := intSum_le (s := T)
    (fun i hi => (orient_one (x i) (y i) (hT i hi)).2.2.1)
  have hr := intSum_le (s := T)
    (fun i hi => (orient_one (x i) (y i) (hT i hi)).2.2.2)
  simp only [sum_add_distrib] at hx hy hl hr
  simp only [sum_const, hc, nsmul_eq_mul,
    mul_one] at hx hy hl hr
  refine ⟨hx, hy, ?_⟩
  have he : (↑t : ℤ) * ↑(2 * q) = ↑(2 * t * q) := by push_cast; ring
  rw [mul_neg, he] at hl
  rw [he] at hr
  exact absBound ht hl hr

def varLabel (d : Fin m → Bool) (i : Fin m) : States m A := some (.inl i, d i)

def anchorLabel (e : Bool) (a : A) : States m A := some (.inr a, e)

def gap {J : Type} (F : Table J) (j : J) : ℤ :=
  (F true j : ℤ) - (F false j : ℤ)

lemma var_gap (w : A → ℕ) (h P : ℕ) (x : Fin m → Fin q)
    (d : Fin m → Bool) (i : Fin m) :
    gap (paired w h P x) (varLabel d i) = h * signed (d i) (2 * (x i).val) := by
  have hi := (x i).isLt.le
  cases he : d i <;> simp [gap, paired, varLabel, signed, he, Int.natCast_sub hi] <;> ring

lemma anchor_gap (w : A → ℕ) (h P : ℕ) (x : Fin m → Fin q)
    (e : Bool) (a : A) :
    gap (paired w h P x) (anchorLabel e a) = h * signed e (w a) := by
  cases e <;> simp [gap, paired, anchorLabel, signed]

lemma cancel (w : A → ℕ) (V : Finset A) (z : ℤ)
    (hV : ∑ a ∈ V, w a = z.natAbs) :
    ∑ a ∈ V, signed (decide (z ≤ 0)) (w a) = -z := by
  by_cases he : z ≤ 0
  · simp only [signed, he, decide_true, if_true, ← Nat.cast_sum, hV]
    omega
  · simp only [signed, he, decide_false, Bool.false_eq_true, if_false,
      sum_neg_distrib, ← Nat.cast_sum, hV]
    omega

/-- One common skill, chosen without revealing either table to the decoder. -/
theorem query (w : A → ℕ) (T : Finset (Fin m)) (d : Fin m → Bool)
    (z : ℤ) (V : Finset A) (hV : ∑ a ∈ V, w a = z.natAbs)
    (q h P : ℕ) :
    ∃ S : Finset (States m A), S.card ≤ T.card + V.card ∧
      ∀ x : Fin m → Fin q,
        ∑ j ∈ S, gap (paired w h P x) j = (h : ℤ) * (signal T d x - z) := by
  classical
  let e := decide (z ≤ 0)
  let X := T.image (varLabel (A := A) d)
  let Y := V.image (anchorLabel (m := m) e)
  have hdis : Disjoint X Y := by
    rw [disjoint_left]
    intro j hx hy
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    obtain ⟨a, _, ha⟩ := mem_image.mp hy
    simp [varLabel, anchorLabel] at ha
  have hinx : Function.Injective (varLabel (A := A) d) := by
    intro i j he
    exact (by simpa [varLabel] using he : i = j ∧ d i = d j).1
  have hiny : Function.Injective (anchorLabel (m := m) (A := A) e) := by
    intro a a' he
    simpa [anchorLabel] using he
  refine ⟨X ∪ Y, ?_, ?_⟩
  · exact (card_union_le X Y).trans (Nat.add_le_add card_image_le card_image_le)
  · intro x
    rw [sum_union hdis, sum_image hinx.injOn, sum_image hiny.injOn]
    simp only [var_gap, anchor_gap, ← mul_sum, e, cancel w V z hV, signal]
    ring

/-! ## The bridge back to empirical values -/

theorem strict_wins {J : Type} (F : Table J) (S : Finset J)
    (s r : ℕ) (hN : 0 < s + r) (ε : ℝ) (hε : ε * (↑s + ↑r) < (h : ℝ) * t)
    (wp : Bool) (hg : (↑h : ℤ) * t ≤
      ∑ j ∈ S, ((F wp j : ℤ) - F (!wp) j)) :
    value s r F S (!wp) + ε < value s r F S wp := by
  have hd : (0 : ℝ) < ↑s + ↑r := by exact_mod_cast hN
  have hr :
      (↑h : ℝ) * t ≤ ∑ j ∈ S, ((F wp j : ℝ) - F (!wp) j) := by
    exact_mod_cast hg
  rw [sum_sub_distrib] at hr
  rw [add_comm, ← lt_sub_iff_add_lt, value, value, ← sub_div, lt_div_iff₀ hd]
  linarith

theorem separation [Fintype A] (w : A → ℕ) (hw : Covers w (2 * t * q) u)
    (ht : 0 < t) (x y : Fin m → Fin q)
    (hxy : t ≤ #{i | x i ≠ y i}) (s h P : ℕ) (ε : ℝ)
    (hN : 0 < s + failures m q h P w)
    (hε : ε * (↑s + ↑(failures m q h P w)) < (h : ℝ) * t) :
    ∃ S : Finset (States m A), S.card ≤ t + u ∧
      value s (failures m q h P w) (paired w h P x) S false + ε <
        value s (failures m q h P w) (paired w h P x) S true ∧
      value s (failures m q h P w) (paired w h P y) S true + ε <
        value s (failures m q h P w) (paired w h P y) S false := by
  obtain ⟨T, hT, hc⟩ := exists_subset_card_eq hxy
  have hd (i) (hi : i ∈ T) := (mem_filter.mp (hT hi)).2
  let d := orientation x y
  let z := midpoint T d x y
  obtain ⟨hx, hy, hz⟩ := orient_many x y T hd hc ht
  obtain ⟨V, hVc, hV⟩ := hw z.natAbs hz
  obtain ⟨S, hS, hs⟩ := query w T d z V hV q h P
  refine ⟨S, hS.trans (Nat.add_le_add hc.le hVc), ?_, ?_⟩
  · apply strict_wins _ _ _ _ hN ε hε true
    change (↑h : ℤ) * t ≤ ∑ j ∈ S, gap (paired w h P x) j
    rw [hs x]
    exact mul_le_mul_of_nonneg_left (le_sub_iff_add_le'.mpr hx) (by simp)
  · apply strict_wins _ _ _ _ hN ε hε false
    have hneg :
        (∑ j ∈ S, ((paired w h P y false j : ℤ) - paired w h P y true j)) =
        -(∑ j ∈ S, gap (paired w h P y) j) := by
      simp [gap, sum_sub_distrib]
    change (↑h : ℤ) * t ≤ ∑ j ∈ S, ((paired w h P y false j : ℤ) - paired w h P y true j)
    rw [hneg, hs y, ← mul_neg, neg_sub]
    exact mul_le_mul_of_nonneg_left (le_sub_iff_add_le'.mpr hy) (by simp)

theorem packing : PackingClaim := by
  intro I A fi fa s m q t h P b u k w code ε sep cover hk ht _hε hN herr enc dec ok
  let table := fun i => paired w h P (code i)
  have inj : Function.Injective (fun i => enc (table i)) := by
    intro x y he
    by_contra hne
    obtain ⟨S, hSc, hx, hy⟩ :=
      separation w cover ht (code x) (code y) (sep x y hne) s h P ε hN herr
    have ax := ok _ (margins w (code x) h P) S (hSc.trans hk) true
    have ay := ok _ (margins w (code y) h P) S (hSc.trans hk) false
    change enc (paired w h P (code x)) = enc (paired w h P (code y)) at he
    rw [← he] at ay
    cases e : dec (enc (paired w h P (code x))) S with
    | false => rw [e] at ax; exact (not_lt.mpr ax) hx
    | true => rw [e] at ay; exact (not_lt.mpr ay) hy
  simpa using Fintype.card_le_of_injective _ inj

theorem acceptedDecision : DecisionClaim := decision
theorem acceptedPacking : PackingClaim := packing

#print axioms acceptedDecision
#print axioms boundary
#print axioms margins
#print axioms state_count
#print axioms separation
#print axioms acceptedPacking

/-! ## Explicit anchor banks

A bank lists nonnegative integer weights. A query may choose any subset of
labels. Distinct labels may have the same weight. Every label uses two states
and its weight times h failures in each row.
-/

structure Bank where
  Label : Type
  finite : Fintype Label
  weight : Label → ℕ

attribute [instance] Bank.finite

namespace Bank

def labels (b : Bank) := Fintype.card b.Label
def cost (b : Bank) := ∑ i, b.weight i

abbrev join (a b : Bank) : Bank :=
  ⟨a.Label ⊕ b.Label, inferInstance, Sum.elim a.weight b.weight⟩

theorem labels_join (a b : Bank) : (a.join b).labels = a.labels + b.labels := by
  change Fintype.card (a.Label ⊕ b.Label) = Fintype.card a.Label + Fintype.card b.Label
  exact Fintype.card_sum

theorem cost_join (a b : Bank) : (a.join b).cost = a.cost + b.cost := by
  change (∑ i : a.Label ⊕ b.Label, Sum.elim a.weight b.weight i) = _
  rw [Fintype.sum_sum_type]
  rfl

theorem represents_join (a b : Bank) {n m u v : ℕ}
    (ha : ∃ T : Finset a.Label, T.card ≤ u ∧ ∑ i ∈ T, a.weight i = n)
    (hb : ∃ V : Finset b.Label, V.card ≤ v ∧ ∑ i ∈ V, b.weight i = m) :
    ∃ S : Finset (a.join b).Label, S.card ≤ u + v ∧
      ∑ i ∈ S, (a.join b).weight i = n + m := by
  classical
  obtain ⟨T, hT, ht⟩ := ha
  obtain ⟨V, hV, hv⟩ := hb
  let X := T.image (Sum.inl : a.Label → a.Label ⊕ b.Label)
  let Y := V.image (Sum.inr : b.Label → a.Label ⊕ b.Label)
  have hdis : Disjoint X Y := by
    rw [disjoint_left]
    intro i hx hy
    obtain ⟨j, _, rfl⟩ := mem_image.mp hx
    obtain ⟨j', _, he⟩ := mem_image.mp hy
    cases he
  change ∃ S : Finset (a.Label ⊕ b.Label), S.card ≤ u + v ∧
      ∑ i ∈ S, Sum.elim a.weight b.weight i = n + m
  refine ⟨X ∪ Y, ?_, ?_⟩
  · exact (card_union_le X Y).trans
      (Nat.add_le_add (card_image_le.trans hT) (card_image_le.trans hV))
  · rw [sum_union hdis, sum_image Sum.inl_injective.injOn, sum_image Sum.inr_injective.injOn]
    exact congrArg₂ Nat.add ht hv

/-- A single symbol represents any one of 0, r, ..., m r with at most one pick. -/
abbrev digit (m r : ℕ) : Bank := ⟨Fin m, inferInstance, fun i => (i.val + 1) * r⟩

theorem use_digit (m r i : ℕ) (hi : i ≤ m) :
    ∃ S : Finset (digit m r).Label, S.card ≤ 1 ∧
      ∑ j ∈ S, (digit m r).weight j = i * r := by
  cases i with
  | zero => exact ⟨∅, by simp⟩
  | succ i =>
    let j : Fin m := ⟨i, hi⟩
    change ∃ S : Finset (Fin m), S.card ≤ 1 ∧ ∑ j ∈ S, (j.val + 1) * r = (i + 1) * r
    exact ⟨{j}, by simp [j]⟩

theorem digit_cost (m r : ℕ) : 2 * (digit m r).cost = m * (m + 1) * r := by
  change 2 * (∑ j : Fin m, (j.val + 1) * r) = m * (m + 1) * r
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.mul_add 2]
    rw [ih]
    ring

def full (B : ℕ) : ℕ → Bank
  | 0 => digit 0 1
  | p + 1 => (full B p).join (digit (B - 1) (B ^ p))

theorem full_labels (B p : ℕ) : (full B p).labels = p * (B - 1) := by
  induction p with
  | zero => simp [full, digit, labels]
  | succ p ih =>
    rw [full, labels_join, ih, Nat.succ_mul]
    rw [show (digit (B - 1) (B ^ p)).labels = B - 1 from Fintype.card_fin _]

theorem full_cost (B p : ℕ) (hB : 0 < B) :
    2 * (full B p).cost + B = B * B ^ p := by
  induction p with
  | zero => simp [full, digit, cost]
  | succ p ih =>
    rw [full, cost_join, Nat.mul_add, digit_cost, Nat.sub_add_cancel hB,
      pow_succ]
    have hm : (B - 1) * B * B ^ p + B * B ^ p = B * (B ^ p * B) := by
      calc
        _ = (B - 1 + 1) * B * B ^ p := by ring
        _ = _ := by rw [Nat.sub_add_cancel hB]; ring
    omega

theorem add_digit (a : Bank) {L u : ℕ} (h : Covers a.weight L u) (hL : 0 < L)
    (m : ℕ) :
    Covers (a.join (digit m L)).weight ((m + 1) * L) (u + 1) := by
  intro n hn
  have hm : n / L ≤ m := Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hL).mpr hn)
  have v := represents_join a (digit m L) (h (n % L) (Nat.mod_lt _ hL))
    (use_digit m L (n / L) hm)
  rwa [Nat.mul_comm (n / L), Nat.mod_add_div] at v

theorem full_cover (B p : ℕ) (hB : 0 < B) : Covers (full B p).weight (B ^ p) p := by
  induction p with
  | zero =>
    intro n hn
    have he : n = 0 := by simp at hn; omega
    exact ⟨∅, by simp [he]⟩
  | succ p ih =>
    simpa only [full, pow_succ', Nat.sub_add_cancel hB] using
      add_digit (full B p) ih (Nat.pow_pos hB) (B - 1)

/-- The leading digit can be truncated when q lies far below B^p. -/
theorem fine (B p q : ℕ) (hB : 0 < B) (hq : 0 < q) (hp : q ≤ B ^ p) :
    ∃ a : Bank, a.labels ≤ p * (B - 1) ∧ a.cost ≤ B * (q - 1) ∧
      Covers a.weight q p := by
  induction p with
  | zero =>
    have he : q = 1 := by simp at hp; omega
    subst q
    exact ⟨digit 0 1, by simp [digit, labels], by simp [digit, cost],
      by simpa [full] using full_cover B 0 hB⟩
  | succ p ih =>
    by_cases hsmall : q ≤ B ^ p
    · obtain ⟨a, ha, hc, hw⟩ := ih hsmall
      refine ⟨a, ?_, hc, ?_⟩
      · rw [Nat.succ_mul]; omega
      · intro n hn
        obtain ⟨T, ht, hT⟩ := hw n hn
        exact ⟨T, by omega, hT⟩
    let m := (q - 1) / B ^ p
    have hL : 0 < B ^ p := Nat.pow_pos hB
    have hm : m < B := by
      apply (Nat.div_lt_iff_lt_mul hL).mpr
      rw [pow_succ'] at hp
      omega
    have hq' : q ≤ (m + 1) * B ^ p := by
      have hn : (q - 1) / B ^ p < m + 1 := Nat.lt_succ_self _
      have := (Nat.div_lt_iff_lt_mul hL).mp hn
      omega
    refine ⟨(full B p).join (digit m (B ^ p)), ?_, ?_, ?_⟩
    · rw [labels_join, full_labels, Nat.succ_mul]
      have he : (digit m (B ^ p)).labels = m := Fintype.card_fin _
      omega
    · have hlo := full_cost B p hB
      have h1 : B * B ^ p ≤ B * (q - 1) := Nat.mul_le_mul_left _ (by omega)
      have h2 : m * (m + 1) * B ^ p ≤ B * (q - 1) := by
        rw [Nat.mul_comm m, Nat.mul_assoc]
        exact Nat.mul_le_mul hm (Nat.div_mul_le_self _ _)
      rw [cost_join]
      have h3 := digit_cost m (B ^ p)
      omega
    · intro n hn
      exact add_digit _ (full_cover B p hB) hL m n (hn.trans_le hq')

abbrev coarse (t q : ℕ) : Bank := ⟨Fin (2 * t), inferInstance, fun _ => q⟩

/-- The final anchor count, cost, and query budget hold for the same bank. -/
theorem radix (B p q t : ℕ) (hB : 0 < B) (hq : 0 < q) (hp : q ≤ B ^ p) :
    ∃ a : Bank, a.labels ≤ p * (B - 1) + 2 * t ∧
      a.cost ≤ B * (q - 1) + 2 * t * q ∧
      Covers a.weight (2 * t * q) (p + (2 * t - 1)) := by
  obtain ⟨a, ha, hc, hw⟩ := fine B p q hB hq hp
  refine ⟨a.join (coarse t q), ?_, ?_, ?_⟩
  · rw [labels_join]
    exact Nat.add_le_add ha (Fintype.card_fin _).le
  · rw [cost_join]
    exact Nat.add_le_add hc (by change (∑ _ : Fin (2 * t), q) ≤ _; simp)
  · intro n hn
    have hn' : n / q < 2 * t := (Nat.div_lt_iff_lt_mul hq).mpr hn
    have hs : n / q ≤ (univ : Finset (Fin (2 * t))).card := by simpa using hn'.le
    obtain ⟨V, _, hV⟩ := exists_subset_card_eq hs
    have hco :
        ∃ S : Finset (coarse t q).Label, S.card ≤ 2 * t - 1 ∧
          ∑ i ∈ S, (coarse t q).weight i = n / q * q := by
      refine ⟨V, ?_, ?_⟩
      · change V.card ≤ 2 * t - 1
        omega
      · change ∑ _i ∈ V, q = n / q * q
        simp [hV]
    have v := represents_join a (coarse t q) (hw _ (Nat.mod_lt n hq)) hco
    rwa [Nat.mul_comm (n / q), Nat.mod_add_div] at v

theorem one_pick (L : ℕ) : Covers (digit (L - 1) 1).weight L 1 := by
  intro n hn
  simpa using use_digit (L - 1) 1 n (by omega)

end Bank

/-- At support two a full grid already embeds. -/
theorem grid (s m q h P b : ℕ) (ε : ℝ) (hε : 0 ≤ ε) :
    let w := (Bank.digit (2 * q - 1) 1).weight
    let r := failures m q h P w
    0 < s + r → ε * (↑s + ↑r) < (h : ℝ) →
    ∀ (enc : Table (States m (Bank.digit (2 * q - 1) 1).Label) → Fin (2 ^ b))
      (dec : Fin (2 ^ b) → Finset (States m (Bank.digit (2 * q - 1) 1).Label) → Bool),
      Solves s r 2 (publicCap w q h P) ε enc dec → q ^ m ≤ 2 ^ b := by
  intro w r hN hgap enc dec ok
  have hs : Separated (fun x : Fin m → Fin q => x) 1 := by
    intro x y hne
    have hx : ∃ i, x i ≠ y i := by
      by_contra hn
      exact hne (funext fun i => Classical.byContradiction fun he => hn ⟨i, he⟩)
    obtain ⟨i, hi⟩ := hx
    exact card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  have hh : Covers w (2 * 1 * q) 1 := by simpa [w] using Bank.one_pick (2 * q)
  have hp := packing (h := h) (P := P) (s := s) w _ ε hs hh
    (by decide : 1 + 1 ≤ 2) (by decide) hε hN (by simpa using hgap) enc dec ok
  simpa [Fintype.card_fun] using hp

#print axioms Bank.radix
#print axioms grid

/-! ## A finite q-ary code size bound via a weighted covering argument -/

abbrev Word (m q : ℕ) := Fin m → Fin q

def distance (x y : Word m q) := #{i | x i ≠ y i}

def apart (t : ℕ) (C : Finset (Word m q)) :=
  ∀ x ∈ C, ∀ y ∈ C, x ≠ y → t ≤ distance x y

lemma maximal_code (m q t : ℕ) (ht : 0 < t) :
    ∃ C : Finset (Word m q), apart t C ∧ ∀ y, ∃ x ∈ C, distance x y < t := by
  classical
  let F := ((univ : Finset (Word m q)).powerset).filter (apart t)
  have hn : F.Nonempty := ⟨∅, by simp [F, apart]⟩
  obtain ⟨C, hC, hm⟩ := exists_max_image F Finset.card hn
  have he := (mem_filter.mp hC).2
  refine ⟨C, he, fun y => ?_⟩
  by_contra hc
  have hy (x) (hx : x ∈ C) : t ≤ distance x y :=
    le_of_not_gt (fun hlt => hc ⟨x, hx, hlt⟩)
  have ny : y ∉ C := by
    intro h
    have := hy y h
    simp [distance] at this
    omega
  have hnew : insert y C ∈ F := by
    apply mem_filter.mpr
    refine ⟨mem_powerset.mpr (subset_univ _), ?_⟩
    intro a ha b hb hne
    rcases mem_insert.mp ha with hax | ha'
    · subst a
      rcases mem_insert.mp hb with hbx | hb'
      · exact (hne hbx.symm).elim
      · simpa [distance, ne_comm] using hy b hb'
    · rcases mem_insert.mp hb with hbx | hb'
      · subst b
        exact hy a ha'
      · exact he a ha' b hb' hne
  have he' := hm _ hnew
  rw [card_insert_of_notMem ny] at he'
  omega

def proximity (L : ℕ) (x y : Word m q) : ℕ :=
  ∏ i, if x i = y i then L else 1

lemma proximity_large (L : ℕ) (hL : 0 < L) (x y : Word m q) (hxy : distance x y < t) :
    L ^ (m + 1 - t) ≤ proximity L x y := by
  have h := card_filter_add_card_filter_not (s := univ) (fun i => x i = y i)
  simp only [card_univ, Fintype.card_fin] at h
  change #{i | x i = y i} + distance x y = m at h
  unfold proximity
  rw [← prod_filter, prod_const]
  exact Nat.pow_le_pow_right hL (by omega)

lemma proximity_total (L : ℕ) (x : Word m q) :
    ∑ y : Word m q, proximity L x y = (L + (q - 1)) ^ m := by
  let f := fun i (j : Fin q) => if x i = j then L else 1
  have h (i : Fin m) : ∑ j : Fin q, f i j = L + (q - 1) := by
    rw [← add_sum_erase _ _ (mem_univ (x i))]
    have he : ∑ j ∈ univ.erase (x i), f i j = ∑ _j ∈ univ.erase (x i), (1 : ℕ) := by
      apply sum_congr rfl
      intro j hj
      simp [f, (mem_erase.mp hj).1.symm]
    rw [he]
    simp [f, card_erase_of_mem]
  change (∑ y : Word m q, ∏ i, f i (y i)) = _
  rw [← Fintype.prod_sum (κ := fun _ : Fin m => Fin q) f]
  simp [h]

theorem weighted_code (m q t L : ℕ) (ht : 0 < t) (hL : 0 < L) :
    ∃ C : Finset (Word m q), Separated (fun x : C => x.val) t ∧
      q ^ m * L ^ (m + 1 - t) ≤ Fintype.card ↥C * (L + (q - 1)) ^ m := by
  classical
  obtain ⟨C, hc, cover⟩ := maximal_code m q t ht
  refine ⟨C, ?_, ?_⟩
  · intro x y hne
    exact hc _ x.property _ y.property (fun he => hne (Subtype.ext he))
  · have hs (y : Word m q) : L ^ (m + 1 - t) ≤ ∑ x ∈ C, proximity L x y := by
      obtain ⟨x, hx, hxy⟩ := cover y
      rw [← add_sum_erase _ _ hx]
      exact (proximity_large L hL x y hxy).trans (Nat.le_add_right _ _)
    have hu := natSum_le (s := univ) (fun y _ => hs y)
    rw [sum_comm] at hu
    simpa [proximity_total, Word, Fintype.card_fun] using hu

/-- A stand-alone count bound. One fixed public capacity vector works against
    every encoder/decoder pair, with any padding and a single support budget k. -/
def CountClaim : Prop :=
  ∀ (m q t B p L : ℕ), 0 < B → 0 < q → q ≤ B ^ p → 0 < t → 0 < L →
  ∃ a : Bank, a.labels ≤ p * (B - 1) + 2 * t ∧
    a.cost ≤ B * (q - 1) + 2 * t * q ∧
    ∀ (s h P b k : ℕ) (ε : ℝ),
      let r := failures m q h P a.weight
      t + (p + (2 * t - 1)) ≤ k → 0 ≤ ε → 0 < s + r →
      ε * (↑s + ↑r) < (h : ℝ) * t →
      ∀ (enc : Table (States m a.Label) → Fin (2 ^ b))
        (dec : Fin (2 ^ b) → Finset (States m a.Label) → Bool),
        Solves s r k (publicCap a.weight q h P) ε enc dec →
        q ^ m * L ^ (m + 1 - t) ≤ 2 ^ b * (L + (q - 1)) ^ m

theorem count_bound : CountClaim := by
  intro m q t B p L hB hq hp ht hL
  obtain ⟨a, ha, hc, hw⟩ := Bank.radix B p q t hB hq hp
  obtain ⟨C, sep, size⟩ := weighted_code m q t L ht hL
  refine ⟨a, ha, hc, ?_⟩
  intro s h P b k ε r hk hε hN hgap enc dec ok
  have hinj := packing (h := h) (P := P) (s := s) a.weight _ ε sep hw hk ht hε hN
    hgap enc dec ok
  exact size.trans (Nat.mul_le_mul_right _ hinj)

theorem acceptedCount : CountClaim := count_bound

#print axioms weighted_code
#print axioms acceptedCount

/-- A specialization of the numeric inequality in CountClaim, valid
    uniformly from binary alphabets upwards. Taking base-two logs gives
    b ≥ m log₂(q) / 4. -/
theorem rate (m q t b : ℕ) (hq : 2 ≤ q) (ht : 8 * (t - 1) ≤ m)
    (h : q ^ m * (8 * q) ^ (m + 1 - t) ≤ 2 ^ b * (8 * q + (q - 1)) ^ m) :
    q ^ m ≤ 2 ^ (4 * b) := by
  have hq' : 0 < q := by omega
  have h1 : (8 * q) ^ (m + 1 - t) ≤ 2 ^ b * 9 ^ m := by
    refine Nat.le_of_mul_le_mul_left ?_ (show 0 < q ^ m from Nat.pow_pos hq')
    calc
      _ ≤ 2 ^ b * (8 * q + (q - 1)) ^ m := h
      _ ≤ 2 ^ b * (9 * q) ^ m := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      _ = q ^ m * (2 ^ b * 9 ^ m) := by rw [mul_pow]; ring
  have h2 : q ^ 2 * 9 ^ 8 ≤ (8 * q) ^ 7 := by
    have hb : 9 ^ 8 ≤ 8 ^ 7 * q ^ 5 := by
      exact Nat.le_trans (by decide : 9 ^ 8 ≤ 8 ^ 7 * 2 ^ 5)
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hq _))
    calc
      _ ≤ q ^ 2 * (8 ^ 7 * q ^ 5) := Nat.mul_le_mul_left _ hb
      _ = _ := by ring
  have h3 : (q ^ m) ^ 2 * (9 ^ m) ^ 8 ≤ (2 ^ (4 * b)) ^ 2 * (9 ^ m) ^ 8 := by
    calc
      _ = (q ^ 2 * 9 ^ 8) ^ m := by rw [mul_pow]; simp only [← pow_mul, Nat.mul_comm]
      _ ≤ ((8 * q) ^ 7) ^ m := Nat.pow_le_pow_left h2 _
      _ ≤ ((8 * q) ^ (m + 1 - t)) ^ 8 := by
        rw [← pow_mul, ← pow_mul]
        exact Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ (2 ^ b * 9 ^ m) ^ 8 := Nat.pow_le_pow_left h1 _
      _ = _ := by
        rw [mul_pow, ← pow_mul (2 : ℕ), ← pow_mul (2 : ℕ),
          show b * 8 = 4 * b * 2 by omega]
  have hs := Nat.le_of_mul_le_mul_right h3 (Nat.pow_pos (Nat.pow_pos (by decide : 0 < 9)))
  exact (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp hs

#print axioms rate

/-- A finite lower bound with the prescribed row count r. The common
    success data can be held fixed. The stated bound on the number of
    states includes every anchor and the padding state. -/
def FiniteClaim : Prop :=
  ∀ (m q t B p h r s k : ℕ) (ε : ℝ), 0 < B → 2 ≤ q → q ≤ B ^ p →
  0 < t → 8 * (t - 1) ≤ m → t + (p + (2 * t - 1)) ≤ k →
  m * (2 * h * q) + h * (B * (q - 1) + 2 * t * q) ≤ r →
  0 ≤ ε → 0 < s + r → ε * (↑s + ↑r) < (h : ℝ) * t →
  ∃ a : Bank, ∃ cap : States m a.Label → ℕ,
    Fintype.card (States m a.Label) ≤ 2 * m + 2 * (p * (B - 1) + 2 * t) + 1 ∧
    (∃ F, Admissible r cap F) ∧
    ∀ (b : ℕ) (enc : Table (States m a.Label) → Fin (2 ^ b))
      (dec : Fin (2 ^ b) → Finset (States m a.Label) → Bool),
      Solves s r k cap ε enc dec → q ^ m ≤ 2 ^ (4 * b)

theorem finite_bound : FiniteClaim := by
  intro m q t B p h r s k ε hB hq hp ht htm hk hr hε hN herr
  have hq' : 0 < q := by omega
  obtain ⟨a, ha, hc, hall⟩ :=
    count_bound m q t B p (8 * q) hB hq' hp ht (by omega)
  let P := r - (m * (2 * h * q) + h * a.cost)
  have hr' : failures m q h P a.weight = r := by
    have hcost := Nat.mul_le_mul_left h hc
    change P + m * (2 * h * q) + h * a.cost = r
    unfold P
    omega
  refine ⟨a, publicCap a.weight q h P, ?_, ?_, ?_⟩
  · rw [state_count]
    unfold Bank.labels at ha
    omega
  · let x : Fin m → Fin q := fun _ => ⟨0, hq'⟩
    exact ⟨paired a.weight h P x, by simpa [hr'] using margins a.weight x h P⟩
  · intro b enc dec ok
    have hs := hall s h P b k ε
    simp only [hr'] at hs
    exact rate m q t b hq htm (hs hk hε hN herr enc dec ok)

theorem acceptedFinite : FiniteClaim := finite_bound

#print axioms acceptedFinite

/-! ## Simultaneous success over a finite public random tape -/

/-- Each input must be handled on at least G tapes. A successful tape for
    an input must answer every query on that input. -/
theorem simultaneous {X Ω M : Type} [Fintype X] [Fintype Ω] [Fintype M]
    (G : ℕ) (good : Ω → X → Bool)
    (enc : Ω → X → M)
    (many : ∀ x, G ≤ #{ω | good ω x})
    (inj : ∀ ω x y, good ω x → good ω y → enc ω x = enc ω y → x = y) :
    Fintype.card X * G ≤ Fintype.card Ω * Fintype.card M := by
  classical
  have one (ω : Ω) : #{x | good ω x} ≤ Fintype.card M := by
    let T : Finset X := {x | good ω x}
    have hi : Function.Injective (fun x : T => enc ω x.val) := by
      intro x y he
      exact Subtype.ext (inj ω _ _ (mem_filter.mp x.property).2
        (mem_filter.mp y.property).2 he)
    have hb := Fintype.card_le_of_injective _ hi
    rw [Fintype.card_coe] at hb
    exact hb
  have lo := natSum_le (s := univ) (fun x _ => many x)
  have hi := natSum_le (s := univ) (fun ω _ => one ω)
  have he : ∑ x, #{ω | good ω x} = ∑ ω, #{x | good ω x} := by
    simp only [card_eq_sum_ones, sum_filter]
    rw [sum_comm]
  rw [he] at lo
  simpa using lo.trans hi

theorem public_packing [Fintype I] [Fintype A] {Ω : Type} [Fintype Ω]
    (w : A → ℕ) (code : I → Fin m → Fin q) (ε : ℝ)
    (sep : Separated code t) (cover : Covers w (2 * t * q) u)
    (hk : t + u ≤ k) (ht : 0 < t)
    (hN : 0 < s + failures m q h P w)
    (herr : ε * (↑s + ↑(failures m q h P w)) < (h : ℝ) * t)
    (G : ℕ) (good : Ω → I → Bool)
    (enc : Ω → Table (States m A) → Fin (2 ^ b))
    (dec : Ω → Fin (2 ^ b) → Finset (States m A) → Bool)
    (many : ∀ x, G ≤ #{ω | good ω x})
    (ok : ∀ ω x, good ω x → ∀ S : Finset (States m A), S.card ≤ k → ∀ a,
      let F := paired w h P (code x)
      value s (failures m q h P w) F S a ≤
        value s (failures m q h P w) F S (dec ω (enc ω F) S) + ε) :
    Fintype.card I * G ≤ Fintype.card Ω * 2 ^ b := by
  have hinj : ∀ ω x y, good ω x → good ω y →
      enc ω (paired w h P (code x)) = enc ω (paired w h P (code y)) → x = y := by
    intro ω x y gx gy he
    by_contra hne
    obtain ⟨S, hSc, hx, hy⟩ :=
      separation w cover ht (code x) (code y) (sep x y hne) s h P ε hN herr
    have ax := ok ω x gx S (hSc.trans hk) true
    have ay := ok ω y gy S (hSc.trans hk) false
    dsimp only at ax ay
    rw [← he] at ay
    cases e : dec ω (enc ω (paired w h P (code x))) S with
    | false => rw [e] at ax; exact (not_lt.mpr ax) hx
    | true => rw [e] at ay; exact (not_lt.mpr ay) hy
  simpa using simultaneous G good (fun ω x => enc ω (paired w h P (code x))) many hinj

#print axioms public_packing

/-! ## Binary orientations without calibration columns -/

def purePair (w : A → ℕ) (x : A → Bool) : Table (A × Bool) :=
  fun a j => if a = true then (if x j.1 = j.2 then w j.1 else 0)
             else (if x j.1 = j.2 then 0 else w j.1)

theorem pure_margins [Fintype A] (w : A → ℕ) (x : A → Bool) :
    Admissible (∑ i, w i) (fun j => w j.1) (purePair w x) := by
  constructor
  · intro a
    rw [Fintype.sum_prod_type]
    apply sum_congr rfl
    intro i _
    cases a <;> cases he : x i <;> simp [purePair, he]
  · rintro ⟨i, d⟩
    by_cases he : x i = d <;> simp [purePair, he]

/-- Querying one favorably oriented state per differing coordinate suffices.
    The loss threshold is scaled by the actual sum of their weights. -/
theorem pure_conflict [Fintype A] (w : A → ℕ) (x y : A → Bool)
    (T : Finset A) (hT : ∀ i ∈ T, x i ≠ y i)
    (s : ℕ) (ε : ℝ) (hN : 0 < s + ∑ i, w i)
    (hgap : ε * ((s : ℝ) + ↑(∑ i, w i)) < ↑(∑ i ∈ T, w i)) :
    ∃ S : Finset (A × Bool), S.card ≤ T.card ∧
      value s (∑ i, w i) (purePair w x) S false + ε <
        value s (∑ i, w i) (purePair w x) S true ∧
      value s (∑ i, w i) (purePair w y) S true + ε <
        value s (∑ i, w i) (purePair w y) S false := by
  classical
  let f : A → A × Bool := fun i => (i, x i)
  have hi : Function.Injective f := fun _ _ he => congrArg Prod.fst he
  have hgap' : ε * ((s : ℝ) + ↑(∑ i, w i)) < (↑(∑ i ∈ T, w i) : ℝ) * 1 := by
    simpa using hgap
  refine ⟨T.image f, card_image_le, ?_, ?_⟩
  · apply strict_wins (h := ∑ i ∈ T, w i) (t := 1) _ _ _ _ hN ε (by simpa using hgap') true
    rw [sum_image hi.injOn]
    simp [purePair, f]
  · apply strict_wins (h := ∑ i ∈ T, w i) (t := 1) _ _ _ _ hN ε (by simpa using hgap') false
    rw [sum_image hi.injOn]
    have he (i : A) (hi : i ∈ T) :
        (↑(purePair w y false (f i)) : ℤ) - purePair w y (!false) (f i) = ↑(w i) := by
      simp [purePair, f, (hT i hi).symm]
    rw [sum_congr rfl he]
    simp

/-- Fixed margins can force one bit per heavy pair even for singleton queries. -/
theorem singleton [Fintype A] [DecidableEq A] (w : A → ℕ)
    (s b : ℕ) (ε : ℝ) (hN : 0 < s + ∑ i, w i)
    (hgap : ∀ i, ε * ((s : ℝ) + ↑(∑ j, w j)) < ↑(w i))
    (enc : Table (A × Bool) → Fin (2 ^ b))
    (dec : Fin (2 ^ b) → Finset (A × Bool) → Bool)
    (ok : Solves s (∑ i, w i) 1 (fun j => w j.1) ε enc dec) :
    Fintype.card A ≤ b := by
  have hi : Function.Injective (fun x : A → Bool => enc (purePair w x)) := by
    intro x y he
    change enc (purePair w x) = enc (purePair w y) at he
    funext i
    by_contra hn
    obtain ⟨S, hc, hx, hy⟩ := pure_conflict w x y {i}
      (by simpa using hn) s ε hN (by simpa using hgap i)
    have hS : S.card ≤ 1 := by simpa using hc
    have ax := ok _ (pure_margins w x) S hS true
    have ay := ok _ (pure_margins w y) S hS false
    rw [← he] at ay
    cases e : dec (enc (purePair w x)) S with
    | false => rw [e] at ax; exact (not_lt.mpr ax) hx
    | true => rw [e] at ay; exact (not_lt.mpr ay) hy
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective _ hi

#print axioms pure_margins
#print axioms pure_conflict
#print axioms singleton

/-! ## Why the decision equivalence stops at two actions

Three tables, three actions and three failure states. Every row and column
has sum two. Each query rescues one state. Every pair of tables shares an
optimal response at every state, but each response fails on some table.
-/

def three (x i a : Fin 3) : ℕ := if a + i = x then 0 else 1

theorem three_actions :
    (∀ x a, three x 0 a + three x 1 a + three x 2 a = 2) ∧
    (∀ x i, three x i 0 + three x i 1 + three x i 2 = 2) ∧
    (∀ x y i, ∃ a, three x i a = 1 ∧ three y i a = 1) ∧
    (∀ i a, ∃ x, three x i a = 0) := by
  constructor
  · decide
  constructor
  · decide
  constructor <;> decide

#print axioms three_actions

/-! ## Singleton skills with possibly unequal row totals

The public singleton thresholds are encoded by p and n. On the retained
coordinates, p i failures assigned to the first row force one action and
n i assigned to the other row force its opposite. P and D prescribe disjoint
subsets of these coordinates. The omitted states still contribute capacity.
-/

namespace Prescription

variable {J : Type} [DecidableEq J]

lemma fill (S : Finset J) (lo hi : J → ℕ) (valid : ∀ i, lo i ≤ hi i)
    (r : ℕ) (hr : ∑ i ∈ S, lo i ≤ r) (hr' : r ≤ ∑ i ∈ S, hi i) :
    ∃ x : J → ℕ, (∀ i ∈ S, lo i ≤ x i ∧ x i ≤ hi i) ∧ ∑ i ∈ S, x i = r := by
  induction S using Finset.induction_on generalizing r with
  | empty =>
    simp only [sum_empty] at hr'
    have hz : r = 0 := by omega
    exact ⟨lo, by simp [hz]⟩
  | @insert i S hmem ih =>
    rw [sum_insert hmem] at hr hr'
    let a := min (hi i) (r - ∑ j ∈ S, lo j)
    have hv := valid i
    have hrest := natSum_le (s := S) (fun j _ => valid j)
    have ha : lo i ≤ a ∧ a ≤ hi i ∧ a ≤ r := by unfold a; omega
    obtain ⟨x, hx, total⟩ := ih (r - a) (by unfold a; omega) (by unfold a; omega)
    let y := fun j => if j = i then a else x j
    have hy (j) (hj : j ∈ S) : y j = x j :=
      if_neg (fun he : j = i => hmem (he ▸ hj))
    refine ⟨y, ?_, ?_⟩
    · intro j hj
      rcases mem_insert.mp hj with he | he
      · subst j
        simpa [y] using And.intro ha.1 ha.2.1
      · rw [hy j he]
        exact hx j he
    · rw [sum_insert hmem, sum_congr rfl hy, total]
      simp [y, Nat.add_sub_of_le ha.2.2]

variable [Fintype J]

def demand (S : Finset J) (f : J → ℕ) (i : J) := if i ∈ S then f i else 0

lemma demand_sum (S : Finset J) (f : J → ℕ) : ∑ i, demand S f i = ∑ i ∈ S, f i := by
  simp [demand]

omit [Fintype J] in
lemma demand_le (S : Finset J) (f x : J → ℕ) (h : ∀ i ∈ S, f i ≤ x i) (i : J) :
    demand S f i ≤ x i := by
  by_cases hn : i ∈ S
  · simpa [demand, hn] using h i hn
  · simp [demand, hn]

def Realized (C p n : J → ℕ) (r₁ r₂ : ℕ) (P D : Finset J) : Prop :=
  ∃ x y : J → ℕ, (∀ i, x i + y i = C i) ∧ (∑ i, x i) = r₁ ∧ (∑ i, y i) = r₂ ∧
    (∀ i ∈ P, p i ≤ x i) ∧ (∀ i ∈ D, n i ≤ y i)

def Feasible (p n : J → ℕ) (r₁ r₂ : ℕ) (P D : Finset J) : Prop :=
  ∑ i ∈ P, p i ≤ r₁ ∧ ∑ i ∈ D, n i ≤ r₂

theorem budgets (C p n : J → ℕ) (r₁ r₂ : ℕ) (P D : Finset J)
    (total : ∑ i, C i = r₁ + r₂) (hp : ∀ i ∈ P, p i ≤ C i)
    (hn : ∀ i ∈ D, n i ≤ C i) (h : Disjoint P D) :
    Realized C p n r₁ r₂ P D ↔ Feasible p n r₁ r₂ P D := by
  constructor
  · rintro ⟨x, y, _, hx, hy, hx', hy'⟩
    have h₁ := natSum_le (s := univ) (fun i _ => demand_le P p x hx' i)
    have h₂ := natSum_le (s := univ) (fun i _ => demand_le D n y hy' i)
    rw [demand_sum, hx] at h₁
    rw [demand_sum, hy] at h₂
    exact ⟨h₁, h₂⟩
  · rintro ⟨h₁, h₂⟩
    let hi := fun i => C i - demand D n i
    have hb (i) : hi i + demand D n i = C i := Nat.sub_add_cancel (demand_le D n C hn i)
    have hhi := sum_congr (s₁ := univ) rfl (fun i _ => hb i)
    rw [sum_add_distrib, demand_sum, total] at hhi
    have hv (i) : demand P p i ≤ hi i := by
      by_cases hP : i ∈ P
      · have hD : i ∉ D := fun hd => disjoint_left.mp h hP hd
        simpa [demand, hi, hP, hD] using hp i hP
      · simp [demand, hP]
    obtain ⟨x, hx, hsum⟩ := fill univ _ _ hv r₁ (by rwa [demand_sum]) (by omega)
    let y := fun i => C i - x i
    have hxy (i) : x i + y i = C i := by
      unfold y
      have := (hx i (mem_univ i)).2
      have := hb i
      omega
    have hy := sum_congr (s₁ := univ) rfl (fun i _ => hxy i)
    rw [sum_add_distrib, hsum, total] at hy
    refine ⟨x, y, hxy, hsum, by omega, ?_, ?_⟩
    · intro i he
      simpa [demand, he] using (hx i (mem_univ i)).1
    · intro i he
      have hxi := (hx i (mem_univ i)).2
      have hbi := hb i
      simp only [demand, if_pos he] at hbi
      have hyi := hxy i
      omega

def Jammed (U : Finset J) (p n : J → ℕ) (r₁ r₂ : ℕ) (P D : Finset J) : Prop :=
  ∀ i ∈ U, i ∉ P → i ∉ D →
    ¬Feasible p n r₁ r₂ (insert i P) D ∧ ¬Feasible p n r₁ r₂ P (insert i D)

/-- If i and j were both free, send the first demand to i and the second
    to j. The combined residual budget covers both, so they cannot both
    be blocked separately. -/
theorem one_free (C p n : J → ℕ) (r₁ r₂ : ℕ) (P D U : Finset J)
    (total : ∑ i, C i = r₁ + r₂) (hp : ∀ i ∈ U, p i ≤ C i)
    (hn : ∀ i ∈ U, n i ≤ C i) (hP : P ⊆ U) (hD : D ⊆ U) (h : Disjoint P D)
    (hf : Feasible p n r₁ r₂ P D) (hj : Jammed U p n r₁ r₂ P D) :
    ∀ i ∈ U, i ∉ P → i ∉ D → ∀ j ∈ U, j ∉ P → j ∉ D → i = j := by
  intro i hi hip hid j hju hjp hjd
  by_contra hij
  have hb (a : J) :
      demand P p a + demand D n a + (if a = i then C i else 0) +
      (if a = j then C j else 0) ≤ C a := by
    by_cases hai : a = i
    · subst a
      simp [demand, hip, hid, hij]
    by_cases haj : a = j
    · subst a
      simp [demand, hjp, hjd, hai]
    by_cases ha : a ∈ P
    · have hd : a ∉ D := fun he => disjoint_left.mp h ha he
      simpa [demand, hai, haj, ha, hd] using hp a (hP ha)
    · simpa [demand, hai, haj, ha] using
        demand_le D n C (fun b he => hn b (hD he)) a
  have hsum := natSum_le (s := univ) (fun a _ => hb a)
  simp [sum_add_distrib, demand_sum, total] at hsum
  have ha : r₁ < p i + ∑ a ∈ P, p a := by
    apply lt_of_not_ge
    intro he
    exact (hj i hi hip hid).1 ⟨by rwa [sum_insert hip], hf.2⟩
  have hb' : r₂ < n j + ∑ a ∈ D, n a := by
    apply lt_of_not_ge
    intro he
    exact (hj j hju hjp hjd).2 ⟨hf.1, by rwa [sum_insert hjd]⟩
  have hpi := hp i hi
  have hnj := hn j hju
  omega

/-- A maximal demand with one free position has only two possible messages.
    Here H denotes the set on which the response is the first action. -/
theorem two_labels (C p n : J → ℕ) (r₁ r₂ : ℕ) (P D U : Finset J)
    (total : ∑ i, C i = r₁ + r₂) (hp : ∀ i ∈ U, p i ≤ C i)
    (hn : ∀ i ∈ U, n i ≤ C i) (hP : P ⊆ U) (hD : D ⊆ U) (h : Disjoint P D)
    (hf : Feasible p n r₁ r₂ P D) (hj : Jammed U p n r₁ r₂ P D)
    (i : J) (hi : i ∈ U) (hip : i ∉ P) (hid : i ∉ D) (H : Finset J) :
    H ⊆ U ∧ P ⊆ H ∧ Disjoint H D ↔ H = P ∨ H = insert i P := by
  have hf' := one_free C p n r₁ r₂ P D U total hp hn hP hD h hf hj i hi hip hid
  constructor
  · rintro ⟨h₁, h₂, h₃⟩
    have hx : H ⊆ insert i P := by
      intro j he
      by_cases hmem : j ∈ P
      · exact mem_insert_of_mem hmem
      · exact mem_insert.mpr (Or.inl (hf' j (h₁ he) hmem
          (fun hd => disjoint_left.mp h₃ he hd)).symm)
    by_cases hmem : i ∈ H
    · exact Or.inr (Subset.antisymm hx (insert_subset hmem h₂))
    · left
      refine Subset.antisymm ?_ h₂
      intro j he
      rcases mem_insert.mp (hx he) with heq | hjp
      · exact (hmem (heq ▸ he)).elim
      · exact hjp
  · rintro (rfl | rfl)
    · exact ⟨hP, Subset.rfl, h⟩
    · refine ⟨insert_subset hi hP, subset_insert _ _, disjoint_left.mpr ?_⟩
      intro j hjp hjd
      rcases mem_insert.mp hjp with heq | he
      · exact hid (heq ▸ hjd)
      · exact disjoint_left.mp h he hjd

#print axioms budgets
#print axioms two_labels


/-- Dominating all realizable partial demands by response labels. -/
def Satisfies (U P D H : Finset J) := H ⊆ U ∧ P ⊆ H ∧ Disjoint H D

def AllDemands (C p n : J → ℕ) (r₁ r₂ : ℕ) (U : Finset J)
    (L : Finset (Finset J)) : Prop :=
  ∀ P D, P ⊆ U → D ⊆ U → Disjoint P D → Realized C p n r₁ r₂ P D →
    ∃ H ∈ L, Satisfies U P D H

def FullLabel (U : Finset J) (p n : J → ℕ) (r₁ r₂ : ℕ) (P : Finset J) :=
  P ⊆ U ∧ Feasible p n r₁ r₂ P (U \ P)

def Edge (U : Finset J) (p n : J → ℕ) (r₁ r₂ : ℕ) (P D : Finset J) (i : J) :=
  P ⊆ U ∧ D ⊆ U ∧ Disjoint P D ∧ Feasible p n r₁ r₂ P D ∧
  Jammed U p n r₁ r₂ P D ∧ i ∈ U ∧ i ∉ P ∧ i ∉ D

def Vertices (U : Finset J) (p n : J → ℕ) (r₁ r₂ : ℕ) (L : Finset (Finset J)) :=
  (∀ P, FullLabel U p n r₁ r₂ P → P ∈ L) ∧
  (∀ P D i, Edge U p n r₁ r₂ P D i → P ∈ L ∨ insert i P ∈ L)

theorem reduction (C p n : J → ℕ) (r₁ r₂ : ℕ) (U : Finset J)
    (total : ∑ i, C i = r₁ + r₂) (hp : ∀ i ∈ U, p i ≤ C i)
    (hn : ∀ i ∈ U, n i ≤ C i) (L : Finset (Finset J)) :
    AllDemands C p n r₁ r₂ U L ↔ Vertices U p n r₁ r₂ L := by
  have eqv (P D : Finset J) (hP : P ⊆ U) (hD : D ⊆ U) (h : Disjoint P D) :=
    budgets C p n r₁ r₂ P D total (fun i hi => hp i (hP hi)) (fun i hi => hn i (hD hi)) h
  constructor
  · intro cover
    constructor
    · rintro P ⟨hP, hf⟩
      have hd : U \ P ⊆ U := sdiff_subset
      have hdis : Disjoint P (U \ P) := disjoint_left.mpr
        (fun _ h₁ h₂ => (mem_sdiff.mp h₂).2 h₁)
      obtain ⟨H, hH, hu, hsub, hd'⟩ :=
        cover P _ hP hd hdis ((eqv P _ hP hd hdis).mpr hf)
      have he : H = P := by
        refine Subset.antisymm ?_ hsub
        intro i hi
        by_contra he
        exact disjoint_left.mp hd' hi (mem_sdiff.mpr ⟨hu hi, he⟩)
      rwa [he] at hH
    · rintro P D i ⟨hP, hD, h, hf, hj, hi, hip, hid⟩
      obtain ⟨H, hH, hs⟩ := cover P D hP hD h ((eqv P D hP hD h).mpr hf)
      rcases (two_labels C p n r₁ r₂ P D U total hp hn hP hD h hf hj i hi hip hid H).mp hs
        with he | he
      · exact Or.inl (he ▸ hH)
      · exact Or.inr (he ▸ hH)

  · rintro ⟨full, edge⟩ P D hP hD h hf
    classical
    let F := (univ : Finset (Finset J × Finset J)).filter fun z =>
      P ⊆ z.1 ∧ D ⊆ z.2 ∧ z.1 ⊆ U ∧ z.2 ⊆ U ∧
      Disjoint z.1 z.2 ∧ Feasible p n r₁ r₂ z.1 z.2
    have mem (A B : Finset J) : (A, B) ∈ F ↔
        P ⊆ A ∧ D ⊆ B ∧ A ⊆ U ∧ B ⊆ U ∧ Disjoint A B ∧ Feasible p n r₁ r₂ A B := by
      simp only [F, mem_filter, mem_univ, true_and]
    have nonempty : F.Nonempty := ⟨(P, D), (mem P D).mpr
      ⟨Subset.rfl, Subset.rfl, hP, hD, h, (eqv P D hP hD h).mp hf⟩⟩
    obtain ⟨⟨A, B⟩, hm, best⟩ := exists_max_image F (fun z => z.1.card + z.2.card) nonempty
    obtain ⟨ha, hb, hA, hB, hd, af⟩ := (mem A B).mp hm
    have jam : Jammed U p n r₁ r₂ A B := by
      intro i hi hia hib
      constructor
      · intro bad
        have dis : Disjoint (insert i A) B := by
          apply disjoint_left.mpr
          intro j hj hj'
          rcases mem_insert.mp hj with rfl | he
          · exact hib hj'
          · exact disjoint_left.mp hd he hj'
        have hbad := best _ ((mem (insert i A) B).mpr
          ⟨ha.trans (subset_insert _ _), hb, insert_subset hi hA, hB, dis, bad⟩)
        simp only [card_insert_of_notMem hia] at hbad
        omega
      · intro bad
        have dis : Disjoint A (insert i B) := by
          apply disjoint_left.mpr
          intro j hj hj'
          rcases mem_insert.mp hj' with rfl | he
          · exact hia hj
          · exact disjoint_left.mp hd hj he
        have hbad := best _ ((mem A (insert i B)).mpr
          ⟨ha, hb.trans (subset_insert _ _), hA, insert_subset hi hB, dis, bad⟩)
        simp only [card_insert_of_notMem hib] at hbad
        omega
    have pass (H : Finset J) (hL : H ∈ L) (hs : Satisfies U A B H) :
        ∃ H ∈ L, Satisfies U P D H :=
      ⟨H, hL, hs.1, ha.trans hs.2.1, hs.2.2.mono_right hb⟩
    by_cases free : ∃ i ∈ U, i ∉ A ∧ i ∉ B
    · obtain ⟨i, hi, hia, hib⟩ := free
      have eq := two_labels C p n r₁ r₂ A B U total hp hn hA hB hd af jam i hi hia hib
      rcases edge A B i ⟨hA, hB, hd, af, jam, hi, hia, hib⟩ with he | he
      · exact pass A he ((eq A).mpr (.inl rfl))
      · exact pass (insert i A) he ((eq _).mpr (.inr rfl))
    · have he : U \ A = B := by
        ext i
        constructor
        · intro hi
          obtain ⟨hiu, hia⟩ := mem_sdiff.mp hi
          exact Classical.byContradiction fun hib => free ⟨i, hiu, hia, hib⟩
        · intro hi
          exact mem_sdiff.mpr ⟨hB hi, fun h' => disjoint_left.mp hd h' hi⟩
      exact pass A (full A ⟨hA, by rwa [he]⟩) ⟨hA, Subset.rfl, hd⟩

#print axioms reduction

/-- A common menu is usable if every actual table has a label prescribing
    the mandatory answers at each retained coordinate. -/
def Usable (C p n : J → ℕ) (r₁ r₂ : ℕ) (U : Finset J) (L : Finset (Finset J)) :=
  ∀ (x y : J → ℕ), (∀ i, x i + y i = C i) → ∑ i, x i = r₁ → ∑ i, y i = r₂ →
    ∃ H ∈ L, H ⊆ U ∧ ∀ i ∈ U, (p i ≤ x i → i ∈ H) ∧ (n i ≤ y i → i ∉ H)

theorem singleton_menu (C p n : J → ℕ) (r₁ r₂ : ℕ) (U : Finset J)
    (total : ∑ i, C i = r₁ + r₂) (hp : ∀ i ∈ U, p i ≤ C i)
    (hn : ∀ i ∈ U, n i ≤ C i) (apart : ∀ i ∈ U, C i < p i + n i)
    (L : Finset (Finset J)) :
    Usable C p n r₁ r₂ U L ↔ Vertices U p n r₁ r₂ L := by
  rw [← reduction C p n r₁ r₂ U total hp hn L]
  constructor
  · rintro ok P D hP hD _ ⟨x, y, h, h₁, h₂, hx, hy⟩
    obtain ⟨H, hm, hH, hl⟩ := ok x y h h₁ h₂
    exact ⟨H, hm, hH, fun i hi => (hl i (hP hi)).1 (hx i hi),
      disjoint_left.mpr (fun i ha hb => (hl i (hD hb)).2 (hy i hb) ha)⟩
  · intro cover x y h h₁ h₂
    let P := U.filter fun i => p i ≤ x i
    let D := U.filter fun i => n i ≤ y i
    have hd : Disjoint P D := by
      apply disjoint_left.mpr
      intro i hip hid
      have ha := (mem_filter.mp hip).2
      have hb := (mem_filter.mp hid).2
      have gap := apart i (mem_filter.mp hip).1
      have hc := h i
      omega
    have hr : Realized C p n r₁ r₂ P D :=
      ⟨x, y, h, h₁, h₂, fun _ he => (mem_filter.mp he).2,
        fun _ he => (mem_filter.mp he).2⟩
    obtain ⟨H, hm, hH, hP, hD⟩ :=
      cover P D (filter_subset _ _) (filter_subset _ _) hd hr
    refine ⟨H, hm, hH, fun i hi => ?_⟩
    exact ⟨fun ha => hP (mem_filter.mpr ⟨hi, ha⟩),
      fun hb ha => disjoint_left.mp hD ha (mem_filter.mpr ⟨hi, hb⟩)⟩

#print axioms singleton_menu

def Left (U : Finset J) (p n : J → ℕ) (r₁ r₂ : ℕ) (P : Finset J) :=
  P ⊆ U ∧ ∑ j ∈ P, p j ≤ r₁ ∧ r₂ < ∑ j ∈ U \ P, n j

def Right (U : Finset J) (p n : J → ℕ) (r₁ r₂ : ℕ) (Q : Finset J) :=
  Q ⊆ U ∧ r₁ < ∑ j ∈ Q, p j ∧ ∑ j ∈ U \ Q, n j ≤ r₂

omit [Fintype J] in
lemma diff_insert (U P : Finset J) (i : J) (hi : i ∈ U) (hp : i ∉ P) :
    U \ P = insert i (U \ insert i P) := by
  ext j
  by_cases he : j = i
  · subst j; simp [hi, hp]
  · simp [he]

theorem graph_edge (C p n : J → ℕ) (r₁ r₂ : ℕ) (U : Finset J)
    (total : ∑ i, C i = r₁ + r₂) (hp : ∀ i ∈ U, p i ≤ C i)
    (hn : ∀ i ∈ U, n i ≤ C i) (P : Finset J) (i : J) :
    (∃ D, Edge U p n r₁ r₂ P D i) ↔
      i ∈ U ∧ i ∉ P ∧ Left U p n r₁ r₂ P ∧ Right U p n r₁ r₂ (insert i P) := by
  constructor
  · rintro ⟨D, hP, hD, h, hf, hj, hi, hip, hid⟩
    have uniq := one_free C p n r₁ r₂ P D U total hp hn hP hD h hf hj i hi hip hid
    have eq : U \ insert i P = D := by
      ext j
      constructor
      · intro he
        obtain ⟨hu, hn'⟩ := mem_sdiff.mp he
        apply Classical.byContradiction
        intro hd
        have hm : j ∉ P := fun hh => hn' (mem_insert_of_mem hh)
        exact hn' (mem_insert.mpr (Or.inl (uniq j hu hm hd).symm))
      · intro hd
        refine mem_sdiff.mpr ⟨hD hd, ?_⟩
        intro he
        rcases mem_insert.mp he with he' | he'
        · exact hid (he' ▸ hd)
        · exact disjoint_left.mp h he' hd
    have ban := hj i hi hip hid
    refine ⟨hi, hip, ⟨hP, hf.1, ?_⟩, insert_subset hi hP, ?_, ?_⟩
    · rw [diff_insert U P i hi hip, eq]
      exact lt_of_not_ge (fun he => ban.2 ⟨hf.1, he⟩)
    · exact lt_of_not_ge (fun he => ban.1 ⟨he, hf.2⟩)
    · rw [eq]; exact hf.2
  · rintro ⟨hi, hip, ⟨hP, hl, hr⟩, _, hq, hd⟩
    let D := U \ insert i P
    have hD : D ⊆ U := sdiff_subset
    have dis : Disjoint P D := disjoint_left.mpr
      (fun _ ha hb => (mem_sdiff.mp hb).2 (mem_insert_of_mem ha))
    have hid : i ∉ D := fun he => (mem_sdiff.mp he).2 (mem_insert_self _ _)
    refine ⟨D, hP, hD, dis, ⟨hl, hd⟩, ?_, hi, hip, hid⟩
    intro j hu hj hd'
    have he : j = i := by
      by_contra hh
      exact hd' (mem_sdiff.mpr ⟨hu, by simp [hh, hj]⟩)
    subst j
    rw [diff_insert U P i hi hip] at hr
    exact ⟨fun bad => (not_le.mpr hq) bad.1, fun bad => (not_le.mpr hr) bad.2⟩

def step (U P Q : Finset J) := ∃ i ∈ U, i ∉ P ∧ Q = insert i P

noncomputable def fullSet (U : Finset J) (p n : J → ℕ) (r₁ r₂ : ℕ) :
    Finset (Finset J) := by
  classical
  exact univ.filter (FullLabel U p n r₁ r₂)

noncomputable def leftSet (U : Finset J) (p n : J → ℕ) (r₁ r₂ : ℕ) :
    Finset (Finset J) := by
  classical
  exact univ.filter (Left U p n r₁ r₂)

noncomputable def rightSet (U : Finset J) (p n : J → ℕ) (r₁ r₂ : ℕ) :
    Finset (Finset J) := by
  classical
  exact univ.filter (Right U p n r₁ r₂)

theorem disjoint_sets (U : Finset J) (p n : J → ℕ) (r₁ r₂ : ℕ) :
    Disjoint (fullSet U p n r₁ r₂) (leftSet U p n r₁ r₂) ∧
    Disjoint (fullSet U p n r₁ r₂) (rightSet U p n r₁ r₂) ∧
    Disjoint (leftSet U p n r₁ r₂) (rightSet U p n r₁ r₂) := by
  classical
  simp only [disjoint_left, fullSet, leftSet, rightSet, mem_filter, mem_univ, true_and,
    FullLabel, Feasible, Left, Right]
  exact ⟨fun _ a b => (not_le.mpr b.2.2) a.2.2, fun _ a b => (not_le.mpr b.2.1) a.2.1,
    fun _ a b => (not_le.mpr b.2.1) a.2.1⟩

theorem singleton_graph (C p n : J → ℕ) (r₁ r₂ : ℕ) (U : Finset J)
    (total : ∑ i, C i = r₁ + r₂) (hp : ∀ i ∈ U, p i ≤ C i)
    (hn : ∀ i ∈ U, n i ≤ C i) (apart : ∀ i ∈ U, C i < p i + n i)
    (L : Finset (Finset J)) :
    Usable C p n r₁ r₂ U L ↔
      fullSet U p n r₁ r₂ ⊆ L ∧
      ∀ P ∈ leftSet U p n r₁ r₂, ∀ Q ∈ rightSet U p n r₁ r₂,
        step U P Q → P ∈ L ∨ Q ∈ L := by
  classical
  rw [singleton_menu C p n r₁ r₂ U total hp hn apart L]
  simp only [fullSet, leftSet, rightSet, mem_filter, mem_univ, true_and]
  have g := graph_edge C p n r₁ r₂ U total hp hn
  constructor
  · rintro ⟨hf, he⟩
    refine ⟨fun P hP => hf P (mem_filter.mp hP).2, ?_⟩
    rintro P hl Q hr ⟨i, hi, hip, rfl⟩
    obtain ⟨D, hd⟩ := (g P i).mpr ⟨hi, hip, hl, hr⟩
    exact he P D i hd
  · rintro ⟨hf, he⟩
    refine ⟨fun P hP => hf (mem_filter.mpr ⟨mem_univ P, hP⟩), ?_⟩
    intro P D i hd
    obtain ⟨hi, hip, hl, hr⟩ := (g P i).mp ⟨D, hd⟩
    exact he P hl (insert i P) hr ⟨i, hi, hip, rfl⟩

#print axioms singleton_graph
#print axioms disjoint_sets

end Prescription

/-! ## Negative controls

The first candidate gives only the necessary direction. The second relaxes
the required count by one. Each check below must reject that particular
candidate at the original target type.
-/

example {X Q M : Type} (score : X → Q → Bool → ℝ) (ε : ℝ) (hε : 0 ≤ ε) (enc : X → M) :
    (∃ dec, Good score ε enc dec) ↔ ∀ x y, enc x = enc y → ¬ Conflict score ε x y := by
  have necessary := (decision score ε hε enc).mp
  fail_if_success exact necessary
  exact decision score ε hε enc

example : CountClaim := by
  intro m q t B p L hB hq hp ht hL
  obtain ⟨a, ha, hc, hall⟩ := count_bound m q t B p L hB hq hp ht hL
  refine ⟨a, ha, hc, ?_⟩
  intro s h P b k ε r hk hε hN hgap enc dec ok
  have sharp := hall s h P b k ε hk hε hN hgap enc dec ok
  have weak := Nat.le_succ_of_le sharp
  fail_if_success exact weak
  exact sharp

end FailureRecords
end

section

/-!
# Exact covers for singleton answer labels

The labels lie in three disjoint parts. F consists of forced complete
labels. A remaining maximal demand is a pair of alternatives in U and V.
A menu must contain each forced label and at least one end of each edge.
We prove the exact size formula, with no matching theorem assumed.
-/

set_option autoImplicit false

namespace FailureRecords.Singleton

open Finset

variable {α : Type} [DecidableEq α]

def Menu (R : α → α → Prop) (F U V C : Finset α) : Prop :=
  F ⊆ C ∧ ∀ i ∈ U, ∀ j ∈ V, R i j → i ∈ C ∨ j ∈ C

def DistinctOn (f : α → α) (A : Finset α) : Prop :=
  ∀ i ∈ A, ∀ j ∈ A, f i = f j → i = j

/-- I indexes selected edges. Neither endpoint list repeats a vertex. -/
def Matching (R : α → α → Prop) (U V : Finset α) (m : ℕ) : Prop :=
  ∃ (I : Finset α) (l r : α → α), I.card = m ∧
    DistinctOn l I ∧ DistinctOn r I ∧
    ∀ i ∈ I, l i ∈ U ∧ r i ∈ V ∧ R (l i) (r i)

/-- The same certificate gives both extrema, including empty graphs. -/
def Claim : Prop :=
  ∀ {β : Type} [DecidableEq β] (R : β → β → Prop) (F U V : Finset β),
    Disjoint F U → Disjoint F V → Disjoint U V →
    ∃ (C : Finset β) (m : ℕ), Menu R F U V C ∧ Matching R U V m ∧
      C.card = F.card + m ∧
      (∀ D, Menu R F U V D → C.card ≤ D.card) ∧
      (∀ n, Matching R U V n → n ≤ m)

omit [DecidableEq α] in
private theorem switch_inj (A P Q : Finset α) (p : α → Prop) [DecidablePred p]
    (f g : α → α) (hf : DistinctOn f P) (hg : DistinctOn g Q)
    (hp : ∀ i ∈ A, p i → i ∈ P) (hq : ∀ i ∈ A, ¬p i → i ∈ Q)
    (hne : ∀ i ∈ P, ∀ j ∈ Q, f i ≠ g j) :
    DistinctOn (fun i => if p i then f i else g i) A := by
  intro i hi j hj he
  change (if p i then f i else g i) = (if p j then f j else g j) at he
  by_cases pi : p i <;> by_cases pj : p j
  · rw [if_pos pi, if_pos pj] at he
    exact hf i (hp i hi pi) j (hp j hj pj) he
  · rw [if_pos pi, if_neg pj] at he
    exact False.elim (hne i (hp i hi pi) j (hq j hj pj) he)
  · rw [if_neg pi, if_pos pj] at he
    exact False.elim (hne j (hp j hj pj) i (hq i hi pi) he.symm)
  · rw [if_neg pi, if_neg pj] at he
    exact hg i (hq i hi pi) j (hq j hj pj) he

/-- A matching supplies independent message requirements. -/
theorem weak {R : α → α → Prop} {F U V C : Finset α} {m : ℕ}
    (hFU : Disjoint F U) (hFV : Disjoint F V) (hUV : Disjoint U V)
    (hc : Menu R F U V C) (hm : Matching R U V m) :
    F.card + m ≤ C.card := by
  obtain ⟨I, l, r, rfl, hl, hr, h⟩ := hm
  let f : α → α := fun i => if l i ∈ C then l i else r i
  have hi : DistinctOn f I := by
    apply switch_inj I I I (fun i => l i ∈ C) l r hl hr
      (fun _ h _ => h) (fun _ h _ => h)
    intro i ha j hb e
    have hu := (h i ha).1
    rw [e] at hu
    exact disjoint_left.mp hUV hu (h j hb).2.1
  have hs : I.image f ⊆ C \ F := by
    intro a ha
    obtain ⟨i, hi', rfl⟩ := mem_image.mp ha
    obtain ⟨hu, hv, he⟩ := h i hi'
    by_cases h0 : l i ∈ C
    · simp only [f, if_pos h0]
      exact mem_sdiff.mpr ⟨h0, fun e => disjoint_left.mp hFU e hu⟩
    · simp only [f, if_neg h0]
      exact mem_sdiff.mpr ⟨(hc.2 _ hu _ hv he).resolve_left h0,
        fun e => disjoint_left.mp hFV e hv⟩
  have hcard : (I.image f).card = I.card := by
    apply card_image_of_injOn
    intro i ha j hb he
    exact hi i ha j hb he
  have hle := card_le_card hs
  rw [hcard, card_sdiff_of_subset hc.1] at hle
  have := card_le_card hc.1
  omega

/-! Hall's implication by splitting off a tight nonempty proper set. -/

private noncomputable def nbr (R : α → α → Prop) (S B : Finset α) : Finset α := by
  classical
  exact B.filter (fun y => ∃ x ∈ S, R x y)

omit [DecidableEq α] in
private theorem mem_nbr {R : α → α → Prop} {S B : Finset α} {y : α} :
    y ∈ nbr R S B ↔ y ∈ B ∧ ∃ x ∈ S, R x y := by
  classical
  unfold nbr
  exact mem_filter

private def Enough (R : α → α → Prop) (A B : Finset α) : Prop :=
  ∀ S : Finset α, S ⊆ A → S.card ≤ (nbr R S B).card

private def Links (R : α → α → Prop) (A B : Finset α) : Prop :=
  ∃ f : α → α, DistinctOn f A ∧ ∀ i ∈ A, f i ∈ B ∧ R i (f i)

private theorem links_join {R : α → α → Prop} {A B P Q T W : Finset α}
    (hp : Links R P T) (hq : Links R Q W)
    (ha : ∀ i ∈ A, i ∈ P ∨ i ∈ Q)
    (ht : T ⊆ B) (hw : W ⊆ B) (hd : Disjoint T W) :
    Links R A B := by
  obtain ⟨f, hf, h1⟩ := hp
  obtain ⟨g, hg, h2⟩ := hq
  refine ⟨fun i => if i ∈ P then f i else g i, ?_, ?_⟩
  · apply switch_inj A P Q (fun i => i ∈ P) f g hf hg
      (fun _ _ h => h) (fun i h e => (ha i h).resolve_left e)
    intro i h j k e
    have hv := (h1 i h).1
    rw [e] at hv
    exact disjoint_left.mp hd hv (h2 j k).1
  · intro i hi
    by_cases e : i ∈ P
    · simp only [if_pos e]
      exact ⟨ht (h1 i e).1, (h1 i e).2⟩
    · simp only [if_neg e]
      have h := h2 i ((ha i hi).resolve_left e)
      exact ⟨hw h.1, h.2⟩

private theorem reduced {R : α → α → Prop} {A B T : Finset α}
    (h : Enough R A B) (ht : T ⊆ A) (he : (nbr R T B).card = T.card) :
    Enough R (A \ T) (B \ nbr R T B) := by
  intro S hs
  have hd : Disjoint S T := by
    exact disjoint_left.mpr (fun _ e f => (mem_sdiff.mp (hs e)).2 f)
  have hst : S ∪ T ⊆ A := by
    intro i hi
    rcases mem_union.mp hi with ha | hb
    · exact (mem_sdiff.mp (hs ha)).1
    · exact ht hb
  let W := nbr R T B
  have sub : nbr R (S ∪ T) B ⊆ nbr R S (B \ W) ∪ W := by
    intro i hi
    obtain ⟨hiB, j, hj, hji⟩ := mem_nbr.mp hi
    by_cases e : i ∈ W
    · exact mem_union.mpr (Or.inr e)
    · have hjS : j ∈ S :=
        (mem_union.mp hj).resolve_right (fun t => e (mem_nbr.mpr ⟨hiB, j, t, hji⟩))
      exact mem_union.mpr (Or.inl (mem_nbr.mpr ⟨mem_sdiff.mpr ⟨hiB, e⟩, j, hjS, hji⟩))
  have hc := (h _ hst).trans ((card_le_card sub).trans (card_union_le _ _))
  rw [card_union_of_disjoint hd] at hc
  change W.card = T.card at he
  change S.card ≤ (nbr R S (B \ W)).card
  omega

omit [DecidableEq α] in
private theorem empty_links (R : α → α → Prop) (B : Finset α) :
    Links R ∅ B := by
  exact ⟨id, fun _ _ _ _ e => e, fun i h => False.elim ((by simp : i ∉ (∅ : Finset α)) h)⟩

private theorem marriage (R : α → α → Prop) (n : ℕ) :
    ∀ A B : Finset α, A.card ≤ n → Enough R A B → Links R A B := by
  induction n with
  | zero =>
    intro A B ha _
    have he : A = ∅ := card_eq_zero.mp (by omega)
    rw [he]
    exact empty_links R B
  | succ n ih =>
    intro A B ha h
    by_cases em : A.card = 0
    · rw [card_eq_zero.mp em]
      exact empty_links R B
    by_cases tight : ∃ T : Finset α, T ⊆ A ∧ 0 < T.card ∧ T.card < A.card ∧
        (nbr R T B).card = T.card
    · obtain ⟨T, ht, hp, hlt, he⟩ := tight
      let W := nbr R T B
      have hW : W ⊆ B := fun _ e => (mem_nbr.mp e).1
      have hT : Enough R T W := by
        intro S hs
        have hsA : S ⊆ A := fun _ e => ht (hs e)
        refine (h _ hsA).trans (card_le_card ?_)
        intro i hi
        obtain ⟨hb, j, hj, hji⟩ := mem_nbr.mp hi
        exact mem_nbr.mpr ⟨mem_nbr.mpr ⟨hb, j, hs hj, hji⟩, j, hj, hji⟩
      have hp' := ih T W (by omega) hT
      have hr : (A \ T).card ≤ n := by rw [card_sdiff_of_subset ht]; omega
      have hq' := ih (A \ T) (B \ W) hr (reduced h ht he)
      refine links_join hp' hq' ?_ hW (fun _ e => (mem_sdiff.mp e).1)
        (disjoint_left.mpr (fun _ e f => (mem_sdiff.mp f).2 e))
      intro i hi
      by_cases e : i ∈ T
      · exact Or.inl e
      · exact Or.inr (mem_sdiff.mpr ⟨hi, e⟩)
    · obtain ⟨i, hi⟩ := card_pos.mp (show 0 < A.card by omega)
      have hiA : ({i} : Finset α) ⊆ A := singleton_subset_iff.mpr hi
      have hp : 0 < (nbr R {i} B).card := by
        have hh := h _ hiA
        rw [card_singleton] at hh
        exact hh
      obtain ⟨j, hj⟩ := card_pos.mp hp
      obtain ⟨hjB, a, ha', haj⟩ := mem_nbr.mp hj
      have hij : R i j := by
        rw [mem_singleton.mp ha'] at haj
        exact haj
      have hl : Links R {i} {j} := by
        refine ⟨fun _ => j, ?_, ?_⟩
        · intro u hu v hv _
          exact (mem_singleton.mp hu).trans (mem_singleton.mp hv).symm
        · intro u hu
          rw [mem_singleton.mp hu]
          exact ⟨mem_singleton_self _, hij⟩
      have hsmall : (A \ {i}).card < A.card := by
        rw [card_sdiff_of_subset hiA, card_singleton]
        omega
      have hr : Enough R (A \ {i}) (B \ {j}) := by
        intro S hs
        by_cases hz : S.card = 0
        · rw [hz]
          exact Nat.zero_le _
        have hsA : S ⊆ A := fun _ e => (mem_sdiff.mp (hs e)).1
        have hgt : (nbr R S B).card ≠ S.card := by
          intro he
          exact tight ⟨S, hsA, by omega, lt_of_le_of_lt (card_le_card hs) hsmall, he⟩
        have hsub : nbr R S B ⊆ (nbr R S (B \ {j})) ∪ {j} := by
          intro u hu
          obtain ⟨hb, hc⟩ := mem_nbr.mp hu
          by_cases he : u ∈ ({j} : Finset α)
          · exact mem_union.mpr (Or.inr he)
          · exact mem_union.mpr (Or.inl (mem_nbr.mpr ⟨mem_sdiff.mpr ⟨hb, he⟩, hc⟩))
        have ht := h _ hsA
        have hle := (card_le_card hsub).trans (card_union_le _ _)
        rw [card_singleton] at hle
        omega
      have hright := ih (A \ {i}) (B \ {j}) (by omega) hr
      refine links_join hl hright ?_ (singleton_subset_iff.mpr hjB)
        (fun _ e => (mem_sdiff.mp e).1)
        (disjoint_left.mpr (fun _ e f => (mem_sdiff.mp f).2 e))
      intro u hu
      by_cases e : u ∈ ({i} : Finset α)
      · exact Or.inl e
      · exact Or.inr (mem_sdiff.mpr ⟨hu, e⟩)

/-- Any subset of covered left vertices can be replaced by its uncovered
    right neighbors. A minimum cover therefore satisfies Hall's condition. -/
private theorem replacement {R : α → α → Prop} {F U V C : Finset α}
    (hFU : Disjoint F U) (hUV : Disjoint U V) (hc : Menu R F U V C)
    (hmin : ∀ D, Menu R F U V D → C.card ≤ D.card) :
    Enough R (U ∩ C) (V \ C) := by
  intro S hs
  let T := nbr R S (V \ C)
  have hsC : S ⊆ C := fun _ e => (mem_inter.mp (hs e)).2
  have hnew : Menu R F U V ((C \ S) ∪ T) := by
    constructor
    · intro i hi
      exact mem_union.mpr (Or.inl (mem_sdiff.mpr ⟨hc.1 hi,
        fun e => disjoint_left.mp hFU hi (mem_inter.mp (hs e)).1⟩))
    · intro i hi j hj he
      by_cases e : j ∈ C
      · have hj' : j ∉ S := fun k => disjoint_left.mp hUV (mem_inter.mp (hs k)).1 hj
        exact Or.inr (mem_union.mpr (Or.inl (mem_sdiff.mpr ⟨e, hj'⟩)))
      have hci := (hc.2 _ hi _ hj he).resolve_right e
      by_cases k : i ∈ S
      · have ht : j ∈ T := mem_nbr.mpr ⟨mem_sdiff.mpr ⟨hj, e⟩, i, k, he⟩
        exact Or.inr (mem_union.mpr (Or.inr ht))
      · exact Or.inl (mem_union.mpr (Or.inl (mem_sdiff.mpr ⟨hci, k⟩)))
  have hle := (hmin _ hnew).trans (card_union_le _ _)
  rw [card_sdiff_of_subset hsC] at hle
  have := card_le_card hsC
  change S.card ≤ T.card
  omega

omit [DecidableEq α] in
private theorem swap_menu {R : α → α → Prop} {F U V C : Finset α}
    (hc : Menu R F U V C) : Menu (fun i j => R j i) F V U C :=
  ⟨hc.1, fun _ hi _ hj he => (hc.2 _ hj _ hi he).symm⟩

private theorem from_links {R : α → α → Prop} {U V C : Finset α}
    (hu : Links R (U ∩ C) (V \ C))
    (hv : Links (fun i j => R j i) (V ∩ C) (U \ C)) :
    Matching R U V ((U ∩ C) ∪ (V ∩ C)).card := by
  obtain ⟨f, hf, h1⟩ := hu
  obtain ⟨g, hg, h2⟩ := hv
  let P := U ∩ C
  let Q := V ∩ C
  let I := P ∪ Q
  let l : α → α := fun i => if i ∈ P then i else g i
  let r : α → α := fun i => if i ∈ P then f i else i
  have hp : ∀ i ∈ I, i ∈ P → i ∈ P := fun _ _ h => h
  have hq : ∀ i ∈ I, i ∉ P → i ∈ Q :=
    fun _ e h => (mem_union.mp e).resolve_left h
  refine ⟨I, l, r, rfl, ?_, ?_, ?_⟩
  · apply switch_inj I P Q (fun i => i ∈ P) (fun i => i) g
      (fun _ _ _ _ e => e) hg hp hq
    intro i hi j hj e
    have hc : i ∈ C := (mem_inter.mp hi).2
    rw [e] at hc
    exact (mem_sdiff.mp (h2 j hj).1).2 hc
  · apply switch_inj I P Q (fun i => i ∈ P) f (fun i => i)
      hf (fun _ _ _ _ e => e) hp hq
    intro i hi j hj e
    have hc : j ∈ C := (mem_inter.mp hj).2
    rw [← e] at hc
    exact (mem_sdiff.mp (h1 i hi).1).2 hc
  · intro i hi
    by_cases e : i ∈ P
    · simp only [l, r, if_pos e]
      exact ⟨(mem_inter.mp e).1, (mem_sdiff.mp (h1 i e).1).1, (h1 i e).2⟩
    · simp only [l, r, if_neg e]
      have hj := hq _ hi e
      exact ⟨(mem_sdiff.mp (h2 i hj).1).1, (mem_inter.mp hj).1, (h2 i hj).2⟩

theorem exact_cover : Claim := by
  intro β inst R F U V hFU hFV hUV
  classical
  let P : ℕ → Prop := fun n => ∃ C : Finset β, Menu R F U V C ∧ C.card = n
  have hP : ∃ n, P n := by
    refine ⟨(F ∪ U).card, F ∪ U, ⟨?_, ?_⟩, rfl⟩
    · exact fun _ h => mem_union.mpr (Or.inl h)
    · exact fun _ h _ _ _ => Or.inl (mem_union.mpr (Or.inr h))
  obtain ⟨C, hc, he⟩ := Nat.find_spec hP
  have hmin : ∀ D, Menu R F U V D → C.card ≤ D.card := by
    intro D hd
    rw [he]
    exact Nat.find_min' hP ⟨D, hd, rfl⟩
  have hL := replacement hFU hUV hc hmin
  have hR := replacement hFV hUV.symm (swap_menu hc)
    (fun D hd => hmin D (swap_menu hd))
  have hu := marriage R (U ∩ C).card (U ∩ C) (V \ C) (Nat.le_refl _) hL
  have hv := marriage (fun i j => R j i) (V ∩ C).card (V ∩ C) (U \ C) (Nat.le_refl _) hR
  let I := (U ∩ C) ∪ (V ∩ C)
  have hm : Matching R U V I.card := from_links hu hv
  have hcov : Menu R F U V (F ∪ I) := by
    constructor
    · exact fun _ h => mem_union.mpr (Or.inl h)
    · intro i hi j hj e
      rcases hc.2 i hi j hj e with a | b
      · exact Or.inl (mem_union.mpr (Or.inr (mem_union.mpr (Or.inl (mem_inter.mpr ⟨hi, a⟩)))))
      · exact Or.inr (mem_union.mpr (Or.inr (mem_union.mpr (Or.inr (mem_inter.mpr ⟨hj, b⟩)))))
  have eq : C.card = F.card + I.card := Nat.le_antisymm
    ((hmin _ hcov).trans (card_union_le _ _)) (weak hFU hFV hUV hc hm)
  refine ⟨C, I.card, hc, hm, eq, hmin, ?_⟩
  intro n hn
  have := weak hFU hFV hUV hc hn
  omega

#print axioms weak
#print axioms exact_cover

end FailureRecords.Singleton
end

section

/-! ## Matching lower and upper bounds for singleton queries -/

set_option autoImplicit false

namespace FailureRecords

open Finset

/-! ## Actual singleton scores and removing columns with at most one forced answer -/

namespace Prescription

variable {J : Type} [Fintype J] [DecidableEq J]

noncomputable def firstAbove (z : ℝ) : ℕ := Nat.find (exists_nat_gt z)

lemma hit (z : ℝ) (j : ℕ) : z < (j : ℝ) ↔ firstAbove z ≤ j := by
  unfold firstAbove
  exact ⟨fun h => Nat.find_min' (exists_nat_gt z) h, fun h =>
    lt_of_lt_of_le (Nat.find_spec (exists_nat_gt z)) (Nat.cast_le.mpr h)⟩

/-- The least nonnegative integer strictly above the crossing point. -/
noncomputable def threshold (s r s' r' : ℕ) (ε : ℝ) (c : ℕ) : ℕ :=
  let d := ((s + r : ℕ) : ℝ)
  let d' := ((s' + r' : ℕ) : ℝ)
  firstAbove ((ε * d * d' + d * (s' + (c : ℝ)) - d' * s) / (d + d'))

noncomputable def rescued (s r a : ℕ) : ℝ := ((s : ℝ) + a) / ↑(s + r)

theorem forced (s r s' r' : ℕ) (ε : ℝ) (c x y : ℕ)
    (hd : 0 < s + r) (hd' : 0 < s' + r') (hxy : x + y = c) :
    rescued s' r' y + ε < rescued s r x ↔ threshold s r s' r' ε c ≤ x := by
  let d := ((s + r : ℕ) : ℝ)
  let d' := ((s' + r' : ℕ) : ℝ)
  have hp : 0 < d := by unfold d; exact_mod_cast hd
  have hn : 0 < d' := by unfold d'; exact_mod_cast hd'
  have he : rescued s' r' y + ε = ((s' : ℝ) + ↑y + ε * d') / d' := by
    rw [add_div, mul_div_cancel_right₀ _ hn.ne']
    rfl
  have hc : (c : ℝ) = ↑x + ↑y := by exact_mod_cast hxy.symm
  rw [he]
  change ((s' : ℝ) + ↑y + ε * d') / d' < ((s : ℝ) + x) / d ↔
    firstAbove ((ε * d * d' + d * (s' + ↑c) - d' * s) / (d + d')) ≤ x
  rw [div_lt_div_iff₀ hn hp, ← hit, div_lt_iff₀ (add_pos hp hn), hc]
  constructor <;> intro h <;> linarith only [h]

def active (C p n : J → ℕ) (r₁ r₂ : ℕ) : Finset J :=
  univ.filter fun i => p i ≤ C i ∧ p i ≤ r₁ ∧ n i ≤ C i ∧ n i ≤ r₂

theorem incompatible (s r s' r' : ℕ) (ε : ℝ) (c : ℕ)
    (hd : 0 < s + r) (hd' : 0 < s' + r') (hε : 0 ≤ ε) :
    c < threshold s r s' r' ε c + threshold s' r' s r ε c := by
  apply lt_of_not_ge
  intro bad
  let x := threshold s r s' r' ε c
  let y := c - x
  have he : x + y = c := by unfold y x; omega
  have a := (forced s r s' r' ε c x y hd hd' he).mpr (le_refl _)
  have b := (forced s' r' s r ε c y x hd' hd (by omega)).mpr (by unfold y x; omega)
  linarith

/-- All exposure counts and the successful records are public.
    A message for a table is chosen before the column i is revealed. -/
def Responds {M : Type} (C : J → ℕ) (s r s' r' : ℕ) (ε : ℝ) (dec : M → J → Bool) :=
  ∀ (x y : J → ℕ), (∀ i, x i + y i = C i) → ∑ i, x i = r → ∑ i, y i = r' →
    ∃ m, ∀ i,
      let a := rescued s r (x i)
      let b := rescued s' r' (y i)
      max a b ≤ (if dec m i then a else b) + ε

theorem answer_iff (a b ε : ℝ) (hε : 0 ≤ ε) (z : Bool) :
    max a b ≤ (if z then a else b) + ε ↔
      (b + ε < a → z = true) ∧ (a + ε < b → z = false) := by
  cases z <;> simp [hε]

/-- Turn each possible decoder answer vector into its label on the active set. -/
def labels {M : Type} [Fintype M] (U : Finset J) (dec : M → J → Bool) :
    Finset (Finset J) :=
  univ.image fun m => U.filter fun j => dec m j

omit [Fintype J] in
theorem label_count {M : Type} [Fintype M] (U : Finset J) (dec : M → J → Bool) :
    (labels U dec).card ≤ Fintype.card M := by
  unfold labels
  exact card_image_le.trans (card_univ.le)

theorem from_dec {M : Type} [Fintype M] (C : J → ℕ) (s r s' r' : ℕ) (ε : ℝ)
    (hd : 0 < s + r) (hd' : 0 < s' + r') (hε : 0 ≤ ε) (dec : M → J → Bool)
    (ok : Responds C s r s' r' ε dec) :
    let p := fun i => threshold s r s' r' ε (C i)
    let n := fun i => threshold s' r' s r ε (C i)
    let U := active C p n r r'
    Usable C p n r r' U (labels U dec) := by
  intro p n U x y total hx hy
  obtain ⟨m, h⟩ := ok x y total hx hy
  refine ⟨U.filter (fun j => dec m j), mem_image.mpr ⟨m, mem_univ _, rfl⟩, filter_subset _ _, ?_⟩
  intro i hi
  have a := (answer_iff _ _ _ hε _).mp (h i)
  constructor
  · intro ha
    have hh := (forced s r s' r' ε _ _ _ hd hd' (total i)).mpr ha
    exact mem_filter.mpr ⟨hi, a.1 hh⟩
  · intro hb hmem
    have hrev : y i + x i = C i := by rw [Nat.add_comm, total]
    have hh := (forced s' r' s r ε _ _ _ hd' hd hrev).mpr hb
    have ht := (mem_filter.mp hmem).2
    change dec m i = true at ht
    rw [a.2 hh] at ht
    contradiction

def announce (C p : J → ℕ) (r : ℕ) (U : Finset J) (L : Finset (Finset J))
    (m : L) (i : J) : Bool :=
  if i ∈ U then decide (i ∈ m.val) else decide (p i ≤ C i ∧ p i ≤ r)

lemma point_le (x : J → ℕ) (r : ℕ) (hx : ∑ i, x i = r) (i : J) : x i ≤ r := by
  rw [← hx, ← add_sum_erase _ _ (mem_univ i)]
  exact Nat.le_add_right _ _

theorem to_dec (C : J → ℕ) (s r s' r' : ℕ) (ε : ℝ)
    (hd : 0 < s + r) (hd' : 0 < s' + r') (hε : 0 ≤ ε) (L : Finset (Finset J)) :
    let p := fun i => threshold s r s' r' ε (C i)
    let n := fun i => threshold s' r' s r ε (C i)
    let U := active C p n r r'
    Usable C p n r r' U L → Responds C s r s' r' ε (announce C p r U L) := by
  intro p n U ok x y total hx hy
  obtain ⟨H, hH, _, hs⟩ := ok x y total hx hy
  refine ⟨⟨H, hH⟩, fun i => ?_⟩
  apply (answer_iff _ _ _ hε _).mpr
  have hrev : y i + x i = C i := by rw [Nat.add_comm, total]
  rw [forced s r s' r' ε _ _ _ hd hd' (total i), forced s' r' s r ε _ _ _ hd' hd hrev]
  by_cases hi : i ∈ U
  · constructor
    · intro h
      have hm := (hs i hi).1 h
      simp [announce, hi, hm]
    · intro h
      have hm := (hs i hi).2 h
      simp [announce, hi, hm]
  · constructor
    · intro h
      have hl : p i ≤ C i := le_trans h ((Nat.le_add_right _ _).trans (total i).le)
      have hr : p i ≤ r := le_trans h (point_le _ _ hx i)
      simp [announce, hi, hl, hr]
    · intro h
      have hl : n i ≤ C i := le_trans h ((Nat.le_add_right _ _).trans hrev.le)
      have hr : n i ≤ r' := le_trans h (point_le _ _ hy i)
      have he : ¬(p i ≤ C i ∧ p i ≤ r) := fun hh =>
        hi (mem_filter.mpr ⟨mem_univ _, hh.1, hh.2, hl, hr⟩)
      simp only [announce, if_neg hi, decide_eq_false_iff_not]
      exact he

#print axioms forced
#print axioms from_dec
#print axioms to_dec

/-- Exact optimization for any two exposures. A label chosen before the
    singleton skill is a sufficient message. No finite message alphabet
    satisfying the same guarantee can be smaller. -/
def ExactClaim : Prop :=
  ∀ {J : Type} [Fintype J] [DecidableEq J] (C : J → ℕ)
    (s r s' r' : ℕ) (ε : ℝ), 0 < s + r → 0 < s' + r' → 0 ≤ ε →
    ∑ i, C i = r + r' →
    let p := fun i => threshold s r s' r' ε (C i)
    let n := fun i => threshold s' r' s r ε (C i)
    let U := active C p n r r'
    let F := fullSet U p n r r'
    let A := leftSet U p n r r'
    let B := rightSet U p n r r'
    ∃ (L : Finset (Finset J)) (m : ℕ),
      Responds C s r s' r' ε (announce C p r U L) ∧
      L.card = F.card + m ∧
      Singleton.Matching (step U) A B m ∧
      (∀ t, Singleton.Matching (step U) A B t → t ≤ m) ∧
      ∀ {M : Type} [Fintype M] (dec : M → J → Bool),
        Responds C s r s' r' ε dec → L.card ≤ Fintype.card M

theorem exact_singleton : ExactClaim := by
  intro J fj dj C s r s' r' ε hd hd' hε total p n U F A B
  have hp (i : J) (hi : i ∈ U) : p i ≤ C i := (mem_filter.mp hi).2.1
  have hn (i : J) (hi : i ∈ U) : n i ≤ C i := (mem_filter.mp hi).2.2.2.1
  have apart (i : J) (_hi : i ∈ U) : C i < p i + n i :=
    incompatible s r s' r' ε (C i) hd hd' hε
  have eqv (L : Finset (Finset J)) :
      Usable C p n r r' U L ↔ Singleton.Menu (step U) F A B L :=
    singleton_graph C p n r r' U total hp hn apart L
  obtain ⟨hFA, hFB, hAB⟩ := disjoint_sets U p n r r'
  obtain ⟨L, m, feasible, matched, size, hmin, hmax⟩ :=
    Singleton.exact_cover (step U) F A B hFA hFB hAB
  refine ⟨L, m, ?_, size, matched, hmax, ?_⟩
  · exact to_dec C s r s' r' ε hd hd' hε L ((eqv L).mpr feasible)
  · intro M fm dec ok
    have hL := from_dec C s r s' r' ε hd hd' hε dec ok
    exact (hmin _ ((eqv _).mp hL)).trans (label_count U dec)

theorem acceptedSingleton : ExactClaim := exact_singleton

#print axioms acceptedSingleton

/-! ## Fixed-length messages and fractional singleton skills

The fractional decoder may use the repair strength. If both actions are
legal before any repair, the full-strength answer works at every strength.
-/

noncomputable def atStrength (s r x : ℕ) (v : ℝ) : ℝ :=
  ((s : ℝ) + v * x) / ↑(s + r)

def Fractional {M : Type} (C : J → ℕ) (s r s' r' : ℕ) (ε : ℝ)
    (dec : M → J → ℝ → Bool) :=
  ∀ (x y : J → ℕ), (∀ i, x i + y i = C i) → ∑ i, x i = r → ∑ i, y i = r' →
    ∃ m, ∀ i v, 0 ≤ v → v ≤ 1 →
      let a := atStrength s r (x i) v
      let b := atStrength s' r' (y i) v
      max a b ≤ (if dec m i v then a else b) + ε

/-- There is one maximum matching size m. Every finite message alphabet
    of size at least |F|+m suffices and every smaller one fails. This
    includes Fin (2^b) for every fixed bit length b. -/
def AlphabetClaim : Prop :=
  ∀ {J : Type} [Fintype J] [DecidableEq J] (C : J → ℕ)
    (s r s' r' : ℕ) (ε : ℝ), 0 < s + r → 0 < s' + r' → 0 ≤ ε →
    ∑ i, C i = r + r' →
    let p := fun i => threshold s r s' r' ε (C i)
    let n := fun i => threshold s' r' s r ε (C i)
    let U := active C p n r r'
    let F := fullSet U p n r r'
    let A := leftSet U p n r r'
    let B := rightSet U p n r r'
    ∃ m, Singleton.Matching (step U) A B m ∧
      (∀ t, Singleton.Matching (step U) A B t → t ≤ m) ∧
      ∀ {M : Type} [Fintype M],
        ((∃ dec : M → J → Bool, Responds C s r s' r' ε dec) ↔
          F.card + m ≤ Fintype.card M) ∧
        (rescued s r 0 ≤ rescued s' r' 0 + ε → rescued s' r' 0 ≤ rescued s r 0 + ε →
          ((∃ dec : M → J → ℝ → Bool, Fractional C s r s' r' ε dec) ↔
            F.card + m ≤ Fintype.card M))

theorem affine (s r x : ℕ) (v : ℝ) :
    atStrength s r x v = (1-v) * rescued s r 0 + v * rescued s r x := by
  simp only [atStrength, rescued, Nat.cast_zero, div_eq_mul_inv]
  ring

theorem scaled (a b z z' v ε : ℝ) (d : Bool) (hv : 0 ≤ v) (hv' : v ≤ 1)
    (hz : z ≤ z' + ε) (hz' : z' ≤ z + ε)
    (_hε : 0 ≤ ε) (ok : max a b ≤ (if d then a else b) + ε) :
    let x := (1-v)*z + v*a
    let y := (1-v)*z' + v*b
    max x y ≤ (if d then x else y) + ε := by
  have g₁ := mul_le_mul_of_nonneg_left hz (sub_nonneg.mpr hv')
  have g₂ := mul_le_mul_of_nonneg_left hz' (sub_nonneg.mpr hv')
  have h₁ := mul_le_mul_of_nonneg_left ((max_le_iff.mp ok).1) hv
  have h₂ := mul_le_mul_of_nonneg_left ((max_le_iff.mp ok).2) hv
  intro x y
  unfold x y
  cases d <;> simp only [Bool.false_eq_true, ↓reduceIte] at h₁ h₂ ⊢ <;>
    apply max_le <;> linarith

omit [DecidableEq J] in
theorem fractional_iff {M : Type} (C : J → ℕ) (s r s' r' : ℕ) (ε : ℝ)
    (hε : 0 ≤ ε) (hz : rescued s r 0 ≤ rescued s' r' 0 + ε)
    (hz' : rescued s' r' 0 ≤ rescued s r 0 + ε) :
    (∃ dec : M → J → ℝ → Bool, Fractional C s r s' r' ε dec) ↔
      ∃ dec : M → J → Bool, Responds C s r s' r' ε dec := by
  constructor
  · rintro ⟨dec, ok⟩
    refine ⟨fun m i => dec m i 1, fun x y total hx hy => ?_⟩
    obtain ⟨m, hm⟩ := ok x y total hx hy
    refine ⟨m, fun i => ?_⟩
    simpa only [atStrength, rescued, one_mul] using hm i 1 zero_le_one le_rfl
  · rintro ⟨dec, ok⟩
    refine ⟨fun m i _ => dec m i, fun x y total hx hy => ?_⟩
    obtain ⟨m, hm⟩ := ok x y total hx hy
    refine ⟨m, fun i v hv hv' => ?_⟩
    simp only [affine]
    exact scaled _ _ _ _ _ _ _ hv hv' hz hz' hε (hm i)

theorem acceptedAlphabet : AlphabetClaim := by
  intro J fj dj C s r s' r' ε hd hd' hε total p n U F A B
  obtain ⟨L, m, ok, size, hm, hmax, hmin⟩ :=
    acceptedSingleton C s r s' r' ε hd hd' hε total
  refine ⟨m, hm, hmax, ?_⟩
  intro M fm
  have result : (∃ dec : M → J → Bool, Responds C s r s' r' ε dec) ↔
      F.card + m ≤ Fintype.card M := by
    constructor
    · rintro ⟨dec, good⟩
      exact size.symm.le.trans (hmin dec good)
    · intro good
      have hc : Fintype.card L ≤ Fintype.card M := by
        rw [Fintype.card_coe, size]
        exact good
      obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
      let d := announce C p r U L
      let z : M → J → Bool := fun _ _ => false
      refine ⟨Function.extend e d z, fun x y h hx hy => ?_⟩
      obtain ⟨i, hi⟩ := ok x y h hx hy
      refine ⟨e i, ?_⟩
      rw [e.injective.extend_apply]
      exact hi
  exact ⟨result, fun hz hz' =>
    (fractional_iff C s r s' r' ε hε hz hz').trans result⟩

#print axioms fractional_iff
#print axioms acceptedAlphabet

end Prescription

end FailureRecords
end

section

/-! ## An explicit encoder at any fixed bit budget -/

set_option autoImplicit false

namespace FailureRecords.Prescription

variable {J : Type} [Fintype J]

abbrev Inputs (C : J → ℕ) (r r' : ℕ) :=
  {xy : (J → ℕ) × (J → ℕ) //
    (∀ i, xy.1 i + xy.2 i = C i) ∧ ∑ i, xy.1 i = r ∧ ∑ i, xy.2 i = r'}

noncomputable def pointScore (C : J → ℕ) (s r s' r' : ℕ)
    (xy : Inputs C r r') (i : J) (a : Bool) : ℝ :=
  if a then rescued s r (xy.val.1 i) else rescued s' r' (xy.val.2 i)

theorem precommit {M : Type} (C : J → ℕ) (s r s' r' : ℕ) (ε : ℝ)
    (dec : M → J → Bool) :
    Responds C s r s' r' ε dec ↔
      ∃ enc : Inputs C r r' → M, Good (pointScore C s r s' r') ε enc dec := by
  constructor
  · intro ok
    have h (xy : Inputs C r r') :
        ∃ m : M, ∀ i a, pointScore C s r s' r' xy i a ≤
          pointScore C s r s' r' xy i (dec m i) + ε := by
      obtain ⟨m, hm⟩ := ok xy.val.1 xy.val.2 xy.property.1 xy.property.2.1 xy.property.2.2
      refine ⟨m, fun i a => ?_⟩
      cases a
      · exact (max_le_iff.mp (hm i)).2
      · exact (max_le_iff.mp (hm i)).1
    exact ⟨fun xy => Classical.choose (h xy), fun xy => Classical.choose_spec (h xy)⟩
  · rintro ⟨enc, ok⟩ x y h hx hy
    let xy : Inputs C r r' := ⟨(x, y), h, hx, hy⟩
    exact ⟨enc xy, fun i => max_le (ok xy i true) (ok xy i false)⟩

/-- The same score and quantifier order as in DecisionClaim, with a
    fixed b-bit encoder, at any supplied maximum matching. -/
def BitsClaim : Prop :=
  ∀ {J : Type} [Fintype J] [DecidableEq J] (C : J → ℕ)
    (s r s' r' : ℕ) (ε : ℝ), 0 < s + r → 0 < s' + r' → 0 ≤ ε →
    ∑ i, C i = r + r' →
    let p := fun i => threshold s r s' r' ε (C i)
    let n := fun i => threshold s' r' s r ε (C i)
    let U := active C p n r r'
    let F := fullSet U p n r r'
    let A := leftSet U p n r r'
    let B := rightSet U p n r r'
    ∀ m, Singleton.Matching (step U) A B m →
    (∀ t, Singleton.Matching (step U) A B t → t ≤ m) →
    ∀ b : ℕ,
      (∃ (enc : Inputs C r r' → Fin (2 ^ b)) (dec : Fin (2 ^ b) → J → Bool),
        Good (pointScore C s r s' r') ε enc dec) ↔ F.card + m ≤ 2 ^ b

theorem acceptedBits : BitsClaim := by
  intro J fj dj C s r s' r' ε hd hd' hε total p n U F A B m hm hmax b
  obtain ⟨t, ht, best, result⟩ := acceptedAlphabet C s r s' r' ε hd hd' hε total
  have hmt : t = m := le_antisymm (hmax t ht) (best m hm)
  have h := (@result (Fin (2 ^ b)) _).1
  rw [Fintype.card_fin, hmt] at h
  refine Iff.trans ?_ h
  constructor
  · rintro ⟨enc, dec, good⟩
    exact ⟨dec, (precommit C s r s' r' ε dec).mpr ⟨enc, good⟩⟩
  · rintro ⟨dec, ok⟩
    obtain ⟨enc, good⟩ := (precommit C s r s' r' ε dec).mp ok
    exact ⟨enc, dec, good⟩

#print axioms precommit
#print axioms acceptedBits

end FailureRecords.Prescription
end

section

/-! ## Every positive baseline at zero tolerance

For a singleton skill of strength u the score difference is g - u d.
Once action 1 has a positive lead g, clipping each slope d from below
at g determines exactly which inputs may share a message.
-/

set_option autoImplicit false

namespace FailureRecords.Clip

open Prescription

abbrev Strength := {u : ℝ // 0 ≤ u ∧ u ≤ 1}

noncomputable def Key {X J : Type} (g : ℝ) (d : X → J → ℝ) (x : X) (j : J) := max g (d x j)

def Claim : Prop :=
  ∀ {X J M : Type} (g : ℝ) (d : X → J → ℝ)
    (v : X → (J × Strength) → Bool → ℝ),
    0 < g → (∀ x j u, v x (j,u) true - v x (j,u) false = g - u.val * d x j) →
    ∀ enc : X → M, (∃ dec, Good v 0 enc dec) ↔
      ∀ x y, enc x = enc y → Key g d x = Key g d y

lemma crosses {g a b : ℝ} (hg : 0 < g) (h : max g a < max g b) :
    ∃ u : Strength, u.val * a < g ∧ g < u.val * b := by
  have hb := (lt_max_iff.mp h).resolve_left (not_lt.mpr (le_max_left _ _))
  let m := (max g a + b)/2
  have lo : max g a < m := by unfold m; linarith
  have hi : m < b := by unfold m; linarith
  have hm := lt_of_le_of_lt (le_max_left _ _) lo
  have pos := hg.trans hm
  refine ⟨⟨g/m, div_nonneg hg.le pos.le, (div_le_iff₀ pos).mpr (by linarith)⟩, ?_, ?_⟩
  · change g/m * a < g
    rw [div_mul_eq_mul_div, div_lt_iff₀ pos]
    exact mul_lt_mul_of_pos_left (lt_of_le_of_lt (le_max_right _ _) lo) hg
  · change g < g/m * b
    rw [div_mul_eq_mul_div, lt_div_iff₀ pos]
    exact mul_lt_mul_of_pos_left hi hg

theorem acceptedClip : Claim := by
  intro X J M g d v hg hv enc
  rw [decision v 0 le_rfl enc]
  constructor
  · intro ok x y he
    have ordered (z w : X) (eq : enc z = enc w) (j : J) :
        Key g d w j ≤ Key g d z j := by
      apply le_of_not_gt
      intro h
      obtain ⟨u, ha, hb⟩ := crosses (a := d z j) (b := d w j) hg h
      exact ok z w eq ⟨(j,u), by linarith [hv z j u], by linarith [hv w j u]⟩
    exact funext fun j => le_antisymm (ordered y x he.symm j) (ordered x y he j)
  · rintro same x y he ⟨⟨j,u⟩, a, b⟩
    have eq := congrFun (same x y he) j
    have lo : u.val * Key g d x j ≤ g := by
      unfold Key
      rcases max_choice g (d x j) with h | h
      · rw [h]
        exact mul_le_of_le_one_left hg.le u.property.2
      · rw [h]
        linarith [hv x j u]
    rw [eq] at lo
    have hi : g < u.val * d y j := by linarith [hv y j u]
    exact (not_le.mpr hi) ((mul_le_mul_of_nonneg_left (le_max_right g (d y j)) u.property.1).trans lo)

/-- Message alphabets are sufficient precisely when they can contain
    one distinct symbol per realized vector. This form needs no finiteness
    assumption on a space of real-valued skills. -/
theorem messages {X J M : Type} (g : ℝ) (d : X → J → ℝ)
    (v : X → (J × Strength) → Bool → ℝ) (hg : 0 < g)
    (hv : ∀ x j u, v x (j,u) true - v x (j,u) false = g - u.val * d x j) :
    (∃ enc : X → M, ∃ dec : M → (J × Strength) → Bool, Good v 0 enc dec) ↔ Nonempty (Set.range (Key g d) ↪ M) := by
  constructor
  · rintro ⟨enc, ok⟩
    have same := (acceptedClip g d v hg hv enc).mp ok
    have realized (z : Set.range (Key g d)) : ∃ x, Key g d x = z.val := z.property
    let pick : Set.range (Key g d) → X := fun z => Classical.choose (realized z)
    have spec (z : Set.range (Key g d)) : Key g d (pick z) = z.val :=
      Classical.choose_spec (realized z)
    refine ⟨⟨fun z => enc (pick z), ?_⟩⟩
    intro z w he
    exact Subtype.ext ((spec z).symm.trans ((same _ _ he).trans (spec w)))
  · rintro ⟨e⟩
    let enc := fun x => e ⟨Key g d x, x, rfl⟩
    refine ⟨enc, (acceptedClip g d v hg hv enc).mpr ?_⟩
    intro x y he
    have eq : (⟨Key g d x, x, rfl⟩ : Set.range (Key g d)) = ⟨Key g d y, y, rfl⟩ := e.injective he
    exact congrArg Subtype.val eq

theorem data (s r s' r' x y : ℕ) (u : ℝ) :
    atStrength s r x u - atStrength s' r' y u =
      (rescued s r 0 - rescued s' r' 0) -
      u * (↑y / ↑(s' + r') - ↑x / ↑(s + r)) := by
  simp only [atStrength, rescued, Nat.cast_zero, div_eq_mul_inv]
  ring

#print axioms acceptedClip
#print axioms messages
#print axioms data

variable {J : Type} [Fintype J]

noncomputable def slopes (C : J → ℕ) (s r s' r' : ℕ)
    (x : Inputs C r r') (j : J) : ℝ :=
  ↑(x.val.2 j) / ↑(s' + r') - ↑(x.val.1 j) / ↑(s + r)

noncomputable def score (C : J → ℕ) (s r s' r' : ℕ)
    (x : Inputs C r r') (q : J × Strength) (a : Bool) : ℝ :=
  if a then atStrength s r (x.val.1 q.1) q.2.val
    else atStrength s' r' (x.val.2 q.1) q.2.val

theorem actual {M : Type} (C : J → ℕ) (s r s' r' : ℕ)
    (lead : 0 < rescued s r 0 - rescued s' r' 0) :
    (∃ enc : Inputs C r r' → M, ∃ dec : M → (J × Strength) → Bool,
      Good (score C s r s' r') 0 enc dec) ↔
      Nonempty (Set.range (Key (rescued s r 0 - rescued s' r' 0)
        (slopes C s r s' r')) ↪ M) :=
  messages _ (slopes C s r s' r') (score C s r s' r') lead (fun x j u => data s r s' r' (x.val.1 j) (x.val.2 j) u.val)

#print axioms actual

end FailureRecords.Clip
end

section

/-! ## Beyond the baseline condition

For each r, two columns and unequal initial successes permit a constant
binary message budget but distinguish r+1 tables with fractional repairs.
-/

set_option autoImplicit false

namespace FailureRecords.Contrast

open Prescription

def cap (r : ℕ) (b : Bool) := if b then r+1 else r

def X (r : ℕ) (i : Fin (r+1)) (b : Bool) := if b then i.val else r-i.val

def Y (r : ℕ) (i : Fin (r+1)) (b : Bool) := if b then r+1-i.val else i.val

noncomputable def D (r : ℕ) (i : Fin (r+1)) (b : Bool) : ℝ :=
  if b then (r : ℝ)+1-2*i.val else 2*(i.val : ℝ)-r

def ContrastClaim : Prop :=
  ∀ (r : ℕ) (ε : ℝ), 0 ≤ ε → ε * (↑r+1) * r < 1 →
    (∃ dec : Bool → Bool → Bool, Responds (cap r) 1 r 0 (r+1) ε dec) ∧
    ∀ {M : Type} [Fintype M],
      (∃ dec : M → Bool → ℝ → Bool, Fractional (cap r) 1 r 0 (r+1) ε dec) ↔
        r+1 ≤ Fintype.card M

lemma rows (r : ℕ) (i : Fin (r+1)) :
    (∀ b, X r i b + Y r i b = cap r b) ∧
    (∑ b, X r i b) = r ∧ (∑ b, Y r i b) = r+1 := by
  constructor
  · intro b
    cases b <;> simp [X, Y, cap]
    all_goals omega
  · simp [X, Y]
    omega

lemma recover (r : ℕ) (x y : Bool → ℕ)
    (c : ∀ b, x b + y b = cap r b) (hx : ∑ b, x b = r) :
    ∃ i : Fin (r+1), x = X r i ∧ y = Y r i := by
  have ct := c true
  have cf := c false
  simp [cap] at ct cf hx
  refine ⟨⟨x true, by omega⟩, ?_, ?_⟩
  · funext b
    cases b <;> simp [X]
    all_goals omega
  · funext b
    cases b <;> simp [Y] <;> omega

lemma difference (r : ℕ) (i : Fin (r+1)) (b : Bool) (u : ℝ) :
    atStrength 1 r (X r i b) u - atStrength 0 (r+1) (Y r i b) u =
      (1 - u * D r i b) / ((r : ℝ) + 1) := by
  have h : i.val ≤ r := by omega
  have h' : i.val ≤ r+1 := by omega
  cases b <;> simp [atStrength, X, Y, D, Nat.cast_sub h, Nat.cast_sub h'] <;> ring

lemma correct (r : ℕ) (i : Fin (r+1)) (b : Bool) (u : ℝ) (a : Bool) :
    let x := atStrength 1 r (X r i b) u
    let y := atStrength 0 (r+1) (Y r i b) u
    max x y ≤ (if a then x else y) + 0 ↔
      (u * D r i b < 1 → a = true) ∧ (1 < u * D r i b → a = false) := by
  intro x y
  have hp : 0 < (r : ℝ)+1 := by exact_mod_cast Nat.succ_pos r
  have eq : x - y = _ := difference r i b u
  have hyx : y < x ↔ u * D r i b < 1 := by
    rw [← sub_pos, eq, lt_div_iff₀ hp]
    constructor <;> intro h <;> linarith
  have hxy : x < y ↔ 1 < u * D r i b := by
    rw [← sub_neg, eq, div_lt_iff₀ hp]
    constructor <;> intro h <;> linarith
  rw [answer_iff x y 0 le_rfl a, add_zero, add_zero, hyx, hxy]

lemma correctAt (r : ℕ) (i : Fin (r+1)) (b : Bool) (u : ℝ) (a : Bool)
    (ε : ℝ) (hε : 0 ≤ ε) :
    let x := atStrength 1 r (X r i b) u
    let y := atStrength 0 (r+1) (Y r i b) u
    max x y ≤ (if a then x else y) + ε ↔
      (u * D r i b + ε * (↑r + 1) < 1 → a = true) ∧
      (1 + ε * (↑r + 1) < u * D r i b → a = false) := by
  intro x y
  have hp : 0 < (r : ℝ)+1 := by exact_mod_cast Nat.succ_pos r
  have eq : x - y = _ := difference r i b u
  have hyx : y + ε < x ↔ u * D r i b + ε * (↑r + 1) < 1 := by
    rw [add_comm y, ← lt_sub_iff_add_lt, eq, lt_div_iff₀ hp]
    constructor <;> intro h <;> linarith
  have hxy : x + ε < y ↔ 1 + ε * (↑r + 1) < u * D r i b := by
    have aux : x + ε < y ↔ x - y < -ε := by constructor <;> intro h <;> linarith
    rw [aux, eq, div_lt_iff₀ hp]
    constructor <;> intro h <;> linarith
  rw [answer_iff x y ε hε a, hyx, hxy]

lemma between (a b R η : ℝ) (ha : 2 ≤ a) (hb : b+2 ≤ a)
    (hu : a ≤ R + 1) (hη : 0 ≤ η) (he : η * R < 1) :
    ∃ u : ℝ, 0 ≤ u ∧ u ≤ 1 ∧ 1 + η < u*a ∧ u*b + η < 1 := by
  have pos : 0 < a-1 := by linarith
  have tight := mul_le_mul_of_nonneg_left (show a-1 ≤ R by linarith) hη
  refine ⟨1/(a-1), div_nonneg zero_le_one pos.le,
    (div_le_iff₀ pos).mpr (by linarith), ?_, ?_⟩
  · rw [div_mul_eq_mul_div, lt_div_iff₀ pos]
    linarith
  · rw [← lt_sub_iff_add_lt, div_mul_eq_mul_div, div_lt_iff₀ pos]
    linarith

theorem distinguish (r : ℕ) (i j : Fin (r+1)) (h : i < j)
    (η : ℝ) (hη : 0 ≤ η) (he : η * r < 1) :
    ∃ (b : Bool) (u : ℝ), 0 ≤ u ∧ u ≤ 1 ∧
      ((1 + η < u * D r i b ∧ u * D r j b + η < 1) ∨
       (1 + η < u * D r j b ∧ u * D r i b + η < 1)) := by
  have gap : (i.val : ℝ) + 1 ≤ j.val := by
    exact_mod_cast (show i.val + 1 ≤ j.val from h)
  by_cases hsmall : 2 * i.val < r
  · have small : 2 * (i.val : ℝ) + 1 ≤ r := by
      exact_mod_cast (show 2 * i.val + 1 ≤ r from hsmall)
    have h₀' : (0 : ℝ) ≤ i.val := Nat.cast_nonneg _
    obtain ⟨u, h₀, h₁, ht⟩ := between (D r i true) (D r j true) r η
      (by simp [D]; linarith) (by simp [D]; linarith)
      (by simp only [D, ↓reduceIte]; linarith) hη he
    exact ⟨true, u, h₀, h₁, Or.inl ht⟩
  · have large : (r : ℝ) ≤ 2 * (i.val : ℝ) := by exact_mod_cast le_of_not_gt hsmall
    have lim : (j.val : ℝ) ≤ r := by exact_mod_cast (show j.val ≤ r by omega)
    obtain ⟨u, h₀, h₁, ht⟩ := between (D r j false) (D r i false) r η
      (by simp [D]; linarith) (by simp [D]; linarith)
      (by simp only [D, Bool.false_eq_true, ↓reduceIte]; linarith) hη he
    exact ⟨false, u, h₀, h₁, Or.inr ht⟩

theorem lower (r : ℕ) (ε : ℝ) (hε : 0 ≤ ε) (heBound : ε * (↑r+1) * r < 1)
    {M : Type} [Fintype M] (dec : M → Bool → ℝ → Bool)
    (ok : Fractional (cap r) 1 r 0 (r+1) ε dec) :
    r+1 ≤ Fintype.card M := by
  have h (i : Fin (r+1)) :
      ∃ m : M, ∀ b (u : ℝ), 0 ≤ u → u ≤ 1 →
        (u * D r i b + ε * (↑r+1) < 1 → dec m b u = true) ∧
        (1 + ε * (↑r+1) < u * D r i b → dec m b u = false) := by
    obtain ⟨hc, hx, hy⟩ := rows r i
    obtain ⟨m, hm⟩ := ok _ _ hc hx hy
    exact ⟨m, fun b u h₀ h₁ => (correctAt r i b u _ ε hε).mp (hm b u h₀ h₁)⟩
  let msg := fun i => Classical.choose (h i)
  have ne (i j : Fin (r+1)) (hlt : i < j) : msg i ≠ msg j := by
    intro he
    obtain ⟨b, u, h₀, h₁, sep⟩ := distinguish r i j hlt _
      (mul_nonneg hε (add_nonneg (Nat.cast_nonneg _) zero_le_one)) heBound
    have hi := Classical.choose_spec (h i) b u h₀ h₁
    have hj := Classical.choose_spec (h j) b u h₀ h₁
    unfold msg at he
    rw [he] at hi
    rcases sep with ⟨a, c⟩ | ⟨a, c⟩
    · exact Bool.false_ne_true ((hi.2 a).symm.trans (hj.1 c))
    · exact Bool.false_ne_true ((hj.2 a).symm.trans (hi.1 c))
  have injective : Function.Injective msg := by
    intro i j he
    rcases lt_trichotomy i j with hlt | eq | hgt
    · exact False.elim (ne i j hlt he)
    · exact eq
    · exact False.elim (ne j i hgt he.symm)
  simpa using Fintype.card_le_of_injective msg injective

theorem binary (r : ℕ) :
    Responds (cap r) 1 r 0 (r+1) 0 (fun m b : Bool => if m then !b else b) := by
  intro x y hc hx _
  obtain ⟨i, rfl, rfl⟩ := recover r x y hc hx
  by_cases h : 2 * i.val ≤ r
  · have he : 2 * (i.val : ℝ) ≤ r := by exact_mod_cast h
    refine ⟨true, fun b => ?_⟩
    have g := (correct r i b 1 (!b)).mpr (by cases b <;> simp [D] <;> linarith)
    simpa only [atStrength, rescued, one_mul, if_true] using g
  · have he : (r : ℝ)+1 ≤ 2 * (i.val : ℝ) := by
      exact_mod_cast (show r + 1 ≤ 2 * i.val by omega)
    refine ⟨false, fun b => ?_⟩
    have g := (correct r i b 1 b).mpr (by cases b <;> simp [D] <;> linarith)
    simpa only [atStrength, rescued, one_mul, Bool.false_eq_true, if_false] using g

theorem binary_lower (r : ℕ) (hr : 0 < r) (ε : ℝ) (hε : 0 ≤ ε)
    (he : ε * (↑r+1) * r < 1) {M : Type} [Fintype M]
    (dec : M → Bool → Bool) (ok : Responds (cap r) 1 r 0 (r+1) ε dec) :
    2 ≤ Fintype.card M := by
  have h (i : Fin (r+1)) : ∃ m,
      (D r i true + ε * (↑r+1) < 1 → dec m true = true) ∧
      (1 + ε * (↑r+1) < D r i true → dec m true = false) := by
    obtain ⟨hc, hx, hy⟩ := rows r i
    obtain ⟨m, hm⟩ := ok _ _ hc hx hy
    have hh := correctAt r i true 1 (dec m true) ε hε
    simp only [atStrength, one_mul] at hh
    exact ⟨m, hh.mp (hm true)⟩
  have pos : (1 : ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r from hr)
  have ht := mul_le_mul_of_nonneg_left pos
    (mul_nonneg hε (add_nonneg (Nat.cast_nonneg r) zero_le_one))
  obtain ⟨m, _, hm⟩ := h ⟨0, by omega⟩
  obtain ⟨n, hn, _⟩ := h ⟨r, by omega⟩
  have a := hm (by simp [D]; linarith)
  have b := hn (by simp [D]; linarith)
  apply Fintype.one_lt_card_iff_nontrivial.mpr
  refine ⟨⟨m, n, fun he => ?_⟩⟩
  rw [he, b] at a
  contradiction

theorem acceptedContrast : ContrastClaim := by
  intro r ε hε he
  refine ⟨⟨fun m b : Bool => if m then !b else b, ?_⟩, ?_⟩
  · intro x y c hx hy
    obtain ⟨m, hm⟩ := binary r x y c hx hy
    exact ⟨m, fun b => (hm b).trans (add_le_add (le_refl _) hε)⟩
  intro M fm
  constructor
  · rintro ⟨dec, ok⟩
    exact lower r ε hε he dec ok
  · intro size
    have hc : Fintype.card (Fin (r+1)) ≤ Fintype.card M := by simpa using size
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
    let d := fun (i : Fin (r+1)) (b : Bool) (u : ℝ) => decide (u * D r i b ≤ 1)
    let z : M → Bool → ℝ → Bool := fun _ _ _ => false
    refine ⟨Function.extend e d z, fun x y h hx _ => ?_⟩
    obtain ⟨i, rfl, rfl⟩ := recover r x y h hx
    refine ⟨e i, ?_⟩
    rw [e.injective.extend_apply]
    intro b u _ _
    refine le_trans ((correct r i b u (d i b u)).mpr ?_) (add_le_add (le_refl _) hε)
    exact ⟨fun a => decide_eq_true a.le, fun a => decide_eq_false (not_le.mpr a)⟩

#print axioms distinguish
#print axioms lower
#print axioms binary
#print axioms binary_lower
#print axioms acceptedContrast

end FailureRecords.Contrast
end

section

/-!
The public probability p is the marginal probability of a positive decision
at a fixed input and sign query.  The only randomness averaged explicitly
here is that of independent fair query signs.  The data signs are fixed.
-/

namespace FailureRecords.Correlation
noncomputable section

abbrev Signs (n : ℕ) := Fin n → Bool

def prepend {n : ℕ} (a : Bool) (y : Signs n) : Signs (n + 1) :=
  Fin.cases a y

def rest {n : ℕ} {α : Type} (f : Fin (n+1) → α) : Fin n → α :=
  fun i => f i.succ

/-- Independent signs, each branch taken with probability one half. -/
def mean : {n : ℕ} → (Signs n → ℝ) → ℝ
  | 0, f => f (fun i => Fin.elim0 i)
  | _+1, f =>
    (mean (fun y => f (prepend true y)) + mean (fun y => f (prepend false y))) / 2

def dot : {n : ℕ} → (Fin n → ℝ) → Signs n → ℝ
  | 0, _, _ => 0
  | _+1, x, y => (if y 0 then x 0 else -(x 0)) + dot (rest x) (rest y)

/-- Independent statement. The positive and negative implications leave
the boundary and the entire indifference region unconstrained. -/
def Claim : Prop :=
  ∀ {n : ℕ} (s : ℝ), 0 < s → s ^ 2 = (n : ℝ) →
  ∀ (x b : Fin n → ℝ), (∀ i, x i = 1 ∨ x i = -1) → (∀ i, |b i| ≤ 1 / 31) →
  ∀ (p : Signs n → ℝ), (∀ y, 0 ≤ p y ∧ p y ≤ 1) →
  (∀ y, s / 16 < dot x y + dot b y → 2 / 3 ≤ p y) →
  (∀ y, dot x y + dot b y < -(s / 16) → p y ≤ 1 / 3) →
  s / 16 ≤ mean (fun y => (2 * p y - 1) * dot x y)

variable {n : ℕ}

lemma mean_const (c : ℝ) : mean (n := n) (fun _ => c) = c := by
  induction n with
  | zero => rfl
  | succ n ih => rw [mean, ih]; ring

lemma mean_le {f g : Signs n → ℝ} (h : ∀ y, f y ≤ g y) : mean f ≤ mean g := by
  induction n with
  | zero => exact h _
  | succ n ih =>
    rw [mean, mean]
    exact div_le_div_of_nonneg_right (add_le_add (ih fun y => h (prepend true y))
      (ih fun y => h (prepend false y))) (by norm_num)

lemma mean_add (f g : Signs n → ℝ) :
    mean (fun y => f y + g y) = mean f + mean g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [mean, mean, mean]
    rw [ih (fun y => f (prepend true y)) (fun y => g (prepend true y)),
        ih (fun y => f (prepend false y)) (fun y => g (prepend false y))]
    ring

lemma mean_scale (a : ℝ) (f : Signs n → ℝ) :
    mean (fun y => a * f y) = a * mean f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [mean, mean]
    rw [ih (fun y => f (prepend true y)), ih (fun y => f (prepend false y))]
    ring

lemma dot_true (x : Fin (n + 1) → ℝ) (y : Signs n) :
    dot x (prepend true y) = x 0 + dot (rest x) y := by
  rw [dot]
  rfl

lemma dot_false (x : Fin (n + 1) → ℝ) (y : Signs n) :
    dot x (prepend false y) = -(x 0) + dot (rest x) y := by
  rw [dot]
  rfl

lemma second (x : Fin n → ℝ) (hx : ∀ i, x i ^ 2 = 1) (a : ℝ) :
    mean (fun y => (a + dot x y) ^ 2) = a ^ 2 + (n : ℝ) := by
  induction n generalizing a with
  | zero => simp [mean, dot]
  | succ n ih =>
    have ht : ∀ i, rest x i ^ 2 = 1 := fun i => hx i.succ
    rw [mean]
    simp only [dot_true, dot_false, ← add_assoc,
      ih (rest x) ht (a + x 0), ih (rest x) ht (a + -x 0), Nat.cast_succ]
    linarith only [hx 0]

lemma second_upper (b : Fin n → ℝ) (hb : ∀ i, |b i| ≤ 1 / 31) (a : ℝ) :
    mean (fun y => (a + dot b y) ^ 2) ≤ a ^ 2 + (n : ℝ) / 31 ^ 2 := by
  induction n generalizing a with
  | zero => simp [mean, dot]
  | succ n ih =>
    have ht : ∀ i, |rest b i| ≤ 1 / 31 := fun i => hb i.succ
    have hh : b 0 ^ 2 ≤ (1 / 31 : ℝ) ^ 2 := by
      have h := abs_le.mp (hb 0)
      nlinarith only [mul_nonneg (sub_nonneg.mpr h.2) (sub_nonneg.mpr h.1)]
    rw [mean]
    simp only [dot_true, dot_false, ← add_assoc, Nat.cast_succ]
    linarith only [hh, ih (rest b) ht (a + b 0), ih (rest b) ht (a + -b 0)]

lemma fourth (x : Fin n → ℝ) (hx : ∀ i, x i ^ 2 = 1) (a : ℝ) :
    mean (fun y => (a + dot x y) ^ 4) ≤ a ^ 4 + 6 * a ^ 2 * n + 3 * (n : ℝ) ^ 2 := by
  induction n generalizing a with
  | zero => simp [mean, dot]
  | succ n ih =>
    have ht : ∀ i, rest x i ^ 2 = 1 := fun i => hx i.succ
    have hh : x 0 ^ 4 = 1 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hx 0, one_pow]
    rw [mean]
    simp only [dot_true, dot_false, ← add_assoc, Nat.cast_succ]
    linarith only [hh, congrArg (fun z : ℝ => a ^ 2 * z) (hx 0),
      congrArg (fun z : ℝ => (n : ℝ) * z) (hx 0),
      ih (rest x) ht (a + x 0), ih (rest x) ht (a + -x 0)]

/-- A polynomial minorant of the first absolute moment. -/
lemma polynomial (a z : ℝ) (ha : 0 ≤ a) :
    3 * a^2 * z^2 ≤ z^4 + 2 * a^3 * |z| := by
  have h := mul_nonneg (sq_nonneg (|z| - a))
    (mul_nonneg (abs_nonneg z) (show 0 ≤ |z| + 2*a by linarith [abs_nonneg z]))
  have h4 : |z|^4 = z^4 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, pow_mul]
  linarith only [h, h4, congrArg (fun u : ℝ => a^2 * u) (sq_abs z)]

lemma abs_lower (s : ℝ) (hs : 0 < s) (hn : s ^ 2 = (n : ℝ))
    (x : Fin n → ℝ) (hx : ∀ i, x i ^ 2 = 1) :
    4 * s / 7 ≤ mean (fun y => |dot x y|) := by
  have m2 := second x hx 0
  have m4 := fourth x hx 0
  simp only [zero_add, zero_pow (by decide : (2 : ℕ) ≠ 0),
    zero_pow (by decide : (4 : ℕ) ≠ 0), mul_zero, zero_mul, ← hn] at m2 m4
  let a := 7 * s / 4
  have h := mean_le (n := n) (fun y => polynomial a (dot x y) (by dsimp [a]; linarith))
  rw [mean_scale (3 * a^2) (fun y => dot x y ^ 2), m2,
      mean_add (fun y => dot x y ^ 4) (fun y => 2 * a^3 * |dot x y|),
      mean_scale (2 * a^3) (fun y => |dot x y|)] at h
  dsimp [a] at h
  apply le_of_mul_le_mul_left _ (pow_pos hs 3)
  linarith only [h, m4, pow_pos hs 4]

lemma abs_upper (s : ℝ) (hs : 0 < s) (hn : s ^ 2 = (n : ℝ))
    (b : Fin n → ℝ) (hb : ∀ i, |b i| ≤ 1 / 31) :
    mean (fun y => |dot b y|) ≤ s / 31 := by
  have m2 := second_upper b hb 0
  simp only [zero_add, zero_pow (by decide : (2 : ℕ) ≠ 0), ← hn] at m2
  have h := mean_le (n := n) (f := fun y => (2 * s / 31) * |dot b y|)
    (g := fun y => dot b y ^ 2 + (s / 31)^2) (fun y => by
      linarith only [sq_nonneg (|dot b y| - s / 31), sq_abs (dot b y)])
  rw [mean_scale, mean_add, mean_const] at h
  apply le_of_mul_le_mul_left _ hs
  linarith only [m2, h]

lemma at_query (s z l p : ℝ) (hs : 0 < s) (hp : 0 ≤ p ∧ p ≤ 1)
    (hpos : s / 16 < z + l → 2 / 3 ≤ p)
    (hneg : z + l < -(s / 16) → p ≤ 1 / 3) :
    (1 / 3) * |z| ≤ (2 * p - 1) * z + (4 / 3) * (s / 16 + |l|) := by
  have hl := abs_nonneg l
  rcases le_total 0 z with hz|hz
  · rw [abs_of_nonneg hz]
    by_cases hot : s / 16 < z + l
    · linarith only [mul_nonneg (sub_nonneg.mpr (hpos hot)) hz, hs, hl]
    · linarith only [mul_nonneg hp.1 hz, not_lt.mp hot, neg_le_abs l]
  · rw [abs_of_nonpos hz]
    by_cases hot : z + l < -(s / 16)
    · linarith only [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hneg hot)) hz, hs, hl]
    · linarith only [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hp.2) hz,
        not_lt.mp hot, le_abs_self l]

theorem correlation : Claim := by
  intro n s hs hn x b hx hb p hp hpos hneg
  have hx2 : ∀ i, x i ^ 2 = 1 := by
    intro i
    rcases hx i with hi|hi <;> rw [hi] <;> norm_num
  have h := mean_le (n := n) (fun y =>
    at_query s (dot x y) (dot b y) (p y) hs (hp y) (hpos y) (hneg y))
  rw [mean_scale, mean_add, mean_scale (4 / 3) (fun y => s / 16 + |dot b y|),
    mean_add (fun _ => s / 16) (fun y => |dot b y|), mean_const] at h
  linarith only [h, hs, abs_lower s hs hn x hx2, abs_upper s hs hn b hb]

#print axioms correlation

/-! The next result converts a fixed decoder to a vector of mean signs.
The vector is chosen before x, exactly as needed for sequential prediction
from a message and a previously revealed prefix. -/

def inner : {d : ℕ} → (Fin d → ℝ) → (Fin d → ℝ) → ℝ
  | 0, _, _ => 0
  | _+1, x, v => x 0 * v 0 + inner (rest x) (rest v)

def PredictionClaim : Prop :=
  ∀ {d : ℕ} (s : ℝ), s^2 = (d : ℝ) →
  ∀ (g : Signs d → ℝ), (∀ y, |g y| ≤ 1) →
  ∃ v : Fin d → ℝ, (∀ i, |v i| ≤ 1) ∧
    ∀ (x : Fin d → ℝ), (∀ i, x i = 1 ∨ x i = -1) →
      s / 8 * mean (fun y => g y * dot x y) - (d : ℝ) / 256 ≤ inner x v

def firstOrder {d : ℕ} (g : Signs n → ℝ) (f : Signs n → Signs d) (i : Fin d) : ℝ :=
  mean (fun y => g y * (if f y i then 1 else -1))

lemma move_mean {d : ℕ} (g : Signs n → ℝ) (f : Signs n → Signs d) (v : Fin d → ℝ) :
    mean (fun y => g y * dot v (f y)) = inner v (firstOrder g f) := by
  induction d with
  | zero => simp [inner, dot, mean_const]
  | succ d ih =>
    have h : (fun y => g y * dot v (f y)) =
        (fun y => v 0 * (g y * (if f y 0 then 1 else -1)) +
          g y * dot (rest v) (rest (f y))) := by
      funext y
      rw [dot]
      cases h0 : f y 0 <;> simp <;> ring
    rw [h, mean_add, mean_scale (v 0),
      ih (fun y => rest (f y)) (rest v), inner]
    rfl

lemma square_mean (v : Fin n → ℝ) (a : ℝ) :
    mean (fun y => (a + dot v y)^2) = a^2 + inner v v := by
  induction n generalizing a with
  | zero => simp [inner, mean, dot]
  | succ n ih =>
    rw [mean, inner]
    simp only [dot_true, dot_false, ← add_assoc,
      ih (rest v) (a + v 0), ih (rest v) (a + -v 0)]
    ring

lemma first_order_bound (g : Signs n → ℝ) (hg : ∀ y, |g y| ≤ 1) :
    inner (firstOrder g id) (firstOrder g id) ≤ 1 := by
  let v := firstOrder g (id : Signs n → Signs n)
  have h := mean_le (n := n)
    (f := fun y => 2 * (g y * dot v y))
    (g := fun y => 1 + dot v y ^ 2)
    (fun y => by
      have hu := abs_le.mp (hg y)
      linarith only [sq_nonneg (g y - dot v y),
        mul_nonneg (sub_nonneg.mpr hu.2) (sub_nonneg.mpr hu.1)])
  have hs := square_mean v 0
  simp only [zero_add, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hs
  have hc : mean (fun y => g y * dot v y) = inner v v := move_mean g id v
  rw [mean_scale, mean_add, mean_const, hc, hs] at h
  change inner v v ≤ 1
  linarith only [h]

def clip (u : ℝ) := if u < -1 then (-1 : ℝ) else if 1 < u then 1 else u

lemma clip_range (u : ℝ) : |clip u| ≤ 1 := by
  apply abs_le.mpr
  unfold clip
  split
  · constructor <;> norm_num
  · split
    · constructor <;> norm_num
    · constructor <;> linarith

lemma clip_point (x u : ℝ) (hx : x = 1 ∨ x = -1) :
    x * u ≤ x * clip u + u^2 / 4 := by
  unfold clip
  split
  · rcases hx with h|h <;> rw [h] <;>
      linarith [sq_nonneg (u+2), sq_nonneg u]
  · split
    · rcases hx with h|h <;> rw [h] <;>
        linarith [sq_nonneg (u-2), sq_nonneg u]
    · linarith [sq_nonneg u]

lemma clip_total (x v : Fin n → ℝ) (hx : ∀ i, x i = 1 ∨ x i = -1) (a : ℝ) :
    a * inner x v ≤ inner x (fun i => clip (a * v i)) + a^2 / 4 * inner v v := by
  induction n with
  | zero => simp [inner]
  | succ n ih =>
    have h := ih (rest x) (rest v) (fun i => hx i.succ)
    rw [inner, inner, inner]
    change a * (x 0 * v 0 + inner (rest x) (rest v)) ≤
      x 0 * clip (a * v 0) + inner (rest x) (fun i => clip (a * rest v i)) +
      a^2 / 4 * (v 0 * v 0 + inner (rest v) (rest v))
    linarith only [h, clip_point (x 0) (a * v 0) (hx 0)]

theorem prediction : PredictionClaim := by
  intro d s hs g hg
  let v := firstOrder g (id : Signs d → Signs d)
  refine ⟨fun i => clip (s / 8 * v i), fun i => clip_range _, ?_⟩
  intro x hx
  have eq : mean (fun y => g y * dot x y) = inner x v := move_mean g id x
  have hh : inner v v ≤ 1 := first_order_bound g hg
  have cost := mul_le_mul_of_nonneg_left hh (sq_nonneg s)
  rw [eq]
  linarith only [clip_total x v hx (s/8), hs, cost]

#print axioms prediction

/-- A conclusion with s/17 cannot be passed off as the s/16 claim. -/
example (_w : ∀ {d : ℕ} (s : ℝ), 0 < s → s ^ 2 = (d : ℝ) →
  ∀ (x b : Fin d → ℝ), (∀ i, x i = 1 ∨ x i = -1) → (∀ i, |b i| ≤ 1 / 31) →
  ∀ (p : Signs d → ℝ), (∀ y, 0 ≤ p y ∧ p y ≤ 1) →
  (∀ y, s / 16 < dot x y + dot b y → 2 / 3 ≤ p y) →
  (∀ y, dot x y + dot b y < -(s / 16) → p y ≤ 1 / 3) →
  s / 17 ≤ mean (fun y => (2 * p y - 1) * dot x y)) : Claim := by
  fail_if_success exact _w
  exact correlation


end
end FailureRecords.Correlation
end

section

/-! A certificate for all later skills, including fractional rescue probabilities.
Each row of failures has total r. A bounded vector y is fixed before v arrives.
The decoder reads only y, column counts, and v. -/

namespace FailureRecords.Probe
open Finset
noncomputable section
set_option autoImplicit false
variable {J : Type} [Fintype J]

def gain (p v : J → ℝ) := ∑ j, p j * v j
def publicScore (c y v : J → ℝ) := ∑ j, y j * c j * (2 * v j - 1)
def readout (c y v : J → ℝ) : Bool := decide (0 ≤ publicScore c y v)

def Good (r τ : ℝ) (p n y : J → ℝ) : Prop :=
  ∀ v : J → ℝ, (∀ j, 0 ≤ v j ∧ v j ≤ 1) →
    max (gain p v) (gain n v) ≤
      (if readout (fun j => p j + n j) y v then gain p v else gain n v) + (r - τ)

def ProbeClaim : Prop :=
  ∀ {I : Type} [Fintype I] (r τ : ℝ), τ ≤ r →
  ∀ p n y : I → ℝ, (∀ j, 0 ≤ p j ∧ 0 ≤ n j) →
    (∑ j, p j) = r → (∑ j, n j) = r → (∀ j, |y j| ≤ 1) →
    2 * τ < ∑ j, y j * (p j - n j) → Good r τ p n y

lemma point {p n v y : ℝ} (hp : 0 ≤ p) (hn : 0 ≤ n)
    (hv : 0 ≤ v ∧ v ≤ 1) (hy : |y| ≤ 1) :
    y * (p - n) - y * (p + n) * (2 * v - 1) ≤ 2 * (p - p * v + n * v) ∧
    y * (p - n) + y * (p + n) * (2 * v - 1) ≤ 2 * (n - n * v + p * v) := by
  have l : 0 ≤ 1 + y := by linarith [(abs_le.mp hy).1]
  have u : 0 ≤ 1 - y := by linarith [(abs_le.mp hy).2]
  constructor
  · linarith only [mul_nonneg (mul_nonneg u hp) (sub_nonneg.mpr hv.2),
                   mul_nonneg (mul_nonneg l hn) hv.1]
  · linarith only [mul_nonneg (mul_nonneg l hn) (sub_nonneg.mpr hv.2),
                   mul_nonneg (mul_nonneg u hp) hv.1]

private lemma monoSum {I : Type} {s : Finset I} {f g : I → ℝ}
    (h : ∀ i ∈ s, f i ≤ g i) : ∑ i ∈ s, f i ≤ ∑ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact add_le_add (h a (by simp)) (ih (fun i hi => h i (mem_insert_of_mem hi)))

private lemma triangle {I : Type} (f : I → ℝ) (s : Finset I) :
    |∑ i ∈ s, f i| ≤ ∑ i ∈ s, |f i| := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact le_trans (abs_add_le _ _) (add_le_add le_rfl ih)

theorem calibrated : ProbeClaim := by
  intro I _ r τ hτ p n y hpn hp hn hy h v hv
  have a := monoSum (s := Finset.univ) (fun j _ =>
    (point (hpn j).1 (hpn j).2 (hv j) (hy j)).1)
  have b := monoSum (s := Finset.univ) (fun j _ =>
    (point (hpn j).1 (hpn j).2 (hv j) (hy j)).2)
  simp only [sum_sub_distrib, sum_add_distrib, ← Finset.mul_sum, hp, hn] at a b
  unfold readout
  simp only [decide_eq_true_eq]
  unfold publicScore gain
  split <;> apply max_le <;> linarith

variable {G : Type} [Fintype G]

def orient (w : G → J → ℝ) (m : G → Bool) (j : J) : ℝ :=
  ∑ g, if m g then w g j else - w g j

/-- For a probe from a public list the message carries just the group signs. -/
theorem grouped (r τ : ℝ) (hτ : τ ≤ r)
    (p n : J → ℝ) (hpn : ∀ j, 0 ≤ p j ∧ 0 ≤ n j)
    (hp : (∑ j, p j) = r) (hn : (∑ j, n j) = r)
    (w : G → J → ℝ) (hw : ∀ j, ∑ g, |w g j| ≤ 1)
    (hi : 2 * τ < ∑ g, |∑ j, w g j * (p j - n j)|) :
    ∃ m : G → Bool, Good r τ p n (orient w m) := by
  let m : G → Bool := fun g => decide (0 ≤ ∑ j, w g j * (p j - n j))
  refine ⟨m, calibrated r τ hτ p n (orient w m) hpn hp hn ?_ ?_⟩
  · intro j
    unfold orient
    apply le_trans (triangle _ _)
    refine le_trans (monoSum fun g _ => ?_) (hw j)
    split <;> simp
  · simp only [orient, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine lt_of_lt_of_le hi (monoSum fun g _ => ?_)
    by_cases h : 0 ≤ ∑ j, w g j * (p j - n j)
    · simp [m, h, abs_of_nonneg h]
    · simp [m, h, neg_mul, Finset.sum_neg_distrib, abs_of_neg (lt_of_not_ge h)]

/-- Without side information, the complete signed differences suffice when
exposures match. Equal successes are unnecessary for this identity. -/
theorem archive (p n v : J → ℝ) (s₁ s₂ N : ℝ)
    (h₁ : s₁ + ∑ j, p j = N) (h₂ : s₂ + ∑ j, n j = N) :
    (s₁ + gain p v) - (s₂ + gain n v) = ∑ j, (v j - 1) * (p j - n j) := by
  simp only [gain, sub_mul, mul_sub, one_mul, sum_sub_distrib, mul_comm (v _)]
  linarith

/-- For singleton repairs two unassigned positions would require at least
twice the smallest remaining capacity in unspent row budgets. -/
theorem extend (u v a b c : ℕ) (ha : a ≤ c) (hb : b ≤ c) (hc : 2*c ≤ u+v) :
    a ≤ u ∨ b ≤ v := by omega

/-- Four failures of the same visible kind, only one rescuable. -/
theorem source_dependence :
    (1:ℚ)/4 + 3/4 * (1/4) = 7/16 ∧
    (1:ℚ)/4 + 1/4 * (1/4) = 5/16 ∧
    (5:ℚ)/16 < 7/16 ∧ (1:ℚ)/4 + 1/4 = 2/4 ∧ (1:ℚ)/4 < 2/4 := by
  norm_num

theorem accepted : ProbeClaim := calibrated

example : ProbeClaim := by
  let weaker : True → ProbeClaim := fun _ => calibrated
  fail_if_success exact weaker
  exact @calibrated

#print axioms accepted
#print axioms extend
#print axioms source_dependence
#print axioms archive
#print axioms calibrated
#print axioms grouped

end
end FailureRecords.Probe
end

section

/-! ## Unreported column counts

Each address j has two state labels. Both rows put the same mass on
the address, on opposite labels. The locations and address weights
may vary with the input.
-/

set_option autoImplicit false

namespace FailureRecords.Hidden

open Finset

variable {A : Type}

def atAddresses (w : A → ℕ) := purePair w (fun _ => true)

def Exclusive (x y : A → ℕ) (t s r : ℕ) (ε : ℝ) :=
  ∃ T : Finset A, T.card ≤ t ∧ (∀ i ∈ T, y i = 0) ∧
    ε * (↑s + ↑r) < (↑(∑ i ∈ T, x i) : ℝ)

/-- On a common dictionary with two labels per address, assume each
    ordered pair has an exclusive set of at most t addresses holding
    more than ε times the exposure. Success on all queries of size at
    most 2t then forces a packing bound. -/
def HiddenClaim : Prop :=
  ∀ {A I : Type} [Fintype A] [Fintype I] (w : I → A → ℕ) (t s r : ℕ)
    (ε : ℝ), 0 < s + r → (∀ i, ∑ j, w i j = r) →
    (∀ i j, i ≠ j → Exclusive (w i) (w j) t s r ε) →
    (∀ i, Admissible r (fun j => w i j.1) (atAddresses (w i))) ∧
    ∀ {Ω : Type} [Fintype Ω] (b G : ℕ) (good : Ω → I → Bool)
      (enc : Ω → Table (A × Bool) → Fin (2 ^ b))
      (dec : Ω → Fin (2 ^ b) → Finset (A × Bool) → Bool),
      (∀ i, G ≤ #{ω | good ω i}) →
      (∀ ω i, good ω i → ∀ S : Finset (A × Bool), S.card ≤ 2 * t → ∀ a,
        let F := atAddresses (w i)
        value s r F S a ≤ value s r F S (dec ω (enc ω F) S) + ε) →
      Fintype.card I * G ≤ Fintype.card Ω * 2 ^ b

theorem two_sides (x y : A → ℕ) (t s r : ℕ) (ε : ℝ) (hN : 0 < s + r)
    (hx : Exclusive x y t s r ε) (hy : Exclusive y x t s r ε) :
    ∃ S : Finset (A × Bool), S.card ≤ 2 * t ∧
      value s r (atAddresses x) S false + ε < value s r (atAddresses x) S true ∧
      value s r (atAddresses y) S true + ε < value s r (atAddresses y) S false := by
  classical
  obtain ⟨P, hp, hz, he⟩ := hx
  obtain ⟨D, hd, hw, hf⟩ := hy
  let pos : A → A × Bool := fun i => (i, true)
  let neg : A → A × Bool := fun i => (i, false)
  have hip : Function.Injective pos := fun _ _ h => congrArg Prod.fst h
  have hin : Function.Injective neg := fun _ _ h => congrArg Prod.fst h
  have dis : Disjoint (P.image pos) (D.image neg) := by
    apply disjoint_left.mpr
    intro a hp' hn'
    obtain ⟨i, _, rfl⟩ := mem_image.mp hp'
    obtain ⟨j, _, eq⟩ := mem_image.mp hn'
    simp [pos, neg] at eq
  have sx : (∑ j ∈ D, x j) = 0 := sum_eq_zero hw
  have sy : (∑ j ∈ P, y j) = 0 := sum_eq_zero hz
  refine ⟨P.image pos ∪ D.image neg, ?_, ?_, ?_⟩
  · rw [two_mul]
    exact (card_union_le _ _).trans
      (Nat.add_le_add (card_image_le.trans hp) (card_image_le.trans hd))
  · apply strict_wins (h := ∑ i ∈ P, x i) (t := 1) _ _ _ _ hN ε (by simpa using he) true
    rw [sum_union dis, sum_image hip.injOn, sum_image hin.injOn]
    simp [atAddresses, purePair, pos, neg, ← Nat.cast_sum, sx]
  · apply strict_wins (h := ∑ i ∈ D, y i) (t := 1) _ _ _ _ hN ε (by simpa using hf) false
    rw [sum_union dis, sum_image hip.injOn, sum_image hin.injOn]
    simp [atAddresses, purePair, pos, neg, ← Nat.cast_sum, sy]

theorem acceptedHidden : HiddenClaim := by
  intro A I fa fi w t s r ε hN total exclusive
  constructor
  · intro i
    rw [← total i]
    exact pure_margins (w i) (fun _ => true)
  intro Ω fo b G good enc dec many ok
  have hinj : ∀ ω i j, good ω i → good ω j →
      enc ω (atAddresses (w i)) = enc ω (atAddresses (w j)) → i = j := by
    intro ω i j gi gj he
    by_contra hne
    obtain ⟨S, hc, hi, hj⟩ :=
      two_sides _ _ _ _ _ _ hN (exclusive i j hne) (exclusive j i (Ne.symm hne))
    have ai := ok ω i gi S hc true
    have aj := ok ω j gj S hc false
    dsimp only at ai aj
    rw [← he] at aj
    cases e : dec ω (enc ω (atAddresses (w i))) S with
    | false => rw [e] at ai; exact (not_lt.mpr ai) hi
    | true => rw [e] at aj; exact (not_lt.mpr aj) hj
  simpa using simultaneous G good (fun ω i => enc ω (atAddresses (w i))) many hinj

/-- Each table concentrated on one address satisfies the directional
    separation test against all the other addresses. -/
theorem one_address [DecidableEq A] (i j : A) (hne : i ≠ j)
    (s r : ℕ) (ε : ℝ) (he : ε * (↑s + ↑r) < (r : ℝ)) :
    Exclusive (fun a => if a = i then r else 0) (fun a => if a = j then r else 0)
      1 s r ε := by
  refine ⟨{i}, by simp, ?_, by simpa using he⟩
  intro a ha
  have eq : a = i := mem_singleton.mp ha
  simp [eq, hne]

#print axioms two_sides
#print axioms acceptedHidden
#print axioms one_address

end FailureRecords.Hidden
end

section

/-!
For a fixed response matrix, tag x is the set of positive messages at x.
A failed ordered pair is counted if tag x ≤ tag y, including x = y.
In the application the finite weights p are A times probabilities of
outcomes of a thinned random chain of message subsets. We assume its
marginals, pair bound and exclusion of incomparable sets. The construction
of that law and the final minimax argument remain outside this file.
-/

namespace FailureRecords.Multiplicity
open Finset
noncomputable section
set_option autoImplicit false

variable {X I Ω : Type} [Fintype X] [Fintype Ω]

def mark (hit : Ω → I → Bool) (w : Ω) (i : I) : ℕ :=
  if hit w i then 1 else 0

def load (hit : Ω → I → Bool) (tag : X → I) (w : Ω) : ℕ :=
  ∑ x, mark hit w (tag x)

def joint (p : Ω → ℝ) (hit : Ω → I → Bool) (i j : I) : ℝ :=
  ∑ w, p w * ((mark hit w i : ℝ) * (mark hit w j : ℝ))

private lemma monoSum {T : Type} {s : Finset T} {f g : T → ℝ}
    (h : ∀ i ∈ s, f i ≤ g i) : ∑ i ∈ s, f i ≤ ∑ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact add_le_add (h a (by simp)) (ih (fun i hi => h i (mem_insert_of_mem hi)))

lemma firstMoment (tag : X → I) (p : Ω → ℝ) (hit : Ω → I → Bool)
    (hm : ∀ i, (∑ w, p w * (mark hit w i : ℝ)) = 1) :
    (∑ w, p w * (load hit tag w : ℝ)) = (Fintype.card X : ℝ) := by
  simp only [load, Nat.cast_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp [hm]

lemma expansion (tag : X → I) (p : Ω → ℝ) (hit : Ω → I → Bool) :
    (∑ w, p w * (load hit tag w : ℝ)^2) =
    ∑ x, ∑ y, joint p hit (tag x) (tag y) := by
  have sq (w : Ω) : (load hit tag w : ℝ)^2 =
      ∑ x, ∑ y, (mark hit w (tag x) : ℝ) * (mark hit w (tag y) : ℝ) := by
    rw [load, Nat.cast_sum, pow_two, Finset.sum_mul]
    simp only [Finset.mul_sum]
  simp only [sq, Finset.mul_sum, joint]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro x _
  rw [Finset.sum_comm]

lemma symmetricJoint (p : Ω → ℝ) (hit : Ω → I → Bool) (i j : I) :
    joint p hit i j = joint p hit j i := by
  unfold joint
  refine Finset.sum_congr rfl ?_
  intro w _
  rw [mul_comm (mark hit w i : ℝ)]

lemma diagonal (p : Ω → ℝ) (hit : Ω → I → Bool)
    (hm : ∀ i, (∑ w, p w * (mark hit w i : ℝ)) = 1) (i : I) :
    joint p hit i i = 1 := by
  unfold joint
  refine Eq.trans ?_ (hm i)
  refine Finset.sum_congr rfl ?_
  intro w _
  cases h : hit w i <;> simp [mark, h]

lemma integerGap (j q : ℕ) :
    (2*(q : ℝ)+1)*(j : ℝ) ≤ (j : ℝ)^2 + (q : ℝ)*((q : ℝ)+1) := by
  rcases le_or_gt j q with h|h
  · have hj : (j : ℝ) ≤ (q : ℝ) := by exact_mod_cast h
    have hu : 0 ≤ (q : ℝ) + 1 - (j : ℝ) := by linarith only [hj]
    linarith only [mul_nonneg (sub_nonneg.mpr hj) hu]
  · have hj : (q : ℝ) + 1 ≤ (j : ℝ) := by
      exact_mod_cast (show q + 1 ≤ j from h)
    have hu : 0 ≤ (j : ℝ) - (q : ℝ) := by linarith only [hj]
    linarith only [mul_nonneg (sub_nonneg.mpr hj) hu]

variable [PartialOrder I] [DecidableLE I]

def edge (i j : I) : ℕ := if i ≤ j then 1 else 0

def failures (tag : X → I) : ℕ := ∑ x, ∑ y, edge (tag x) (tag y)

lemma pairBound (p : Ω → ℝ) (hit : Ω → I → Bool)
    (hm : ∀ i, (∑ w, p w * (mark hit w i : ℝ)) = 1)
    (hp : ∀ i j, i < j → 2 * joint p hit i j ≤ 1)
    (hc : ∀ i j, ¬ i ≤ j → ¬ j ≤ i → ∀ w, hit w i = false ∨ hit w j = false)
    (i j : I) :
    2 * joint p hit i j ≤ (edge i j : ℝ) + (edge j i : ℝ) := by
  by_cases hij : i ≤ j
  · by_cases hji : j ≤ i
    · have h := le_antisymm hij hji
      subst j
      rw [diagonal p hit hm i]
      norm_num [edge]
    · simpa [edge, hij, hji] using hp i j (lt_of_le_not_ge hij hji)
  · by_cases hji : j ≤ i
    · rw [symmetricJoint p hit i j]
      simpa [edge, hij, hji] using hp j i (lt_of_le_not_ge hji hij)
    · have hz : joint p hit i j = 0 := by
        refine Finset.sum_eq_zero ?_
        intro w _
        rcases hc i j hij hji w with h|h <;> simp [mark, h]
      simp [hz, edge, hij, hji]

lemma secondMoment (tag : X → I) (p : Ω → ℝ) (hit : Ω → I → Bool)
    (hm : ∀ i, (∑ w, p w * (mark hit w i : ℝ)) = 1)
    (hp : ∀ i j, i < j → 2 * joint p hit i j ≤ 1)
    (hc : ∀ i j, ¬ i ≤ j → ¬ j ≤ i → ∀ w, hit w i = false ∨ hit w j = false) :
    (∑ w, p w * (load hit tag w : ℝ)^2) ≤ (failures tag : ℝ) := by
  have h := monoSum (s := Finset.univ) (fun x _ =>
    monoSum (s := Finset.univ) (fun y _ => pairBound p hit hm hp hc (tag x) (tag y)))
  simp only [← Finset.mul_sum, Finset.sum_add_distrib] at h
  have flip : (∑ x, ∑ y, (edge (tag y) (tag x) : ℝ)) =
      ∑ x, ∑ y, (edge (tag x) (tag y) : ℝ) := Finset.sum_comm
  rw [flip] at h
  rw [expansion]
  simp only [failures, Nat.cast_sum]
  linarith only [h]

/-- The target is a count of ordered pairs on the original state set X,
including the diagonal. No injectivity or law on tags is assumed. -/
def CountClaim : Prop :=
  ∀ {S L W : Type} [Fintype S] [Fintype W] [PartialOrder L] [DecidableLE L]
    (tag : S → L) (p : W → ℝ) (hit : W → L → Bool) (A q e : ℕ),
  Fintype.card S = A*q + e →
  (∀ w, 0 ≤ p w) → (∑ w, p w) = (A : ℝ) →
  (∀ i, (∑ w, p w * (mark hit w i : ℝ)) = 1) →
  (∀ i j, i < j → 2 * joint p hit i j ≤ 1) →
  (∀ i j, ¬ i ≤ j → ¬ j ≤ i → ∀ w, hit w i = false ∨ hit w j = false) →
  A*q^2 + (2*q+1)*e ≤ failures tag

theorem countPairs : CountClaim := by
  intro S L W _ _ _ _ tag p hit A q e hd hw ha hm hp hc
  have how (w : W) :
      (2*(q : ℝ)+1)*(p w * (load hit tag w : ℝ)) ≤
      p w * (load hit tag w : ℝ)^2 + p w * ((q : ℝ)*((q : ℝ)+1)) := by
    linarith only [mul_le_mul_of_nonneg_left (integerGap (load hit tag w) q) (hw w)]
  have h := monoSum (s := Finset.univ) (fun w _ => how w)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, ha,
      firstMoment tag p hit hm] at h
  have hd' : (Fintype.card S : ℝ) = (A : ℝ) * (q : ℝ) + (e : ℝ) := by
    exact_mod_cast hd
  rw [hd'] at h
  have bound : (A : ℝ)*(q : ℝ)^2 + (2*(q : ℝ)+1)*(e : ℝ) ≤ (failures tag : ℝ) := by
    linarith only [h, secondMoment tag p hit hm hp hc]
  exact_mod_cast bound

#print axioms pairBound
#print axioms secondMoment
#print axioms countPairs

end
end FailureRecords.Multiplicity
end

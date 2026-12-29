import Std

/-!
Two rows of equal exposure and equal failure totals.  A message is a single
element of Fin (capacity C q).  The column totals C and positive widths q
are public.  Both the encoder and the decoder are defined before the query.
All scores and losses are counts, before division by the common exposure.
-/

namespace FailureRecords.Quantize

abbrev Row (d : Nat) := Fin d → Nat
abbrev Query (d : Nat) := Fin d → Bool

def tail {d : Nat} {α : Type} (x : Fin (d+1) → α) : Fin d → α :=
  fun i => x i.succ

def total : {d : Nat} → Row d → Nat
  | 0, _ => 0
  | _+1, x => x 0 + total (tail x)

def rescued : {d : Nat} → Query d → Row d → Nat
  | 0, _, _ => 0
  | _+1, S, x => (if S 0 then x 0 else 0) + rescued (tail S) (tail x)

def other {d : Nat} (S : Query d) : Query d := fun i => !(S i)

def widths {d : Nat} (q : Row d) : Row d := fun i => q i - 1

def cost {d : Nat} (S : Query d) (q : Row d) : Nat := rescued S (widths q)

def radix (c q : Nat) : Nat := c / q + 1

def capacity : {d : Nat} → Row d → Row d → Nat
  | 0, _, _ => 1
  | _+1, C, q => radix (C 0) (q 0) * capacity (tail C) (tail q)

def score {d : Nat} (N r : Nat) (S : Query d) (x : Row d) :=
  N - r + rescued S x

def good (A B e : Nat) (playA : Bool) : Prop :=
  max A B ≤ (if playA then A else B) + e

/-- One public encoder and decoder must work for every consistent table
    and every subset.  Both memory and regret refer to these same maps. -/
def Claim : Prop :=
  ∀ {d : Nat} (C q : Row d) (N r : Nat), 0 < N → r ≤ N → (∀ i, 0 < q i) →
    ∃ (enc : Row d → Fin (capacity C q))
      (dec : Fin (capacity C q) → Query d → Bool),
    ∀ x y : Row d, total x = r → total y = r → (∀ i, x i + y i = C i) →
    ∀ S : Query d, good (score N r S x) (score N r S y)
      (min (cost S q) (cost (other S) q)) (dec (enc x) S)

/-- The mixed radix representation, least significant coordinate first. -/
def pack : {d : Nat} → Row d → Row d → Row d → Nat
  | 0, _, _, _ => 0
  | _+1, C, q, x =>
    min (x 0) (C 0) / q 0 +
      radix (C 0) (q 0) * pack (tail C) (tail q) (tail x)

theorem pack_lt {d : Nat} (C q x : Row d) : pack C q x < capacity C q := by
  induction d with
  | zero => simp [pack, capacity]
  | succ d ih =>
    rw [pack, capacity]
    have ht := ih (tail C) (tail q) (tail x)
    have h := Nat.mul_le_mul_left (radix (C 0) (q 0)) (Nat.succ_le_of_lt ht)
    rw [Nat.mul_succ] at h
    have hn : min (x 0) (C 0) / q 0 < radix (C 0) (q 0) :=
      Nat.lt_succ_iff.mpr (Nat.div_le_div_right (Nat.min_le_right _ _))
    omega

def encode {d : Nat} (C q x : Row d) : Fin (capacity C q) :=
  ⟨pack C q x, pack_lt C q x⟩

def lower : {d : Nat} → Row d → Row d → Query d → Nat → Nat
  | 0, _, _, _, _ => 0
  | _+1, C, q, S, m =>
    let b := radix (C 0) (q 0)
    (if S 0 then q 0 * (m % b) else 0) +
      lower (tail C) (tail q) (tail S) (m / b)

/-- The selected subtotal is in the decoded interval. -/
theorem subtotal {d : Nat} (C q x : Row d) (S : Query d)
    (hq : ∀ i, 0 < q i) (hx : ∀ i, x i ≤ C i) :
    lower C q S (pack C q x) ≤ rescued S x ∧
    rescued S x ≤ lower C q S (pack C q x) + cost S q := by
  induction d with
  | zero => simp [lower, rescued, cost]
  | succ d ih =>
    have ht := ih (tail C) (tail q) (tail x) (tail S)
      (fun i => hq i.succ) (fun i => hx i.succ)
    have h0 : x 0 / q 0 < radix (C 0) (q 0) :=
      Nat.lt_succ_iff.mpr (Nat.div_le_div_right (hx 0))
    have h1 : 0 < radix (C 0) (q 0) := Nat.succ_pos _
    have h2 := Nat.mod_add_div (x 0) (q 0)
    have h3 := Nat.mod_lt (x 0) (hq 0)
    simp only [cost, lower, rescued, pack, Nat.min_eq_left (hx 0),
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h0,
      Nat.add_mul_div_left _ _ h1, Nat.div_eq_of_lt h0, Nat.zero_add]
    change _ ∧ _ ≤ _ + ((if S 0 then q 0 - 1 else 0) + cost (tail S) (tail q))
    cases S 0 <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

def direct {d : Nat} (C q : Row d) (m : Nat) (S : Query d) : Bool :=
  decide (rescued S C ≤ 2 * lower C q S m + cost S q)

def decode {d : Nat} (C q : Row d) (m : Fin (capacity C q)) (S : Query d) : Bool :=
  if cost S q ≤ cost (other S) q then direct C q m.val S
  else !(direct C q m.val (other S))

theorem add_rows {d : Nat} (C x y : Row d) (S : Query d)
    (hc : ∀ i, x i + y i = C i) : rescued S x + rescued S y = rescued S C := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have ht := ih (tail C) (tail x) (tail y) (tail S) (fun i => hc i.succ)
    have h0 := hc 0
    cases hs : S 0 <;> simp [rescued, hs] <;> omega

theorem partition {d : Nat} (S : Query d) (x : Row d) :
    rescued S x + rescued (other S) x = total x := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have ht : rescued (tail S) (tail x) + rescued (tail (other S)) (tail x) =
        total (tail x) := ih (tail S) (tail x)
    cases hs : S 0 <;> simp [rescued, total, other, hs] <;> omega

theorem direct_ok {d : Nat} (C q x y : Row d) (S : Query d)
    (hq : ∀ i, 0 < q i) (hc : ∀ i, x i + y i = C i) :
    good (rescued S x) (rescued S y) (cost S q) (direct C q (pack C q x) S) := by
  have hc' := add_rows C x y S hc
  have hx := subtotal C q x S hq (fun i => by have := hc i; omega)
  simp only [good, direct, decide_eq_true_eq]
  split <;> omega

theorem quantize : Claim := by
  intro d C q N r _ _ hq
  refine ⟨encode C q, decode C q, ?_⟩
  intro x y hx hy hc S
  simp only [encode, decode, score, good]
  split
  · have w := direct_ok C q x y S hq hc
    unfold good at w
    cases hb : direct C q (pack C q x) S <;> simp [hb] at w ⊢ <;> omega
  · have w := direct_ok C q x y (other S) hq hc
    have ax := partition S x
    have ay := partition S y
    unfold good at w
    cases hb : direct C q (pack C q x) (other S) <;> simp [hb] at w ⊢ <;> omega

def size {d : Nat} (S : Query d) : Nat := rescued S (fun _ => 1)

theorem size_complement {d : Nat} (S : Query d) : size S + size (other S) = d := by
  have hall : total (d := d) (fun _ => 1) = d := by
    clear S
    induction d with
    | zero => rfl
    | succ d ih =>
      change 1 + total (d := d) (fun _ => 1) = d + 1
      omega
  exact (partition S (fun _ => 1)).trans hall

theorem uniform_cost {d : Nat} (S : Query d) (Q : Nat) :
    cost S (fun _ => Q) = size S * (Q-1) := by
  induction d with
  | zero => simp [cost, size, rescued]
  | succ d ih =>
    have h := ih (tail S)
    change (if S 0 then Q-1 else 0) + cost (tail S) (fun _ => Q) =
      ((if S 0 then 1 else 0) + size (tail S)) * (Q - 1)
    rw [h, Nat.add_mul]
    cases S 0 <;> simp

/-- A uniform-width code for k-sparse binary queries.
    Dividing the integer guarantee by N gives the empirical regret bound. -/
def SparseClaim : Prop :=
  ∀ {d : Nat} (C : Row d) (N r Q k : Nat), 0 < N → r ≤ N → 0 < Q →
    ∃ (enc : Row d → Fin (capacity C (fun _ => Q)))
      (dec : Fin (capacity C (fun _ => Q)) → Query d → Bool),
    ∀ x y : Row d, total x = r → total y = r → (∀ i, x i + y i = C i) →
    ∀ S : Query d, size S ≤ k →
      good (score N r S x) (score N r S y)
        (min k (d / 2) * (Q - 1)) (dec (enc x) S)

theorem sparse : SparseClaim := by
  intro d C N r Q k hN hr hQ
  obtain ⟨enc, dec, h⟩ := quantize C (fun _ => Q) N r hN hr (fun _ => hQ)
  refine ⟨enc, dec, ?_⟩
  intro x y hx hy hc S hk
  have h0 := h x y hx hy hc S
  rw [uniform_cost, uniform_cost] at h0
  have hs := size_complement S
  have hle : min (size S * (Q-1)) (size (other S) * (Q-1)) ≤ min k (d / 2) * (Q-1) := by
    by_cases hp : size S ≤ size (other S)
    · exact Nat.le_trans (Nat.min_le_left _ _) (Nat.mul_le_mul_right _ (by omega))
    · exact Nat.le_trans (Nat.min_le_right _ _) (Nat.mul_le_mul_right _ (by omega))
  exact Nat.le_trans h0 (Nat.add_le_add_left hle _)

#print axioms quantize
#print axioms sparse

end FailureRecords.Quantize

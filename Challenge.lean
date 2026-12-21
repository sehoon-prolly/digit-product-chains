module

public import Std

namespace DigitChains

/-- Product of the decimal digits of a positive integer. The empty product is 1. -/
@[expose] public def pod (n : Nat) : Nat :=
  if h : n = 0 then 1 else n % 10 * pod (n / 10)
termination_by n
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)

/-- A chain longer than the three terms in OEIS A340907 exists. -/
public theorem four_terms :
    ∃ m p : Nat, 0 < m ∧ 0 < p ∧ pod m = p ∧ pod (m + p) = p ∧
      pod (m + 2 * p) = p ∧ pod (m + 3 * p) = p := by
  sorry

/-- The predicate defining a start in OEIS A340907. -/
@[expose] public def triple (m : Nat) : Prop :=
  0 < m ∧ 0 < pod m ∧ pod (m + pod m) = pod m ∧ pod (m + 2 * pod m) = pod m

/-- Two consecutive integers both start triples. -/
public theorem consecutive : ∃ m : Nat, triple m ∧ triple (m + 1) := by
  sorry

/-- A triple can have digit product indivisible by 36. -/
public theorem exception36 : ∃ m : Nat, triple m ∧ ¬ 36 ∣ pod m := by
  sorry

/-- Arbitrarily large steps occur both in four-term chains and in triples
whose digit product is 12 modulo 36. The starts also exceed the given bound. -/
public theorem large_steps (B : Nat) :
    (∃ m p : Nat, B < m ∧ B < p ∧ pod m = p ∧ pod (m + p) = p ∧
      pod (m + 2 * p) = p ∧ pod (m + 3 * p) = p) ∧
    (∃ m : Nat, B < m ∧ B < pod m ∧ triple m ∧ pod m % 36 = 12) := by
  sorry

/-- Consecutive triple starts and both their digit products can simultaneously
exceed any prescribed bound. -/
public theorem large_consecutive (B : Nat) :
    ∃ m : Nat, B < m ∧ B < pod m ∧ B < pod (m + 1) ∧ triple m ∧ triple (m + 1) := by
  sorry

end DigitChains

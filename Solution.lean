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
  refine ⟨9841111165832171, 2903040, ?_⟩
  decide +kernel

/-- The predicate defining a start in OEIS A340907. -/
@[expose] public def triple (m : Nat) : Prop :=
  0 < m ∧ 0 < pod m ∧ pod (m + pod m) = pod m ∧ pod (m + 2 * pod m) = pod m

/-- Two consecutive integers both start triples. -/
public theorem consecutive : ∃ m : Nat, triple m ∧ triple (m + 1) := by
  refine ⟨9977411231157611, ?_⟩
  unfold triple
  decide +kernel

/-- A triple can have digit product indivisible by 36. -/
public theorem exception36 : ∃ m : Nat, triple m ∧ ¬ 36 ∣ pod m := by
  refine ⟨8777211182711186, ?_⟩
  unfold triple
  decide +kernel

private theorem pod_step (n : Nat) (hn : n > 0) :
    pod n = n % 10 * pod (n / 10) := by
  rw [pod, dite_eq_right (by omega)]

/-- Append a nonempty block of exactly d+1 digits to any prefix. -/
private theorem pod_prefix (x : Nat) (d m : Nat)
    (lo : 10^d ≤ m) (hi : m < 10^(d+1)) :
    pod (x * 10^(d+1) + m) = pod m * pod x := by
  induction d generalizing m with
  | zero =>
    change 1 ≤ m at lo
    change m < 10 at hi
    change pod (x * 10 + m) = pod m * pod x
    rw [pod_step _ (by omega), pod_step m (by omega),
      show (x * 10 + m) % 10 = m % 10 by omega,
      show (x * 10 + m) / 10 = x by omega,
      show m / 10 = 0 by omega, show pod 0 = 1 by decide +kernel, Nat.mul_one]
  | succ d ih =>
    rw [Nat.pow_succ] at lo hi ⊢
    rw [Nat.pow_succ] at hi
    have hd : 0 < 10^d := Nat.pow_pos (by decide)
    rw [← Nat.mul_assoc, pod_step _ (by omega), pod_step m (by omega),
      show (x * 10^(d+1) * 10 + m) % 10 = m % 10 by omega,
      show (x * 10^(d+1) * 10 + m) / 10 = x * 10^(d+1) + m / 10 by omega,
      ih (m / 10) (by omega) (by rw [Nat.pow_succ]; omega), Nat.mul_assoc]

/-- Prepend 25 to a (d+1)-digit block and append 1. -/
private def scale (d n : Nat) := (25 * 10^(d+1) + n) * 10 + 1

private theorem scale_add (d n p i : Nat) :
    scale d n + i * (p * 10) = scale d (n + i * p) := by
  rw [← Nat.mul_assoc]
  unfold scale
  omega

private theorem pod_scale (d n : Nat) (lo : 10^d ≤ n) (hi : n < 10^(d+1)) :
    pod (scale d n) = pod n * 10 := by
  let y := 25 * 10^(d+1) + n
  change pod (y * 10 + 1) = _
  rw [pod_step _ (by omega), show (y * 10 + 1) % 10 = 1 by omega,
    show (y * 10 + 1) / 10 = y by omega, Nat.one_mul, pod_prefix 25 d n lo hi,
    show pod 25 = 10 by decide +kernel]

/-- Starting with blocks of the same width, enlarge the step without changing
the length of a chain. A product congruent to 12 modulo 36 retains this property. -/
private theorem enlarge (k m p : Nat) (hp : 0 < p)
    (lo : 10^15 ≤ m) (hi : m + k * p < 10^16)
    (h : ∀ i ≤ k, pod (m + i * p) = p) (B : Nat) :
    ∃ d n q : Nat, B < n ∧ B < q ∧ 10^d ≤ n ∧ n + k * q < 10^(d+1) ∧
      (∀ i ≤ k, pod (n + i * q) = q) ∧ (p % 36 = 12 → q % 36 = 12) := by
  induction B with
  | zero => exact ⟨15, m, p, by omega, hp, lo, hi, h, id⟩
  | succ b ih =>
    obtain ⟨d, n, q, hn, hq, hl, hu, he, hr⟩ := ih
    refine ⟨d+3, scale d n, q * 10, by unfold scale; omega, by omega, ?_, ?_, ?_, ?_⟩
    · unfold scale
      rw [Nat.pow_succ, Nat.pow_succ]
      omega
    · rw [scale_add]
      unfold scale
      rw [Nat.pow_succ 10 (d+3), Nat.pow_succ 10 (d+2), Nat.pow_succ 10 (d+1)]
      omega
    · intro i hi'
      have := Nat.mul_le_mul_right q hi'
      rw [scale_add, pod_scale d _ (by omega) (by omega), he i hi']
    · intro h12
      have := hr h12
      omega

/-- Arbitrarily large steps occur both in four-term chains and in triples
whose digit product is 12 modulo 36. The starts also exceed the given bound. -/
public theorem large_steps (B : Nat) :
    (∃ m p : Nat, B < m ∧ B < p ∧ pod m = p ∧ pod (m + p) = p ∧
      pod (m + 2 * p) = p ∧ pod (m + 3 * p) = p) ∧
    (∃ m : Nat, B < m ∧ B < pod m ∧ triple m ∧ pod m % 36 = 12) := by
  constructor
  · obtain ⟨_, n, q, hn, hq, _, _, he, _⟩ :=
      enlarge 3 9841111165832171 2903040 (by decide) (by decide) (by decide)
        (by
          intro i hi
          have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
          rcases this with rfl | rfl | rfl | rfl <;> decide +kernel) B
    exact ⟨n, q, hn, hq, by simpa using he 0 (by decide), by simpa using he 1 (by decide),
      he 2 (by decide), he 3 (by decide)⟩
  · obtain ⟨_, n, q, hn, hq, _, _, he, hr⟩ :=
      enlarge 2 8777211182711186 29503488 (by decide) (by decide) (by decide)
        (by
          intro i hi
          have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
          rcases this with rfl | rfl | rfl <;> decide +kernel) B
    refine ⟨n, hn, ?_⟩
    have he0 : pod n = q := by simpa using he 0 (by decide)
    rw [triple, he0]
    exact ⟨hq, ⟨by omega, by omega, by simpa using he 1 (by decide),
      he 2 (by decide)⟩, hr (by decide)⟩

/-- The two progressions share a core. After restoring the units digits 1 and 2,
the offsets needed for the first triple are 0, 1, 2, and for the second 0, 2, 4. -/
private theorem large_cores (B : Nat) :
    ∃ d n q : Nat, B < n ∧ B < q ∧ 10^d ≤ n ∧ n + 4 * q < 10^(d+1) ∧
      ∀ i ≤ 4, i ≠ 3 → pod (n + i * q) = q * 10 := by
  induction B with
  | zero =>
    refine ⟨14, 997741123115761, 2000376, by decide, by decide, by decide, by decide, ?_⟩
    intro i hi h3
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 4 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> decide +kernel
  | succ b ih =>
    obtain ⟨d, n, q, hn, hq, hl, hu, he⟩ := ih
    refine ⟨d+3, scale d n, q * 10, by unfold scale; omega, by omega, ?_, ?_, ?_⟩
    · unfold scale
      rw [Nat.pow_succ, Nat.pow_succ]
      omega
    · rw [scale_add]
      unfold scale
      rw [Nat.pow_succ 10 (d+3), Nat.pow_succ 10 (d+2), Nat.pow_succ 10 (d+1)]
      omega
    · intro i hi h3
      have := Nat.mul_le_mul_right q hi
      rw [scale_add, pod_scale d _ (by omega) (by omega), he i hi h3]

/-- Consecutive triple starts and both their digit products can simultaneously
exceed any prescribed bound. -/
public theorem large_consecutive (B : Nat) :
    ∃ m : Nat, B < m ∧ B < pod m ∧ B < pod (m + 1) ∧ triple m ∧ triple (m + 1) := by
  obtain ⟨_, n, q, hn, hq, _, _, he⟩ := large_cores B
  have h (i : Nat) (hi : i ≤ 4) (h3 : i ≠ 3) (u : Nat) (h1 : 0 < u) (h2 : u < 10) :
      pod ((n + i * q) * 10 + u) = u * (q * 10) := by
    rw [pod_step _ (by omega), show ((n + i * q) * 10 + u) % 10 = u by omega,
      show ((n + i * q) * 10 + u) / 10 = n + i * q by omega, he i hi h3]
  let m := n * 10 + 1
  have ha : pod m = q * 10 := by simpa [m] using h 0 (by decide) (by decide) 1 (by decide) (by decide)
  have hb : pod (m + 1) = 2 * (q * 10) := by
    simpa [m, Nat.add_assoc] using h 0 (by decide) (by decide) 2 (by decide) (by decide)
  refine ⟨m, by unfold m; omega, ?_⟩
  simp only [triple, ha, hb]
  refine ⟨by omega, by omega, ⟨by unfold m; omega, by omega, ?_, ?_⟩,
    by unfold m; omega, by omega, ?_, ?_⟩
  · rw [show m + q * 10 = (n + 1 * q) * 10 + 1 by unfold m; omega,
      h 1 (by decide) (by decide) 1 (by decide) (by decide), Nat.one_mul]
  · rw [show m + 2 * (q * 10) = (n + 2 * q) * 10 + 1 by unfold m; omega,
      h 2 (by decide) (by decide) 1 (by decide) (by decide), Nat.one_mul]
  · rw [show m + 1 + 2 * (q * 10) = (n + 2 * q) * 10 + 2 by unfold m; omega,
      h 2 (by decide) (by decide) 2 (by decide) (by decide)]
  · rw [show m + 1 + 2 * (2 * (q * 10)) = (n + 4 * q) * 10 + 2 by unfold m; omega,
      h 4 (by decide) (by decide) 2 (by decide) (by decide)]

end DigitChains

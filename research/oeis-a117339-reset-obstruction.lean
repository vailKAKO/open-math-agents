import Mathlib

/-!
# A concrete obstruction to monotonicity of divisor-three resets

Source recurrence: https://oeis.org/A117339 . The two recurrence definitions
are copied verbatim from the exact source statement, in a separate namespace.
This refutes a possible stronger invariant, NOT eventual periodicity.
-/
namespace A117339Obstruction

def reduceSum (sum : ℕ) : ℕ :=
  if sum.Prime then sum else sum / (sum.primeFactorsList.getLastD 1)

def term (first second : ℕ) : ℕ → ℕ
  | 0 => first
  | 1 => second
  | n + 2 => reduceSum (term first second n + term first second (n + 1))

def divisor (s : ℕ) : ℕ := if s.Prime then 1 else s.primeFactorsList.getLastD 1

def signature (a b n : ℕ) : ℕ := divisor (term a b n + term a b (n+1))

/-- Along the same positive coprime orbit, odd divisor-three outputs increase
from 3 to 9 over thirteen updates. Local reset descent does not extend to
arbitrary return times. -/
theorem reset_growth_counterexample :
    Nat.Coprime 1 8 ∧ signature 1 8 0 = 3 ∧ signature 1 8 13 = 3 ∧
      term 1 8 2 = 3 ∧ term 1 8 15 = 9 := by
  decide +kernel

#print axioms reset_growth_counterexample
end A117339Obstruction

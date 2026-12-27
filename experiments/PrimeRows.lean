import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum.Prime

/-! A finite test of the projection approach to #711.
The index i records the three binary digits of a row. Flipping digit j
keeps its j-th point fixed, and reverses the sign of the row.
-/

namespace PrimeRows

def start : ℕ := 407375463681385085172092976151051

def step (i : Fin 8) : ℕ :=
  17341 + 210 * (i.val % 2 + 3 * (i.val / 2 % 2) + 9 * (i.val / 4))

def base (i : Fin 8) : ℕ :=
  1 + 210 * (21 - 3 * (i.val / 2 % 2) - 18 * (i.val / 4))

def offset (i : Fin 8) (j : Fin 3) : ℕ := base i + j.val * step i

def parity (i : Fin 8) : ℕ :=
  (i.val % 2 + i.val / 2 % 2 + i.val / 4) % 2

def pick (i : Fin 8) : Fin 3 := if parity i = 0 then 0 else 1

set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

theorem prime_steps : ∀ i : Fin 8, (step i).Prime := by
  intro i
  fin_cases i <;> norm_num [step]

theorem rows :
    (∀ i k, step i = step k → i = k) ∧
    (∀ i, 0 < base i ∧ base i ≤ step i ∧ base i + 2 * step i ≤ 40143 ∧
      40143 < base i + 3 * step i) ∧
    (∀ i j, step i ∣ start + offset i j) := by decide

theorem shared :
    ∀ i j, ∃ k, parity i ≠ parity k ∧ offset i j = offset k j ∧
      ∀ u v, offset i j = offset u v → (u = i ∨ u = k) ∧ v = j := by decide

theorem assignment :
    ∀ i k, start + offset i (pick i) = start + offset k (pick k) → i = k := by decide

#print axioms prime_steps
#print axioms rows
#print axioms shared
#print axioms assignment

end PrimeRows

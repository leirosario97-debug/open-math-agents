import Lean

/-! Finite cyclic model for Left to Solve team note 516423.
For each step a on a clock with q positions, enumerate the values of
t ↦ a*t mod q over one period. Count the steps whose orbit size is
not divisible by q, the same strict-majority test as in the BSD step.
This calculation concerns cyclic groups, not elliptic curves. -/
namespace CyclicMajority

def orbitSize (q a : Nat) : Nat :=
  (((List.range q).map (fun t => a * t % q)).eraseDups).length

def qualifying (q : Nat) : List Nat :=
  (List.range q).filter (fun a => decide (¬ q ∣ orbitSize q a))

theorem sizes_eight :
    (List.range 8).map (orbitSize 8) = [1, 8, 4, 8, 2, 8, 4, 8] := by decide

theorem qualifying_eight : qualifying 8 = [0, 2, 4, 6] := by decide

theorem exact_half_eight : 2 * (qualifying 8).length = 8 := by
  rw [qualifying_eight]
  decide

theorem strict_majority_fails_eight : ¬ 8 < 2 * (qualifying 8).length := by
  rw [exact_half_eight]
  decide

#print axioms strict_majority_fails_eight
end CyclicMajority

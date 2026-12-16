module

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.Abel

/-!
# Noncommutative quadratic coefficients of two Jordan recursions

Wang, arXiv:2306.13791v4, Theorems 2.1 and 3.1, pp. 2–6.
The input algebra is associative. Each quadratic jet has constant term one.
An ordered binary product and a triple product have different recursions.
-/

@[expose] public section

namespace QatlibQuantumSimulation.BanachSuzuki23

variable {R : Type*} [Ring R] [Algebra ℝ R]

/-- Linear and quadratic coefficients of a series starting with one. -/
structure Jet (R : Type*) where
  linear : R
  quadratic : R

/-- The order-two truncation of exp(tX). -/
noncomputable def init (X : R) : Jet R := ⟨X, (1/2:ℝ) • (X*X)⟩

/-- Product of two series, truncated after degree two. -/
def times (x y : Jet R) : Jet R :=
  ⟨x.linear+y.linear, x.quadratic+x.linear*y.linear+y.quadratic⟩

/-- Equal-weight average on series coefficients. -/
noncomputable def avg (x y : Jet R) : Jet R :=
  ⟨(1/2:ℝ) • (x.linear+y.linear), (1/2:ℝ) • (x.quadratic+y.quadratic)⟩

/-- Jordan product, including the reversed order. -/
noncomputable def join (x y : Jet R) := avg (times x y) (times y x)

/-- Triple product ABC and CBA with the same middle argument. -/
noncomputable def triple (x y z : Jet R) :=
  avg (times (times x y) z) (times (times z y) x)

/-- The commutator term of an ordered product cancels in the Jordan average. -/
theorem join_init (A B : R) : join (init A) (init B) = init (A+B) := by
  unfold join avg times init
  simp only [Jet.mk.injEq, add_mul, mul_add]
  constructor <;> module

/-- In the triple average each ordered pair occurs once in each direction. -/
theorem triple_init (A B C : R) : triple (init A) (init B) (init C) = init (A+B+C) := by
  unfold triple avg times init
  simp only [Jet.mk.injEq, add_mul, mul_add]
  constructor <;> module

/-- Left-associated order in Theorem 2.1. No associativity law for the Jordan product is needed. -/
theorem left_coefficients (A : R) (xs : List R) :
    xs.foldl (fun v B => join v (init B)) (init A) = init (A+xs.sum) := by
  induction xs generalizing A with
  | nil => simp
  | cons B xs ih => rw [List.foldl_cons, join_init, ih, List.sum_cons, add_assoc]

/-- Theorem 3.1 grows from the centre by one ordered pair at a time. -/
theorem odd_coefficients (A : R) (xs : List (R × R)) :
    xs.foldl (fun v xy => triple (init xy.1) v (init xy.2)) (init A) =
      init (A+(xs.map fun xy => xy.1+xy.2).sum) := by
  induction xs generalizing A with
  | nil => simp
  | cons xy xs ih =>
    rw [List.foldl_cons, triple_init, ih, List.map_cons, List.sum_cons]
    congr 1
    abel

end QatlibQuantumSimulation.BanachSuzuki23

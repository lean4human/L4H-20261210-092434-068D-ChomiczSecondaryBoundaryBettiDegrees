import Mathlib

abbrev ChomiczBoundaryGenerators := Fin 4 → ℕ
abbrev ChomiczBoundaryFactorization := Fin 4 → ℕ
abbrev ChomiczBoundaryCriticalCoefficients := Fin 4 → ℕ
abbrev ChomiczBoundaryPositiveCriticalCoefficients := Fin 4 → Fin 4 → ℕ

-- The factorization map and its full fibers.
def chomiczBoundarySemigroup (d : ChomiczBoundaryGenerators) : AddSubmonoid ℕ :=
  AddSubmonoid.closure (Set.range d)

/-- The source factorization morphism, evaluated in the ambient natural numbers. -/
def chomiczBoundaryEval (d : ChomiczBoundaryGenerators) (z : ChomiczBoundaryFactorization) : ℕ :=
  ∑ i : Fin 4, z i * d i

def chomiczBoundaryFactorizations (d : ChomiczBoundaryGenerators) (n : ℕ) : Set ChomiczBoundaryFactorization :=
  {z | chomiczBoundaryEval d z = n}

abbrev ChomiczBoundaryFiber (d : ChomiczBoundaryGenerators) (n : ℕ) :=
  {z : ChomiczBoundaryFactorization // z ∈ chomiczBoundaryFactorizations d n}

-- Adjacency uses a common positive coordinate within a fixed fiber.
def chomiczBoundaryGraph (d : ChomiczBoundaryGenerators) (n : ℕ) : SimpleGraph (ChomiczBoundaryFiber d n) :=
  SimpleGraph.fromRel (fun z w => ∃ i : Fin 4, 0 < z.val i ∧ 0 < w.val i)

def ChomiczBoundaryReachable (d : ChomiczBoundaryGenerators) (n : ℕ) (z w : ChomiczBoundaryFiber d n) : Prop :=
  (chomiczBoundaryGraph d n).Reachable z w

def chomiczBoundaryBetti (d : ChomiczBoundaryGenerators) : Set ℕ :=
  {n | n ∈ chomiczBoundarySemigroup d ∧ ∃ z w : ChomiczBoundaryFiber d n, ¬ ChomiczBoundaryReachable d n z w}

-- The generator tuple and the two families of least coefficients.
def ChomiczBoundaryIsNumericalGeneratingTuple (d : ChomiczBoundaryGenerators) : Prop :=
  (∀ i : Fin 4, 0 < d i) ∧
  Nat.gcd (Nat.gcd (d 0) (d 1)) (Nat.gcd (d 2) (d 3)) = 1 ∧
  ∀ i : Fin 4, d i ∉ AddSubmonoid.closure (d '' {j : Fin 4 | j ≠ i})

def ChomiczBoundaryIsCriticalCoefficient (d : ChomiczBoundaryGenerators) (i : Fin 4) (a : ℕ) : Prop :=
  IsLeast {n : ℕ | 0 < n ∧ ∃ z : ChomiczBoundaryFactorization, z i = 0 ∧ chomiczBoundaryEval d z = n * d i} a

def ChomiczBoundaryIsCriticalData (d : ChomiczBoundaryGenerators) (a : ChomiczBoundaryCriticalCoefficients) : Prop :=
  ∀ i : Fin 4, ChomiczBoundaryIsCriticalCoefficient d i (a i)

def ChomiczBoundaryIsPositiveCriticalCoefficient (d : ChomiczBoundaryGenerators) (m i : Fin 4) (b : ℕ) : Prop :=
  IsLeast {n : ℕ | 0 < n ∧ ∃ z : ChomiczBoundaryFactorization,
    z i = 0 ∧ 0 < z m ∧ chomiczBoundaryEval d z = n * d i} b

def ChomiczBoundaryIsPositiveCriticalData (d : ChomiczBoundaryGenerators) (b : ChomiczBoundaryPositiveCriticalCoefficients) : Prop :=
  (∀ m : Fin 4, b m m = 0) ∧
  ∀ m i : Fin 4, i ≠ m → ChomiczBoundaryIsPositiveCriticalCoefficient d m i (b m i)

-- The order pairs the two complete critical fibers.
def chomiczBoundaryCoefficient (b : ChomiczBoundaryPositiveCriticalCoefficients) (i : Fin 4) : ℕ := b 0 i

def ChomiczBoundaryIsPrimary (a : ChomiczBoundaryCriticalCoefficients) (b : ChomiczBoundaryPositiveCriticalCoefficients) : Prop :=
  ∃ m i j : Fin 4, i ≠ m ∧ j ≠ m ∧ i ≠ j ∧ a i = b m i ∧ a j = b m j

def chomiczBoundaryPure (i : Fin 4) (n : ℕ) : ChomiczBoundaryFactorization := fun j => if j = i then n else 0

def ChomiczBoundaryHasSecondaryOrdering (d : ChomiczBoundaryGenerators) (a : ChomiczBoundaryCriticalCoefficients) : Prop :=
  a 0 * d 0 ≠ a 2 * d 2 ∧
  chomiczBoundaryFactorizations d (a 0 * d 0) = {chomiczBoundaryPure 0 (a 0), chomiczBoundaryPure 1 (a 1)} ∧
  chomiczBoundaryFactorizations d (a 1 * d 1) = {chomiczBoundaryPure 0 (a 0), chomiczBoundaryPure 1 (a 1)} ∧
  chomiczBoundaryFactorizations d (a 2 * d 2) = {chomiczBoundaryPure 2 (a 2), chomiczBoundaryPure 3 (a 3)} ∧
  chomiczBoundaryFactorizations d (a 3 * d 3) = {chomiczBoundaryPure 2 (a 2), chomiczBoundaryPure 3 (a 3)}

def ChomiczBoundaryIsOrderedSecondary (d : ChomiczBoundaryGenerators) (a : ChomiczBoundaryCriticalCoefficients)
    (b : ChomiczBoundaryPositiveCriticalCoefficients) : Prop :=
  ChomiczBoundaryIsNumericalGeneratingTuple d ∧ ChomiczBoundaryIsCriticalData d a ∧ ChomiczBoundaryIsPositiveCriticalData d b ∧
    ¬ ChomiczBoundaryIsPrimary a b ∧ ChomiczBoundaryHasSecondaryOrdering d a

def chomiczBoundaryLeftPair (d : ChomiczBoundaryGenerators) (n : ℕ) : Set (ChomiczBoundaryFiber d n) :=
  {z | z.val 2 = 0 ∧ z.val 3 = 0}

def chomiczBoundaryRightPair (d : ChomiczBoundaryGenerators) (n : ℕ) : Set (ChomiczBoundaryFiber d n) :=
  {z | z.val 0 = 0 ∧ z.val 1 = 0}

def ChomiczBoundaryHasExactlyPairComponents (d : ChomiczBoundaryGenerators) (n : ℕ) : Prop :=
  ∃ c₀ c₁ : (chomiczBoundaryGraph d n).ConnectedComponent,
    c₀ ≠ c₁ ∧ c₀.supp = chomiczBoundaryLeftPair d n ∧ c₁.supp = chomiczBoundaryRightPair d n ∧
      ∀ c : (chomiczBoundaryGraph d n).ConnectedComponent, c = c₀ ∨ c = c₁

-- Both boundary indices are quantified over all ordered secondary data.
def wishpool_target_prop : Prop :=
  (∀ d : ChomiczBoundaryGenerators, ChomiczBoundaryIsNumericalGeneratingTuple d →
    ∃ (a : ChomiczBoundaryCriticalCoefficients) (b : ChomiczBoundaryPositiveCriticalCoefficients),
      ChomiczBoundaryIsCriticalData d a ∧ ChomiczBoundaryIsPositiveCriticalData d b) ∧
  ∀ (d : ChomiczBoundaryGenerators) (a : ChomiczBoundaryCriticalCoefficients) (b : ChomiczBoundaryPositiveCriticalCoefficients),
    ChomiczBoundaryIsOrderedSecondary d a b →
    ∀ i : Fin 4, (i = 2 ∨ i = 3) →
      let p : ℕ := Nat.gcd (d 0) (d 1)
      let r : ℕ := p / Nat.gcd p (d i)
      let n : ℕ := chomiczBoundaryCoefficient b i * d i
      (n ∈ chomiczBoundaryBetti d ↔ chomiczBoundaryCoefficient b i = r) ∧
      (chomiczBoundaryCoefficient b i = r → ChomiczBoundaryHasExactlyPairComponents d n) ∧
      (chomiczBoundaryCoefficient b i ≠ r → (chomiczBoundaryGraph d n).Connected)

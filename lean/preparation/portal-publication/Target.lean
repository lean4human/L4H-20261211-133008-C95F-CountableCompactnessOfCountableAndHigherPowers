import Mathlib

def wishpool_target_prop : Prop :=
  ∃ (X : Type) (t : TopologicalSpace X) (I : Type),
    letI : TopologicalSpace X := t
    ¬ Countable I ∧
      CountablyCompactSpace (ℕ → X) ∧
      ¬ CountablyCompactSpace (I → X)

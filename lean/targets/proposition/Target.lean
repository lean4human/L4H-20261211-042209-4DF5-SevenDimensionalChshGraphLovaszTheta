import Mathlib

def wishpool_target_prop : Prop :=
  let V := ZMod 7 × ZMod 7 × ZMod 7
  let bobOutcome : V → ZMod 7 := fun v => -(v.1 * v.2.1) - v.2.2
  let adjacent : V → V → Prop := fun v w =>
    (v.1 = w.1 ∧ v.2.2 ≠ w.2.2) ∨
    (v.2.1 = w.2.1 ∧ bobOutcome v ≠ bobOutcome w)
  let sumVertices : (V → ℝ) → ℝ := fun f => Finset.univ.sum f
  IsGreatest
    {t : ℝ | ∃ M : V → V → ℝ,
      (∀ v w, M v w = M w v) ∧
      (∀ x : V → ℝ, 0 ≤ sumVertices (fun v =>
        sumVertices (fun w => x v * M v w * x w))) ∧
      sumVertices (fun v => M v v) = 1 ∧
      (∀ v w, adjacent v w → M v w = 0) ∧
      t = sumVertices (fun v => sumVertices (fun w => M v w))}
    ((7 : ℝ) * (7 + Real.sqrt 7) / 2)

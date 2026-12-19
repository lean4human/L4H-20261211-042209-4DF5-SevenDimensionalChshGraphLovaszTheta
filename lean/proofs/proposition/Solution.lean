import Mathlib
import Target

private abbrev V7 := ZMod 7 × ZMod 7 × ZMod 7

private def bob7 (v : V7) : ZMod 7 := -(v.1 * v.2.1) - v.2.2

private def adj7 (v w : V7) : Prop :=
  (v.1 = w.1 ∧ v.2.2 ≠ w.2.2) ∨ (v.2.1 = w.2.1 ∧ bob7 v ≠ bob7 w)

private def I7 : Matrix V7 V7 ℝ := 1
private def J7 : Matrix V7 V7 ℝ := Matrix.of fun _ _ => 1
private def GXY7 : Matrix V7 V7 ℝ := Matrix.of fun v w => if v.1 = w.1 ∧ v.2.1 = w.2.1 then 1 else 0
private def GX7 : Matrix V7 V7 ℝ := Matrix.of fun v w => if v.1 = w.1 then 1 else 0
private def GY7 : Matrix V7 V7 ℝ := Matrix.of fun v w => if v.2.1 = w.2.1 then 1 else 0
private def GA7 : Matrix V7 V7 ℝ := Matrix.of fun v w => if v.1 = w.1 ∧ v.2.2 = w.2.2 then 1 else 0
private def GB7 : Matrix V7 V7 ℝ := Matrix.of fun v w => if v.2.1 = w.2.1 ∧ bob7 v = bob7 w then 1 else 0
private def GAB7 : Matrix V7 V7 ℝ := Matrix.of fun v w => if v.2.2 - w.2.2 = (w.1 - v.1) * w.2.1 then 1 else 0
private def GBA7 : Matrix V7 V7 ℝ := Matrix.of fun v w => if w.2.2 - v.2.2 = (v.1 - w.1) * v.2.1 then 1 else 0

private lemma card_V7 : (Finset.univ : Finset V7).card = 343 := by
  change Fintype.card V7 = 343
  simp [V7]

private lemma sum_V7 (f : V7 → ℝ) :
    (∑ v : V7, f v) = ∑ x : ZMod 7, ∑ y : ZMod 7, ∑ a : ZMod 7, f (x, y, a) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_prod_type]

private lemma bob7_eq_iff (x y a b : ZMod 7) :
    bob7 (x, y, a) = b ↔ a = -(x * y) - b := by
  simp only [bob7]
  constructor <;> intro h <;> linear_combination -h

private lemma sum_ite_zmod7 (c : ZMod 7) (f : ZMod 7 → ℝ) :
    (∑ x : ZMod 7, if x = c then f x else 0) = f c := by
  simp

private lemma sum_ite_zmod7' (c : ZMod 7) (f : ZMod 7 → ℝ) :
    (∑ x : ZMod 7, if c = x then f x else 0) = f c := by
  simp

-- Transposes
private lemma I7_T : I7.transpose = I7 := Matrix.transpose_one
private lemma J7_T : J7.transpose = J7 := by ext v w; simp [J7]
private lemma GXY7_T : GXY7.transpose = GXY7 := by
  ext v w; simp only [Matrix.transpose_apply, GXY7, Matrix.of_apply, eq_comm]
private lemma GX7_T : GX7.transpose = GX7 := by
  ext v w; simp only [Matrix.transpose_apply, GX7, Matrix.of_apply, eq_comm]
private lemma GY7_T : GY7.transpose = GY7 := by
  ext v w; simp only [Matrix.transpose_apply, GY7, Matrix.of_apply, eq_comm]
private lemma GA7_T : GA7.transpose = GA7 := by
  ext v w; simp only [Matrix.transpose_apply, GA7, Matrix.of_apply, eq_comm]
private lemma GB7_T : GB7.transpose = GB7 := by
  ext v w; simp only [Matrix.transpose_apply, GB7, Matrix.of_apply, eq_comm]
private lemma GAB7_T : GAB7.transpose = GBA7 := by
  ext v w; simp only [Matrix.transpose_apply, GAB7, GBA7, Matrix.of_apply]
private lemma GBA7_T : GBA7.transpose = GAB7 := by
  ext v w; simp only [Matrix.transpose_apply, GAB7, GBA7, Matrix.of_apply]

-- Multiplication table
private lemma J7_mul_J7 : J7 * J7 = (343 : ℝ) • J7 := by
  ext v w; simp [Matrix.mul_apply, J7]

private lemma GX7_mul_GX7 : GX7 * GX7 = (49 : ℝ) • GX7 := by
  ext v w
  simp only [Matrix.mul_apply, GX7, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, sum_V7]
  rw [Finset.sum_eq_single v.1]
  · by_cases h : v.1 = w.1 <;> simp [h]; norm_num
  · intro x _ hx; refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun a _ => ?_; simp [hx.symm]
  · intro hm; exact absurd (Finset.mem_univ _) hm

private lemma GY7_mul_GY7 : GY7 * GY7 = (49 : ℝ) • GY7 := by
  ext v w
  simp only [Matrix.mul_apply, GY7, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, sum_V7]
  have hinner : ∀ x : ZMod 7,
      (∑ y : ZMod 7, ∑ a : ZMod 7,
        (if v.2.1 = y then (1 : ℝ) else 0) * (if y = w.2.1 then 1 else 0)) =
      if v.2.1 = w.2.1 then 7 else 0 := by
    intro x
    rw [Finset.sum_eq_single v.2.1]
    · by_cases h : v.2.1 = w.2.1 <;> simp [h]
    · intro y _ hy; refine Finset.sum_eq_zero fun a _ => ?_; simp [hy.symm]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [Finset.sum_congr rfl fun x _ => hinner x]
  by_cases h : v.2.1 = w.2.1
  · simp [h]; norm_num
  · simp [h]

private lemma GX7_mul_GY7 : GX7 * GY7 = (7 : ℝ) • J7 := by
  ext v w
  simp only [Matrix.mul_apply, GX7, GY7, J7, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, sum_V7]
  rw [Finset.sum_eq_single v.1]
  · rw [Finset.sum_eq_single w.2.1]
    · simp
    · intro y _ hy; refine Finset.sum_eq_zero fun a _ => ?_; simp [hy]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · intro x _ hx; refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun a _ => ?_; simp [hx.symm]
  · intro hm; exact absurd (Finset.mem_univ _) hm

private lemma GY7_mul_GX7 : GY7 * GX7 = (7 : ℝ) • J7 := by
  ext v w
  simp only [Matrix.mul_apply, GX7, GY7, J7, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, sum_V7]
  rw [Finset.sum_eq_single w.1]
  · rw [Finset.sum_eq_single v.2.1]
    · simp
    · intro y _ hy; refine Finset.sum_eq_zero fun a _ => ?_; simp [hy.symm]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · intro x _ hx; refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun a _ => ?_; simp [hx]
  · intro hm; exact absurd (Finset.mem_univ _) hm

private lemma GXY7_mul_GXY7 : GXY7 * GXY7 = (7 : ℝ) • GXY7 := by
  ext v w
  simp only [Matrix.mul_apply, GXY7, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, sum_V7]
  rw [Finset.sum_eq_single v.1]
  · rw [Finset.sum_eq_single v.2.1]
    · by_cases h1 : v.1 = w.1 <;> by_cases h2 : v.2.1 = w.2.1 <;> simp [h1, h2]
    · intro y _ hy; refine Finset.sum_eq_zero fun a _ => ?_; simp [hy.symm]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · intro x _ hx; refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun a _ => ?_; simp [hx.symm]
  · intro hm; exact absurd (Finset.mem_univ _) hm

private lemma GXY7_mul_GX7 : GXY7 * GX7 = (7 : ℝ) • GX7 := by
  ext v w
  simp only [Matrix.mul_apply, GXY7, GX7, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, sum_V7]
  rw [Finset.sum_eq_single v.1]
  · rw [Finset.sum_eq_single v.2.1]
    · by_cases h : v.1 = w.1 <;> simp [h]
    · intro y _ hy; refine Finset.sum_eq_zero fun a _ => ?_; simp [hy.symm]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · intro x _ hx; refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun a _ => ?_; simp [hx.symm]
  · intro hm; exact absurd (Finset.mem_univ _) hm

private lemma GX7_mul_GXY7 : GX7 * GXY7 = (7 : ℝ) • GX7 := by
  ext v w
  simp only [Matrix.mul_apply, GXY7, GX7, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, sum_V7]
  rw [Finset.sum_eq_single w.1]
  · rw [Finset.sum_eq_single w.2.1]
    · by_cases h : v.1 = w.1 <;> simp [h]
    · intro y _ hy; refine Finset.sum_eq_zero fun a _ => ?_; simp [hy]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · intro x _ hx; refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun a _ => ?_; simp [hx]
  · intro hm; exact absurd (Finset.mem_univ _) hm

private lemma GXY7_mul_GY7 : GXY7 * GY7 = (7 : ℝ) • GY7 := by
  ext v w
  simp only [Matrix.mul_apply, GXY7, GY7, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, sum_V7]
  rw [Finset.sum_eq_single v.1]
  · rw [Finset.sum_eq_single v.2.1]
    · by_cases h : v.2.1 = w.2.1 <;> simp [h]
    · intro y _ hy; refine Finset.sum_eq_zero fun a _ => ?_; simp [hy.symm]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · intro x _ hx; refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun a _ => ?_; simp [hx.symm]
  · intro hm; exact absurd (Finset.mem_univ _) hm

private lemma GY7_mul_GXY7 : GY7 * GXY7 = (7 : ℝ) • GY7 := by
  ext v w
  simp only [Matrix.mul_apply, GXY7, GY7, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, sum_V7]
  rw [Finset.sum_eq_single w.1]
  · rw [Finset.sum_eq_single w.2.1]
    · by_cases h : v.2.1 = w.2.1 <;> simp [h]
    · intro y _ hy; refine Finset.sum_eq_zero fun a _ => ?_; simp [hy]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · intro x _ hx; refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun a _ => ?_; simp [hx]
  · intro hm; exact absurd (Finset.mem_univ _) hm

private lemma GXY7_mul_J7 : GXY7 * J7 = (7 : ℝ) • J7 := by
  ext v w
  simp only [Matrix.mul_apply, GXY7, J7, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, sum_V7]
  rw [Finset.sum_eq_single v.1]
  · rw [Finset.sum_eq_single v.2.1]
    · simp
    · intro y _ hy; refine Finset.sum_eq_zero fun a _ => ?_; simp [hy.symm]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · intro x _ hx; refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun a _ => ?_; simp [hx.symm]
  · intro hm; exact absurd (Finset.mem_univ _) hm

private lemma J7_mul_GXY7 : J7 * GXY7 = (7 : ℝ) • J7 := by
  ext v w
  simp only [Matrix.mul_apply, GXY7, J7, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, sum_V7]
  rw [Finset.sum_eq_single w.1]
  · rw [Finset.sum_eq_single w.2.1]
    · simp
    · intro y _ hy; refine Finset.sum_eq_zero fun a _ => ?_; simp [hy]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · intro x _ hx; refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun a _ => ?_; simp [hx]
  · intro hm; exact absurd (Finset.mem_univ _) hm

private lemma GX7_mul_J7 : GX7 * J7 = (49 : ℝ) • J7 := by
  ext v w
  simp only [Matrix.mul_apply, GX7, J7, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, sum_V7]
  rw [Finset.sum_eq_single v.1]
  · simp; norm_num
  · intro x _ hx; refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun a _ => ?_; simp [hx.symm]
  · intro hm; exact absurd (Finset.mem_univ _) hm

private lemma J7_mul_GX7 : J7 * GX7 = (49 : ℝ) • J7 := by
  ext v w
  simp only [Matrix.mul_apply, GX7, J7, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, sum_V7]
  rw [Finset.sum_eq_single w.1]
  · simp; norm_num
  · intro x _ hx; refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun a _ => ?_; simp [hx]
  · intro hm; exact absurd (Finset.mem_univ _) hm

private lemma GY7_mul_J7 : GY7 * J7 = (49 : ℝ) • J7 := by
  ext v w
  simp only [Matrix.mul_apply, GY7, J7, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, sum_V7]
  have hinner : ∀ x : ZMod 7, (∑ y : ZMod 7, ∑ a : ZMod 7, (if v.2.1 = y then (1 : ℝ) else 0) * 1) = 7 := by
    intro x
    rw [Finset.sum_eq_single v.2.1]
    · simp
    · intro y _ hy; refine Finset.sum_eq_zero fun a _ => ?_; simp [hy.symm]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [Finset.sum_congr rfl fun x _ => hinner x]; simp; norm_num

private lemma J7_mul_GY7 : J7 * GY7 = (49 : ℝ) • J7 := by
  ext v w
  simp only [Matrix.mul_apply, GY7, J7, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, sum_V7]
  have hinner : ∀ x : ZMod 7, (∑ y : ZMod 7, ∑ a : ZMod 7, (1 : ℝ) * (if y = w.2.1 then 1 else 0)) = 7 := by
    intro x
    rw [Finset.sum_eq_single w.2.1]
    · simp
    · intro y _ hy; refine Finset.sum_eq_zero fun a _ => ?_; simp [hy]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [Finset.sum_congr rfl fun x _ => hinner x]; simp; norm_num

private lemma GA7_mul_GA7 : GA7 * GA7 = (7 : ℝ) • GA7 := by
  ext v w
  simp only [Matrix.mul_apply, GA7, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, sum_V7]
  rw [Finset.sum_eq_single v.1]
  · have hinner : ∀ y : ZMod 7,
        (∑ a : ZMod 7,
          (if v.1 = v.1 ∧ v.2.2 = a then (1 : ℝ) else 0) *
          (if v.1 = w.1 ∧ a = w.2.2 then 1 else 0)) =
        if v.1 = w.1 ∧ v.2.2 = w.2.2 then 1 else 0 := by
      intro y
      rw [Finset.sum_eq_single v.2.2]
      · by_cases h1 : v.1 = w.1 <;> by_cases h2 : v.2.2 = w.2.2 <;> simp [h1, h2]
      · intro a _ ha; simp [ha.symm]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [Finset.sum_congr rfl fun y _ => hinner y]; simp
  · intro x _ hx; refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun a _ => ?_; simp [hx.symm]
  · intro hm; exact absurd (Finset.mem_univ _) hm

private lemma GB7_mul_GB7 : GB7 * GB7 = (7 : ℝ) • GB7 := by
  ext v w
  simp only [Matrix.mul_apply, GB7, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, sum_V7]
  have hinner : ∀ x : ZMod 7,
      (∑ y : ZMod 7, ∑ a : ZMod 7,
        (if v.2.1 = y ∧ bob7 v = bob7 (x, y, a) then (1 : ℝ) else 0) *
        (if y = w.2.1 ∧ bob7 (x, y, a) = bob7 w then 1 else 0)) =
      if v.2.1 = w.2.1 ∧ bob7 v = bob7 w then 1 else 0 := by
    intro x
    rw [Finset.sum_eq_single v.2.1]
    · rw [Finset.sum_eq_single (-(x * v.2.1) - bob7 v)]
      · have hb : bob7 (x, v.2.1, -(x * v.2.1) - bob7 v) = bob7 v := by simp [bob7]
        rw [hb]
        by_cases h1 : v.2.1 = w.2.1 <;> by_cases h2 : bob7 v = bob7 w <;> simp [h1, h2]
      · intro a _ ha
        have hb : bob7 v ≠ bob7 (x, v.2.1, a) := by
          intro h; exact ha ((bob7_eq_iff x v.2.1 a (bob7 v)).mp h.symm)
        simp [hb]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro y _ hy; refine Finset.sum_eq_zero fun a _ => ?_; simp [hy.symm]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [Finset.sum_congr rfl fun x _ => hinner x]; simp

private lemma GA7_mul_GX7 : GA7 * GX7 = (7 : ℝ) • GX7 := by
  ext v w
  simp only [Matrix.mul_apply, GA7, GX7, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, sum_V7]
  rw [Finset.sum_eq_single v.1]
  · have hinner : ∀ y : ZMod 7,
        (∑ a : ZMod 7, (if v.1 = v.1 ∧ v.2.2 = a then (1 : ℝ) else 0) * (if v.1 = w.1 then 1 else 0)) =
        if v.1 = w.1 then 1 else 0 := by
      intro y
      rw [Finset.sum_eq_single v.2.2]
      · by_cases h : v.1 = w.1 <;> simp [h]
      · intro a _ ha; simp [ha.symm]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [Finset.sum_congr rfl fun y _ => hinner y]; simp
  · intro x _ hx; refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun a _ => ?_; simp [hx.symm]
  · intro hm; exact absurd (Finset.mem_univ _) hm

private lemma GX7_mul_GA7 : GX7 * GA7 = (7 : ℝ) • GX7 := by
  have h := congrArg Matrix.transpose GA7_mul_GX7
  simpa [Matrix.transpose_mul, GA7_T, GX7_T] using h

private lemma GB7_mul_GY7 : GB7 * GY7 = (7 : ℝ) • GY7 := by
  ext v w
  simp only [Matrix.mul_apply, GB7, GY7, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, sum_V7]
  have hinner : ∀ x : ZMod 7,
      (∑ y : ZMod 7, ∑ a : ZMod 7,
        (if v.2.1 = y ∧ bob7 v = bob7 (x, y, a) then (1 : ℝ) else 0) *
        (if y = w.2.1 then 1 else 0)) =
      if v.2.1 = w.2.1 then 1 else 0 := by
    intro x
    rw [Finset.sum_eq_single v.2.1]
    · rw [Finset.sum_eq_single (-(x * v.2.1) - bob7 v)]
      · have hb : bob7 (x, v.2.1, -(x * v.2.1) - bob7 v) = bob7 v := by simp [bob7]
        rw [hb]
        by_cases h : v.2.1 = w.2.1 <;> simp [h]
      · intro a _ ha
        have hb : bob7 v ≠ bob7 (x, v.2.1, a) := by
          intro heq; exact ha ((bob7_eq_iff x v.2.1 a (bob7 v)).mp heq.symm)
        simp [hb]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro y _ hy; refine Finset.sum_eq_zero fun a _ => ?_; simp [hy.symm]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [Finset.sum_congr rfl fun x _ => hinner x]; simp

private lemma GY7_mul_GB7 : GY7 * GB7 = (7 : ℝ) • GY7 := by
  have h := congrArg Matrix.transpose GB7_mul_GY7
  simpa [Matrix.transpose_mul, GB7_T, GY7_T] using h

private lemma GA7_mul_GY7 : GA7 * GY7 = J7 := by
  ext v w
  simp only [Matrix.mul_apply, GA7, GY7, J7, Matrix.of_apply, sum_V7]
  rw [Finset.sum_eq_single v.1]
  · rw [Finset.sum_eq_single w.2.1]
    · rw [Finset.sum_eq_single v.2.2]
      · simp
      · intro a _ ha; simp [ha.symm]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro y _ hy; refine Finset.sum_eq_zero fun a _ => ?_; simp [hy]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · intro x _ hx; refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun a _ => ?_; simp [hx.symm]
  · intro hm; exact absurd (Finset.mem_univ _) hm

private lemma GY7_mul_GA7 : GY7 * GA7 = J7 := by
  have h := congrArg Matrix.transpose GA7_mul_GY7
  simpa [Matrix.transpose_mul, GA7_T, GY7_T, J7_T] using h

private lemma GX7_mul_GB7 : GX7 * GB7 = J7 := by
  ext v w
  simp only [Matrix.mul_apply, GX7, GB7, J7, Matrix.of_apply, sum_V7]
  rw [Finset.sum_eq_single v.1]
  · rw [Finset.sum_eq_single w.2.1]
    · rw [Finset.sum_eq_single (-(v.1 * w.2.1) - bob7 w)]
      · have hb : bob7 (v.1, w.2.1, -(v.1 * w.2.1) - bob7 w) = bob7 w := by simp [bob7]
        simp [hb]
      · intro a _ ha
        have hb : bob7 (v.1, w.2.1, a) ≠ bob7 w := by
          intro heq; exact ha ((bob7_eq_iff v.1 w.2.1 a (bob7 w)).mp heq)
        simp [hb]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro y _ hy; refine Finset.sum_eq_zero fun a _ => ?_; simp [hy]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · intro x _ hx; refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun a _ => ?_; simp [hx.symm]
  · intro hm; exact absurd (Finset.mem_univ _) hm

private lemma GB7_mul_GX7 : GB7 * GX7 = J7 := by
  have h := congrArg Matrix.transpose GX7_mul_GB7
  simpa [Matrix.transpose_mul, GB7_T, GX7_T, J7_T] using h

private lemma GA7_mul_J7 : GA7 * J7 = (7 : ℝ) • J7 := by
  ext v w
  simp only [Matrix.mul_apply, GA7, J7, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, sum_V7]
  rw [Finset.sum_eq_single v.1]
  · have hinner : ∀ y : ZMod 7, (∑ a : ZMod 7, (if v.1 = v.1 ∧ v.2.2 = a then (1 : ℝ) else 0) * 1) = 1 := by
      intro y; rw [Finset.sum_eq_single v.2.2]; · simp
      · intro a _ ha; simp [ha.symm]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [Finset.sum_congr rfl fun y _ => hinner y]; simp
  · intro x _ hx; refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun a _ => ?_; simp [hx.symm]
  · intro hm; exact absurd (Finset.mem_univ _) hm

private lemma J7_mul_GA7 : J7 * GA7 = (7 : ℝ) • J7 := by
  have h := congrArg Matrix.transpose GA7_mul_J7
  simpa [Matrix.transpose_mul, GA7_T, J7_T] using h

private lemma GB7_mul_J7 : GB7 * J7 = (7 : ℝ) • J7 := by
  ext v w
  simp only [Matrix.mul_apply, GB7, J7, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, sum_V7]
  have hinner : ∀ x : ZMod 7,
      (∑ y : ZMod 7, ∑ a : ZMod 7, (if v.2.1 = y ∧ bob7 v = bob7 (x, y, a) then (1 : ℝ) else 0) * 1) = 1 := by
    intro x
    rw [Finset.sum_eq_single v.2.1]
    · rw [Finset.sum_eq_single (-(x * v.2.1) - bob7 v)]
      · have hb : bob7 (x, v.2.1, -(x * v.2.1) - bob7 v) = bob7 v := by simp [bob7]
        simp [hb]
      · intro a _ ha
        have hb : bob7 v ≠ bob7 (x, v.2.1, a) := by
          intro heq; exact ha ((bob7_eq_iff x v.2.1 a (bob7 v)).mp heq.symm)
        simp [hb]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro y _ hy; refine Finset.sum_eq_zero fun a _ => ?_; simp [hy.symm]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [Finset.sum_congr rfl fun x _ => hinner x]; simp

private lemma J7_mul_GB7 : J7 * GB7 = (7 : ℝ) • J7 := by
  have h := congrArg Matrix.transpose GB7_mul_J7
  simpa [Matrix.transpose_mul, GB7_T, J7_T] using h

private lemma GXY7_mul_GA7 : GXY7 * GA7 = GX7 := by
  ext v w
  simp only [Matrix.mul_apply, GXY7, GA7, GX7, Matrix.of_apply, sum_V7]
  rw [Finset.sum_eq_single v.1]
  · rw [Finset.sum_eq_single v.2.1]
    · rw [Finset.sum_eq_single w.2.2]
      · by_cases h : v.1 = w.1 <;> simp [h]
      · intro a _ ha; simp [ha]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro y _ hy; refine Finset.sum_eq_zero fun a _ => ?_; simp [hy.symm]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · intro x _ hx; refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun a _ => ?_; simp [hx.symm]
  · intro hm; exact absurd (Finset.mem_univ _) hm

private lemma GA7_mul_GXY7 : GA7 * GXY7 = GX7 := by
  have h := congrArg Matrix.transpose GXY7_mul_GA7
  simpa [Matrix.transpose_mul, GXY7_T, GA7_T, GX7_T] using h

private lemma GXY7_mul_GB7 : GXY7 * GB7 = GY7 := by
  ext v w
  simp only [Matrix.mul_apply, GXY7, GB7, GY7, Matrix.of_apply, sum_V7]
  rw [Finset.sum_eq_single v.1]
  · rw [Finset.sum_eq_single v.2.1]
    · rw [Finset.sum_eq_single (-(v.1 * v.2.1) - bob7 w)]
      · have hb : bob7 (v.1, v.2.1, -(v.1 * v.2.1) - bob7 w) = bob7 w := by simp [bob7]
        rw [hb]
        by_cases h : v.2.1 = w.2.1 <;> simp [h]
      · intro a _ ha
        have hb : bob7 (v.1, v.2.1, a) ≠ bob7 w := by
          intro heq; exact ha ((bob7_eq_iff v.1 v.2.1 a (bob7 w)).mp heq)
        simp [hb]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro y _ hy; refine Finset.sum_eq_zero fun a _ => ?_; simp [hy.symm]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · intro x _ hx; refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun a _ => ?_; simp [hx.symm]
  · intro hm; exact absurd (Finset.mem_univ _) hm

private lemma GB7_mul_GXY7 : GB7 * GXY7 = GY7 := by
  have h := congrArg Matrix.transpose GXY7_mul_GB7
  simpa [Matrix.transpose_mul, GXY7_T, GB7_T, GY7_T] using h

private lemma GA7_mul_GB7 : GA7 * GB7 = GAB7 := by
  ext v w
  simp only [Matrix.mul_apply, GA7, GB7, GAB7, Matrix.of_apply, sum_V7]
  rw [Finset.sum_eq_single v.1]
  · rw [Finset.sum_eq_single w.2.1]
    · rw [Finset.sum_eq_single v.2.2]
      · have hiff : bob7 (v.1, w.2.1, v.2.2) = bob7 w ↔ v.2.2 - w.2.2 = (w.1 - v.1) * w.2.1 := by
          simp only [bob7]; constructor <;> intro h <;> linear_combination -h
        simp [hiff]
      · intro a _ ha; simp [ha.symm]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro y _ hy; refine Finset.sum_eq_zero fun a _ => ?_; simp [hy]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · intro x _ hx; refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun a _ => ?_; simp [hx.symm]
  · intro hm; exact absurd (Finset.mem_univ _) hm

private lemma GB7_mul_GA7 : GB7 * GA7 = GBA7 := by
  have h := congrArg Matrix.transpose GA7_mul_GB7
  simpa [Matrix.transpose_mul, GA7_T, GB7_T, GAB7_T] using h

private lemma GAB7_mul_GA7 : GAB7 * GA7 = (7 : ℝ) • GA7 + J7 - GX7 := by
  ext v w
  simp only [Matrix.mul_apply, GAB7, GA7, J7, GX7, Matrix.of_apply, Matrix.add_apply,
    Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sum_V7]
  rw [Finset.sum_eq_single w.1]
  · have hsum_a : ∀ y : ZMod 7,
        (∑ a : ZMod 7,
          (if v.2.2 - a = (w.1 - v.1) * y then (1 : ℝ) else 0) *
          (if w.1 = w.1 ∧ a = w.2.2 then 1 else 0)) =
        if v.2.2 - w.2.2 = (w.1 - v.1) * y then 1 else 0 := by
      intro y; rw [Finset.sum_eq_single w.2.2]; · simp
      · intro a _ ha; simp [ha]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [Finset.sum_congr rfl fun y _ => hsum_a y]
    by_cases hx : v.1 = w.1
    · by_cases ha : v.2.2 = w.2.2
      · simp [hx, ha]
      · have hne : v.2.2 - w.2.2 ≠ 0 := sub_ne_zero.mpr ha
        simp [hx, ha, hne]
    · have hne : w.1 - v.1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
      have : Fact (Nat.Prime 7) := ⟨by decide⟩
      let y0 : ZMod 7 := (w.1 - v.1)⁻¹ * (v.2.2 - w.2.2)
      rw [Finset.sum_eq_single y0]
      · have hy0 : v.2.2 - w.2.2 = (w.1 - v.1) * y0 := by
          dsimp [y0]; rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]
        simp [hx, hy0]
      · intro y _ hy
        have hne_y : v.2.2 - w.2.2 ≠ (w.1 - v.1) * y := by
          intro heq; apply hy; dsimp [y0]; rw [heq, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
        simp [hne_y]
      · intro hm; exact absurd (Finset.mem_univ _) hm
  · intro x _ hx; refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun a _ => ?_; simp [hx]
  · intro hm; exact absurd (Finset.mem_univ _) hm

private lemma GBA7_mul_GB7 : GBA7 * GB7 = (7 : ℝ) • GB7 + J7 - GY7 := by
  ext v w
  simp only [Matrix.mul_apply, GBA7, GB7, J7, GY7, Matrix.of_apply, Matrix.add_apply,
    Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sum_V7]
  have hsum_y : ∀ x : ZMod 7,
      (∑ y : ZMod 7, ∑ a : ZMod 7,
        (if a - v.2.2 = (v.1 - x) * v.2.1 then (1 : ℝ) else 0) *
        (if y = w.2.1 ∧ bob7 (x, y, a) = bob7 w then 1 else 0)) =
      if bob7 v - bob7 w = (w.2.1 - v.2.1) * x then 1 else 0 := by
    intro x
    rw [Finset.sum_eq_single w.2.1]
    · rw [Finset.sum_eq_single (-(x * w.2.1) - bob7 w)]
      · have hb : bob7 (x, w.2.1, -(x * w.2.1) - bob7 w) = bob7 w := by simp [bob7]
        have hiff : (-(x * w.2.1) - bob7 w) - v.2.2 = (v.1 - x) * v.2.1 ↔
            bob7 v - bob7 w = (w.2.1 - v.2.1) * x := by
          simp only [bob7]; constructor <;> intro h <;> linear_combination h
        simp [hb, hiff]
      · intro a _ ha
        have hb : bob7 (x, w.2.1, a) ≠ bob7 w := by
          intro heq; exact ha ((bob7_eq_iff x w.2.1 a (bob7 w)).mp heq)
        simp [hb]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro y _ hy; refine Finset.sum_eq_zero fun a _ => ?_; simp [hy]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  simp only [hsum_y]
  by_cases hy : v.2.1 = w.2.1
  · by_cases hb : bob7 v = bob7 w
    · simp [hy, hb]
    · have hne : bob7 v - bob7 w ≠ 0 := sub_ne_zero.mpr hb
      simp [hy, hb, hne]
  · have hne : w.2.1 - v.2.1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hy)
    have : Fact (Nat.Prime 7) := ⟨by decide⟩
    let x0 : ZMod 7 := (w.2.1 - v.2.1)⁻¹ * (bob7 v - bob7 w)
    rw [Finset.sum_eq_single x0]
    · have hx0 : bob7 v - bob7 w = (w.2.1 - v.2.1) * x0 := by
        dsimp [x0]; rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]
      simp [hy, hx0]
    · intro x _ hx
      have hne_x : bob7 v - bob7 w ≠ (w.2.1 - v.2.1) * x := by
        intro heq; apply hx; dsimp [x0]; rw [heq, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
      simp [hne_x]
    · intro hm; exact absurd (Finset.mem_univ _) hm

-- Projected operators GAp, GBp, R
private noncomputable def GAp7 : Matrix V7 V7 ℝ := GA7 - ((1 : ℝ) / 7) • GX7
private noncomputable def GBp7 : Matrix V7 V7 ℝ := GB7 - ((1 : ℝ) / 7) • GY7
private noncomputable def R7 : Matrix V7 V7 ℝ := GAp7 + GBp7

private lemma GAp7_T : GAp7.transpose = GAp7 := by simp [GAp7, GA7_T, GX7_T]
private lemma GBp7_T : GBp7.transpose = GBp7 := by simp [GBp7, GB7_T, GY7_T]
private lemma R7_T : R7.transpose = R7 := by simp [R7, GAp7_T, GBp7_T]

private lemma GAp7_sq : GAp7 * GAp7 = (7 : ℝ) • GAp7 := by
  simp only [GAp7, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
    GA7_mul_GA7, GA7_mul_GX7, GX7_mul_GA7, GX7_mul_GX7, smul_smul]
  ext v w; simp; ring

private lemma GBp7_sq : GBp7 * GBp7 = (7 : ℝ) • GBp7 := by
  simp only [GBp7, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
    GB7_mul_GB7, GB7_mul_GY7, GY7_mul_GB7, GY7_mul_GY7, smul_smul]
  ext v w; simp; ring

private lemma GAp7_mul_GBp7 : GAp7 * GBp7 = GAB7 - ((1 : ℝ) / 7) • J7 := by
  simp only [GAp7, GBp7, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
    GA7_mul_GB7, GA7_mul_GY7, GX7_mul_GB7, GX7_mul_GY7, smul_smul]
  ext v w; simp

private lemma GBp7_mul_GAp7 : GBp7 * GAp7 = GBA7 - ((1 : ℝ) / 7) • J7 := by
  simp only [GAp7, GBp7, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
    GB7_mul_GA7, GB7_mul_GX7, GY7_mul_GA7, GY7_mul_GX7, smul_smul]
  ext v w; simp

private lemma GAB7_mul_GX7 : GAB7 * GX7 = (7 : ℝ) • J7 := by
  rw [← GA7_mul_GB7, Matrix.mul_assoc, GB7_mul_GX7, GA7_mul_J7]

private lemma GBA7_mul_GY7 : GBA7 * GY7 = (7 : ℝ) • J7 := by
  rw [← GB7_mul_GA7, Matrix.mul_assoc, GA7_mul_GY7, GB7_mul_J7]

private lemma GAp7_GBp7_GAp7 : GAp7 * GBp7 * GAp7 = (7 : ℝ) • GAp7 := by
  rw [GAp7_mul_GBp7]
  simp only [GAp7, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
    GAB7_mul_GA7, GAB7_mul_GX7, J7_mul_GA7, J7_mul_GX7, smul_smul]
  ext v w; simp; ring

private lemma GBp7_GAp7_GBp7 : GBp7 * GAp7 * GBp7 = (7 : ℝ) • GBp7 := by
  rw [GBp7_mul_GAp7]
  simp only [GBp7, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
    GBA7_mul_GB7, GBA7_mul_GY7, J7_mul_GB7, J7_mul_GY7, smul_smul]
  ext v w; simp; ring

private lemma R7_sq : R7 * R7 = (7 : ℝ) • R7 + GAp7 * GBp7 + GBp7 * GAp7 := by
  simp only [R7, Matrix.add_mul, Matrix.mul_add, GAp7_sq, GBp7_sq]
  ext v w; simp; ring

private lemma R7_cube : R7 * R7 * R7 = (14 : ℝ) • (R7 * R7) - (42 : ℝ) • R7 := by
  have h1 : R7 * R7 * R7 = ((7 : ℝ) • R7 + GAp7 * GBp7 + GBp7 * GAp7) * R7 := by rw [R7_sq]
  rw [h1]
  have h2 : (GAp7 * GBp7 + GBp7 * GAp7) * (GAp7 + GBp7) =
      GAp7 * GBp7 * GAp7 + GAp7 * (GBp7 * GBp7) + GBp7 * (GAp7 * GAp7) + GBp7 * GAp7 * GBp7 := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]; abel
  rw [show ((7 : ℝ) • R7 + GAp7 * GBp7 + GBp7 * GAp7) * R7 =
      (7 : ℝ) • (R7 * R7) + (GAp7 * GBp7 + GBp7 * GAp7) * (GAp7 + GBp7) by
    simp only [R7, Matrix.add_mul, Matrix.smul_mul, add_assoc]]
  rw [h2, GAp7_GBp7_GAp7, GBp7_GAp7_GBp7, GAp7_sq, GBp7_sq, Matrix.mul_smul, Matrix.mul_smul]
  have h3 : R7 * R7 = (7 : ℝ) • (GAp7 + GBp7) + GAp7 * GBp7 + GBp7 * GAp7 := by
    simpa [R7] using R7_sq
  rw [h3]
  ext v w; simp [R7]; ring

private lemma GXY7_mul_R7 : GXY7 * R7 = 0 := by
  simp only [R7, GAp7, GBp7, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul,
    GXY7_mul_GA7, GXY7_mul_GX7, GXY7_mul_GB7, GXY7_mul_GY7, smul_smul]
  ext v w; simp

private lemma R7_mul_GXY7 : R7 * GXY7 = 0 := by
  have h := congrArg Matrix.transpose GXY7_mul_R7
  simpa [Matrix.transpose_mul, GXY7_T, R7_T] using h

private lemma J7_mul_R7 : J7 * R7 = 0 := by
  simp only [R7, GAp7, GBp7, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul,
    J7_mul_GA7, J7_mul_GX7, J7_mul_GB7, J7_mul_GY7, smul_smul]
  ext v w; simp; ring

-- Six symmetric orthogonal projectors
private noncomputable def P5 : Matrix V7 V7 ℝ := ((1 : ℝ) / 343) • J7
private noncomputable def P4 : Matrix V7 V7 ℝ := ((1 : ℝ) / 49) • (GX7 + GY7) - ((2 : ℝ) / 343) • J7
private noncomputable def P3 : Matrix V7 V7 ℝ := ((1 : ℝ) / 7) • GXY7 - ((1 : ℝ) / 49) • (GX7 + GY7) + ((1 : ℝ) / 343) • J7
private noncomputable def Pperp : Matrix V7 V7 ℝ := I7 - ((1 : ℝ) / 7) • GXY7
private noncomputable def P0 : Matrix V7 V7 ℝ :=
  (1 / (2 * Real.sqrt 7 * (7 + Real.sqrt 7))) • (R7 * R7 - (7 - Real.sqrt 7) • R7)
private noncomputable def P1 : Matrix V7 V7 ℝ :=
  (1 / (2 * Real.sqrt 7 * (7 - Real.sqrt 7))) • ((7 + Real.sqrt 7) • R7 - R7 * R7)
private noncomputable def P2 : Matrix V7 V7 ℝ := Pperp - P0 - P1

private lemma sqrt7_sq : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
private lemma sqrt7_pos : (0 : ℝ) < Real.sqrt 7 := Real.sqrt_pos.mpr (by norm_num)
private lemma sqrt7_lt_7 : Real.sqrt 7 < 7 := by nlinarith [sqrt7_sq, sqrt7_pos]

private lemma P5_T : P5.transpose = P5 := by simp [P5, J7_T]
private lemma P4_T : P4.transpose = P4 := by simp [P4, GX7_T, GY7_T, J7_T]
private lemma P3_T : P3.transpose = P3 := by simp [P3, GXY7_T, GX7_T, GY7_T, J7_T]
private lemma Pperp_T : Pperp.transpose = Pperp := by simp [Pperp, I7_T, GXY7_T]
private lemma P0_T : P0.transpose = P0 := by simp [P0, Matrix.transpose_mul, R7_T]
private lemma P1_T : P1.transpose = P1 := by simp [P1, Matrix.transpose_mul, R7_T]
private lemma P2_T : P2.transpose = P2 := by simp [P2, Pperp_T, P0_T, P1_T]

private lemma P5_sq : P5 * P5 = P5 := by
  simp only [P5, Matrix.smul_mul, Matrix.mul_smul, J7_mul_J7, smul_smul]
  ext v w; simp

private lemma P4_sq : P4 * P4 = P4 := by
  simp only [P4, Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add,
    Matrix.smul_mul, Matrix.mul_smul, GX7_mul_GX7, GY7_mul_GY7, GX7_mul_GY7, GY7_mul_GX7,
    GX7_mul_J7, J7_mul_GX7, GY7_mul_J7, J7_mul_GY7, J7_mul_J7, smul_smul]
  ext v w; simp; ring

private lemma P3_sq : P3 * P3 = P3 := by
  simp only [P3, Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add,
    Matrix.smul_mul, Matrix.mul_smul, GXY7_mul_GXY7, GXY7_mul_GX7, GX7_mul_GXY7,
    GXY7_mul_GY7, GY7_mul_GXY7, GXY7_mul_J7, J7_mul_GXY7,
    GX7_mul_GX7, GY7_mul_GY7, GX7_mul_GY7, GY7_mul_GX7,
    GX7_mul_J7, J7_mul_GX7, GY7_mul_J7, J7_mul_GY7, J7_mul_J7, smul_smul]
  ext v w; simp; ring

private lemma Pperp_sq : Pperp * Pperp = Pperp := by
  simp only [Pperp, I7, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
    one_mul, mul_one, GXY7_mul_GXY7, smul_smul]
  ext v w; simp

private lemma Pperp_mul_R7 : Pperp * R7 = R7 := by
  simp only [Pperp, I7, Matrix.sub_mul, Matrix.smul_mul, one_mul, GXY7_mul_R7, smul_zero, sub_zero]

private lemma R7_mul_Pperp : R7 * Pperp = R7 := by
  simp only [Pperp, I7, Matrix.mul_sub, Matrix.mul_smul, mul_one, R7_mul_GXY7, smul_zero, sub_zero]

private lemma R7_fourth : R7 * R7 * (R7 * R7) = (154 : ℝ) • (R7 * R7) - (588 : ℝ) • R7 := by
  calc R7 * R7 * (R7 * R7)
      = (R7 * R7 * R7) * R7 := by simp [Matrix.mul_assoc]
    _ = ((14 : ℝ) • (R7 * R7) - (42 : ℝ) • R7) * R7 := by rw [R7_cube]
    _ = (14 : ℝ) • (R7 * R7 * R7) - (42 : ℝ) • (R7 * R7) := by
          simp [Matrix.sub_mul]
    _ = (14 : ℝ) • ((14 : ℝ) • (R7 * R7) - (42 : ℝ) • R7) - (42 : ℝ) • (R7 * R7) := by
          rw [R7_cube]
    _ = (154 : ℝ) • (R7 * R7) - (588 : ℝ) • R7 := by ext v w; simp; ring

private lemma P0_sq : P0 * P0 = P0 := by
  have hs := sqrt7_sq
  have hpos := sqrt7_pos
  have hd : (2 * Real.sqrt 7 * (7 + Real.sqrt 7)) ≠ 0 := by positivity
  simp only [P0, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub, smul_smul]
  rw [R7_fourth, show (R7 * R7) * R7 = R7 * R7 * R7 from rfl,
    show R7 * (R7 * R7) = R7 * R7 * R7 by simp [Matrix.mul_assoc], R7_cube]
  ext v w
  simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  set a := (R7 * R7) v w
  set b := R7 v w
  set r := Real.sqrt 7
  have hr2 : r ^ 2 = 7 := hs
  have hr3 : r ^ 3 = 7 * r := by nlinarith [hr2]
  field_simp [hd]
  ring_nf
  simp only [hr2, hr3]
  ring

private lemma P1_sq : P1 * P1 = P1 := by
  have hs := sqrt7_sq
  have hpos := sqrt7_pos
  have hlt := sqrt7_lt_7
  have hd : (2 * Real.sqrt 7 * (7 - Real.sqrt 7)) ≠ 0 := by
    have : 0 < 7 - Real.sqrt 7 := by linarith
    positivity
  simp only [P1, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub, smul_smul]
  rw [R7_fourth, show (R7 * R7) * R7 = R7 * R7 * R7 from rfl,
    show R7 * (R7 * R7) = R7 * R7 * R7 by simp [Matrix.mul_assoc], R7_cube]
  ext v w
  simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  set a := (R7 * R7) v w
  set b := R7 v w
  set r := Real.sqrt 7
  have hr2 : r ^ 2 = 7 := hs
  have hr3 : r ^ 3 = 7 * r := by nlinarith [hr2]
  field_simp [hd]
  ring_nf
  simp only [hr2, hr3]
  ring

private lemma P0_mul_P1 : P0 * P1 = 0 := by
  have hs := sqrt7_sq
  simp only [P0, P1, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub, smul_smul]
  rw [R7_fourth, show (R7 * R7) * R7 = R7 * R7 * R7 from rfl,
    show R7 * (R7 * R7) = R7 * R7 * R7 by simp [Matrix.mul_assoc], R7_cube]
  ext v w
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.zero_apply, smul_eq_mul]
  have hpos := sqrt7_pos
  have hlt := sqrt7_lt_7
  have hd0 : 2 * Real.sqrt 7 * (7 + Real.sqrt 7) ≠ 0 := by positivity
  have hd1 : 2 * Real.sqrt 7 * (7 - Real.sqrt 7) ≠ 0 := by
    have : 0 < 7 - Real.sqrt 7 := by linarith
    positivity
  set a := (R7 * R7) v w
  set b := R7 v w
  set r := Real.sqrt 7
  have hr2 : r ^ 2 = 7 := hs
  field_simp [hd0, hd1]
  ring_nf
  simp only [hr2]
  ring

private lemma P1_mul_P0 : P1 * P0 = 0 := by
  have h := congrArg Matrix.transpose P0_mul_P1
  simpa [Matrix.transpose_mul, P0_T, P1_T] using h

private lemma Pperp_mul_P0 : Pperp * P0 = P0 := by
  simp only [P0, Matrix.mul_smul, Matrix.mul_sub, ← Matrix.mul_assoc, Pperp_mul_R7]

private lemma P0_mul_Pperp : P0 * Pperp = P0 := by
  have h := congrArg Matrix.transpose Pperp_mul_P0
  simpa [Matrix.transpose_mul, Pperp_T, P0_T] using h

private lemma Pperp_mul_P1 : Pperp * P1 = P1 := by
  simp only [P1, Matrix.mul_smul, Matrix.mul_sub, ← Matrix.mul_assoc, Pperp_mul_R7]

private lemma P1_mul_Pperp : P1 * Pperp = P1 := by
  have h := congrArg Matrix.transpose Pperp_mul_P1
  simpa [Matrix.transpose_mul, Pperp_T, P1_T] using h

private lemma P2_sq : P2 * P2 = P2 := by
  simp only [P2, Matrix.sub_mul, Matrix.mul_sub, Pperp_sq, P0_sq, P1_sq,
    Pperp_mul_P0, P0_mul_Pperp, Pperp_mul_P1, P1_mul_Pperp, P0_mul_P1, P1_mul_P0]
  ext v w; simp

-- PSD helper for symmetric idempotent matrices
private lemma sym_idemp_psd (P : Matrix V7 V7 ℝ) (hT : P.transpose = P) (hsq : P * P = P) (x : V7 → ℝ) :
    0 ≤ ∑ v : V7, ∑ w : V7, x v * P v w * x w := by
  have h1 : (∑ v : V7, ∑ w : V7, x v * P v w * x w) =
      ∑ u : V7, (∑ v : V7, P u v * x v) ^ 2 := by
    have hsq_e : ∀ v w : V7, P v w = ∑ u : V7, P u v * P u w := by
      intro v w
      have h := congrFun (congrFun hsq v) w
      rw [Matrix.mul_apply] at h
      rw [← h]
      refine Finset.sum_congr rfl fun u _ => ?_
      have hvu : P v u = P u v := by simpa [Matrix.transpose_apply] using congrFun (congrFun hT u) v
      rw [hvu]
    calc (∑ v : V7, ∑ w : V7, x v * P v w * x w)
        = ∑ v : V7, ∑ w : V7, ∑ u : V7, (P u v * x v) * (P u w * x w) := by
            refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => ?_
            rw [hsq_e v w, Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun u _ => by ring
      _ = ∑ v : V7, ∑ u : V7, ∑ w : V7, (P u v * x v) * (P u w * x w) := by
            refine Finset.sum_congr rfl fun v _ => Finset.sum_comm
      _ = ∑ u : V7, ∑ v : V7, ∑ w : V7, (P u v * x v) * (P u w * x w) := Finset.sum_comm
      _ = ∑ u : V7, (∑ v : V7, P u v * x v) ^ 2 := by
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [sq, Finset.sum_mul]
            refine Finset.sum_congr rfl fun v _ => by rw [Finset.mul_sum]
  rw [h1]
  exact Finset.sum_nonneg fun u _ => sq_nonneg _

-- Dual trace helper: Tr(P * M') >= 0 for symmetric idempotent P and PSD M'
private lemma sym_idemp_trace_psd (P : Matrix V7 V7 ℝ) (hT : P.transpose = P) (hsq : P * P = P)
    (M' : V7 → V7 → ℝ) (hpsd : ∀ x : V7 → ℝ, 0 ≤ ∑ v : V7, ∑ w : V7, x v * M' v w * x w) :
    0 ≤ ∑ v : V7, ∑ w : V7, P v w * M' v w := by
  have h1 : (∑ v : V7, ∑ w : V7, P v w * M' v w) =
      ∑ u : V7, ∑ v : V7, ∑ w : V7, P u v * M' v w * P u w := by
    have hsq_e : ∀ v w : V7, P v w = ∑ u : V7, P u v * P u w := by
      intro v w
      have h := congrFun (congrFun hsq v) w
      rw [Matrix.mul_apply] at h
      rw [← h]
      refine Finset.sum_congr rfl fun u _ => ?_
      have hvu : P v u = P u v := by simpa [Matrix.transpose_apply] using congrFun (congrFun hT u) v
      rw [hvu]
    calc (∑ v : V7, ∑ w : V7, P v w * M' v w)
        = ∑ v : V7, ∑ w : V7, ∑ u : V7, P u v * M' v w * P u w := by
            refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => ?_
            rw [hsq_e v w, Finset.sum_mul]
            refine Finset.sum_congr rfl fun u _ => by ring
      _ = ∑ v : V7, ∑ u : V7, ∑ w : V7, P u v * M' v w * P u w := by
            refine Finset.sum_congr rfl fun v _ => Finset.sum_comm
      _ = ∑ u : V7, ∑ v : V7, ∑ w : V7, P u v * M' v w * P u w := Finset.sum_comm
  rw [h1]
  exact Finset.sum_nonneg fun u _ => hpsd (fun v => P u v)

-- Primal matrix M
private noncomputable def T7 : ℝ := (7 : ℝ) * (7 + Real.sqrt 7) / 2
private noncomputable def e3_7 : ℝ := (7 : ℝ) * (7 - Real.sqrt 7) / 72
private noncomputable def M7 : Matrix V7 V7 ℝ :=
  ((1 : ℝ) / 343) • (T7 • P5 + e3_7 • P3 + (7 : ℝ) • P0)

private lemma M7_sym (v w : V7) : M7 v w = M7 w v := by
  have hT : M7.transpose = M7 := by simp [M7, P5_T, P3_T, P0_T]
  simpa [Matrix.transpose_apply] using congrFun (congrFun hT w) v

private lemma M7_psd (x : V7 → ℝ) : 0 ≤ ∑ v : V7, ∑ w : V7, x v * M7 v w * x w := by
  have h5 := sym_idemp_psd P5 P5_T P5_sq x
  have h3 := sym_idemp_psd P3 P3_T P3_sq x
  have h0 := sym_idemp_psd P0 P0_T P0_sq x
  have hTpos : 0 ≤ T7 := by unfold T7; have := sqrt7_pos; linarith
  have he3pos : 0 ≤ e3_7 := by unfold e3_7; have := sqrt7_lt_7; linarith
  have hsplit : (∑ v : V7, ∑ w : V7, x v * M7 v w * x w) =
      (1 / 343 : ℝ) * (T7 * (∑ v : V7, ∑ w : V7, x v * P5 v w * x w) +
        e3_7 * (∑ v : V7, ∑ w : V7, x v * P3 v w * x w) +
        7 * (∑ v : V7, ∑ w : V7, x v * P0 v w * x w)) := by
    simp only [M7, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => by ring
  rw [hsplit]
  positivity

private lemma M7_diag (v : V7) : M7 v v = 1 / 343 := by
  have hs := sqrt7_sq
  have hpos := sqrt7_pos
  have hd : 2 * Real.sqrt 7 * (7 + Real.sqrt 7) ≠ 0 := by positivity
  have hR : R7 v v = 12 / 7 := by
    simp [R7, GAp7, GBp7, GA7, GB7, GX7, GY7]; ring
  have hR2 : (R7 * R7) v v = 96 / 7 := by
    rw [R7_sq, GAp7_mul_GBp7, GBp7_mul_GAp7]
    simp [R7, GAp7, GBp7, GA7, GB7, GX7, GY7, GAB7, GBA7, J7]; ring
  have hP0 : P0 v v = 6 / 49 := by
    simp only [P0, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, hR, hR2]
    field_simp [hd]
    nlinarith [hs]
  have hP3 : P3 v v = 36 / 343 := by
    simp [P3, GXY7, GX7, GY7, J7]; ring
  have hP5 : P5 v v = 1 / 343 := by
    simp [P5, J7]
  simp only [M7, T7, e3_7, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, hP0, hP3, hP5]
  ring

private lemma M7_trace : (∑ v : V7, M7 v v) = 1 := by
  simp [M7_diag]

private lemma M7_sum : (∑ v : V7, ∑ w : V7, M7 v w) = T7 := by
  have hrow5 : ∀ v : V7, (∑ w : V7, P5 v w) = 1 := by
    intro v; simp [P5, J7]
  have hrow3 : ∀ v : V7, (∑ w : V7, P3 v w) = 0 := by
    intro v
    have h := congrFun (congrFun (show P3 * J7 = 0 by
      simp only [P3, Matrix.add_mul, Matrix.sub_mul, Matrix.smul_mul,
        GXY7_mul_J7, GX7_mul_J7, GY7_mul_J7, J7_mul_J7, smul_smul]
      ext a b; simp) v) v
    simpa [Matrix.mul_apply, J7] using h
  have hrow0 : ∀ v : V7, (∑ w : V7, P0 v w) = 0 := by
    intro v
    have hR0 : R7 * J7 = 0 := by
      have h := congrArg Matrix.transpose J7_mul_R7
      simpa [Matrix.transpose_mul, J7_T, R7_T] using h
    have hP0J : P0 * J7 = 0 := by
      simp only [P0, Matrix.smul_mul, Matrix.sub_mul, Matrix.mul_assoc, hR0, Matrix.mul_zero,
        smul_zero, sub_self]
    have h := congrFun (congrFun hP0J v) v
    simpa [Matrix.mul_apply, J7] using h
  have hrowM : ∀ v : V7, (∑ w : V7, M7 v w) = T7 / 343 := by
    intro v
    simp only [M7, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
      ← Finset.mul_sum, Finset.sum_add_distrib, hrow5, hrow3, hrow0]
    ring
  simp [hrowM]; ring

private lemma M7_adj_zero (v w : V7) (hadj : adj7 v w) : M7 v w = 0 := by
  have hs := sqrt7_sq
  have hpos := sqrt7_pos
  have hd : 2 * Real.sqrt 7 * (7 + Real.sqrt 7) ≠ 0 := by positivity
  simp only [M7, T7, e3_7, P5, P3, P0, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply,
    smul_eq_mul]
  rw [R7_sq, GAp7_mul_GBp7, GBp7_mul_GAp7]
  simp only [R7, GAp7, GBp7, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  rcases hadj with ⟨hx, ha⟩ | ⟨hy, hb⟩
  · have hGA : GA7 v w = 0 := by simp [GA7, ha]
    have hGX : GX7 v w = 1 := by simp [GX7, hx]
    have hGAB : GAB7 v w = 0 := by
      have hne : v.2.2 - w.2.2 ≠ (w.1 - v.1) * w.2.1 := by
        rw [hx, sub_self, zero_mul]; exact sub_ne_zero.mpr ha
      simp [GAB7, hne]
    have hGBA : GBA7 v w = 0 := by
      have hne : w.2.2 - v.2.2 ≠ (v.1 - w.1) * v.2.1 := by
        rw [hx, sub_self, zero_mul]; exact sub_ne_zero.mpr (Ne.symm ha)
      simp [GBA7, hne]
    by_cases hy : v.2.1 = w.2.1
    · have hb : bob7 v ≠ bob7 w := by
        intro h; apply ha; simp only [bob7, hx, hy] at h; linear_combination -h
      have hGB : GB7 v w = 0 := by simp [GB7, hb]
      have hGXY : GXY7 v w = 1 := by simp [GXY7, hx, hy]
      have hGY : GY7 v w = 1 := by simp [GY7, hy]
      have hJ : J7 v w = 1 := by simp [J7]
      rw [hGA, hGX, hGAB, hGBA, hGB, hGXY, hGY, hJ]
      field_simp [hd]; nlinarith [hs]
    · have hGB : GB7 v w = 0 := by simp [GB7, hy]
      have hGXY : GXY7 v w = 0 := by simp [GXY7, hy]
      have hGY : GY7 v w = 0 := by simp [GY7, hy]
      have hJ : J7 v w = 1 := by simp [J7]
      rw [hGA, hGX, hGAB, hGBA, hGB, hGXY, hGY, hJ]
      field_simp [hd]; nlinarith [hs]
  · have hGB : GB7 v w = 0 := by simp [GB7, hb]
    have hGY : GY7 v w = 1 := by simp [GY7, hy]
    have hGAB : GAB7 v w = 0 := by
      have hne : v.2.2 - w.2.2 ≠ (w.1 - v.1) * w.2.1 := by
        intro h; apply hb; simp only [bob7, hy] at h ⊢; linear_combination -h
      simp [GAB7, hne]
    have hGBA : GBA7 v w = 0 := by
      have hne : w.2.2 - v.2.2 ≠ (v.1 - w.1) * v.2.1 := by
        intro h; apply hb; simp only [bob7, hy] at h ⊢; linear_combination h
      simp [GBA7, hne]
    by_cases hx : v.1 = w.1
    · have ha : v.2.2 ≠ w.2.2 := by
        intro h; apply hb; simp [bob7, hx, hy, h]
      have hGA : GA7 v w = 0 := by simp [GA7, ha]
      have hGXY : GXY7 v w = 1 := by simp [GXY7, hx, hy]
      have hGX : GX7 v w = 1 := by simp [GX7, hx]
      have hJ : J7 v w = 1 := by simp [J7]
      rw [hGA, hGX, hGAB, hGBA, hGB, hGXY, hGY, hJ]
      field_simp [hd]; nlinarith [hs]
    · have hGA : GA7 v w = 0 := by simp [GA7, hx]
      have hGXY : GXY7 v w = 0 := by simp [GXY7, hx]
      have hGX : GX7 v w = 0 := by simp [GX7, hx]
      have hJ : J7 v w = 1 := by simp [J7]
      rw [hGA, hGX, hGAB, hGBA, hGB, hGXY, hGY, hJ]
      field_simp [hd]; nlinarith [hs]

-- Dual certificate Z
private noncomputable def Z7 : Matrix V7 V7 ℝ :=
  T7 • I7 +
  (7 * (7 - Real.sqrt 7) / 12) • (GXY7 - I7) +
  ((49 : ℝ) / 12) • ((GX7 - GXY7 - (GA7 - I7)) + (GY7 - GXY7 - (GB7 - I7))) -
  J7

private lemma Z7_decomp :
    Z7 = (49 * Real.sqrt 7 / 6) • P1 +
      (49 * (7 + Real.sqrt 7) / 12) • P2 +
      ((343 : ℝ) / 2) • P4 := by
  have hs := sqrt7_sq
  have hpos := sqrt7_pos
  have hlt := sqrt7_lt_7
  have hd0 : 2 * Real.sqrt 7 * (7 + Real.sqrt 7) ≠ 0 := by positivity
  have hd1 : 2 * Real.sqrt 7 * (7 - Real.sqrt 7) ≠ 0 := by
    have : 0 < 7 - Real.sqrt 7 := by linarith
    positivity
  ext v w
  simp only [Z7, T7, P2, Pperp, P0, P1, P4, R7, GAp7, GBp7,
    Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  field_simp [hd0, hd1]
  nlinarith [hs]

private lemma Z7_diag (v : V7) : Z7 v v = T7 - 1 := by
  simp [Z7, I7, GXY7, GX7, GY7, GA7, GB7, J7]

private lemma Z7_nonadj (v w : V7) (hne : v ≠ w) (hnadj : ¬ adj7 v w) : Z7 v w = -1 := by
  have hI : I7 v w = 0 := by simp [I7, hne]
  have hGXY : GXY7 v w = 0 := by
    by_cases h : v.1 = w.1 ∧ v.2.1 = w.2.1
    · exfalso
      have ha : v.2.2 = w.2.2 := by
        by_contra hne_a
        exact hnadj (Or.inl ⟨h.1, hne_a⟩)
      apply hne
      rcases v with ⟨vx, vy, va⟩; rcases w with ⟨wx, wy, wa⟩
      simp only at h ha
      rw [h.1, h.2, ha]
    · simp [GXY7, h]
  have hA : GX7 v w = GA7 v w := by
    by_cases hx : v.1 = w.1
    · have ha : v.2.2 = w.2.2 := by
        by_contra hne_a; exact hnadj (Or.inl ⟨hx, hne_a⟩)
      simp [GX7, GA7, hx, ha]
    · simp [GX7, GA7, hx]
  have hB : GY7 v w = GB7 v w := by
    by_cases hy : v.2.1 = w.2.1
    · have hb : bob7 v = bob7 w := by
        by_contra hne_b; exact hnadj (Or.inr ⟨hy, hne_b⟩)
      simp [GY7, GB7, hy, hb]
    · simp [GY7, GB7, hy]
  have hJ : J7 v w = 1 := by simp [J7]
  simp only [Z7, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    hI, hGXY, hA, hB, hJ]
  ring

theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  intro V bobOutcome adjacent sumVertices
  constructor
  · exact ⟨fun v w => M7 v w, M7_sym, M7_psd, M7_trace, M7_adj_zero, M7_sum.symm⟩
  · rintro t ⟨M', _, hpsd, htr, hadj, ht⟩
    have hZ_ge : 0 ≤ ∑ v : V7, ∑ w : V7, Z7 v w * M' v w := by
      have h1 := sym_idemp_trace_psd P1 P1_T P1_sq M' hpsd
      have h2 := sym_idemp_trace_psd P2 P2_T P2_sq M' hpsd
      have h4 := sym_idemp_trace_psd P4 P4_T P4_sq M' hpsd
      have hpos := sqrt7_pos
      have hsplit : (∑ v : V7, ∑ w : V7, Z7 v w * M' v w) =
          (49 * Real.sqrt 7 / 6) * (∑ v : V7, ∑ w : V7, P1 v w * M' v w) +
          (49 * (7 + Real.sqrt 7) / 12) * (∑ v : V7, ∑ w : V7, P2 v w * M' v w) +
          (343 / 2 : ℝ) * (∑ v : V7, ∑ w : V7, P4 v w * M' v w) := by
        rw [Z7_decomp]
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
          Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => by ring
      rw [hsplit]
      positivity
    have hZ_eq : (∑ v : V7, ∑ w : V7, Z7 v w * M' v w) = T7 - t := by
      have hpt : ∀ v w : V7, Z7 v w * M' v w = (if v = w then T7 * M' v v else 0) - M' v w := by
        intro v w
        by_cases hvw : v = w
        · subst hvw; rw [Z7_diag]; simp; ring
        · by_cases ha : adj7 v w
          · have hm : M' v w = 0 := hadj v w ha
            simp [hvw, hm]
          · rw [Z7_nonadj v w hvw ha]; simp [hvw]
      simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_ite_eq]
      simp only [Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum]
      change T7 * sumVertices (fun v => M' v v) - sumVertices (fun v => sumVertices (fun w => M' v w)) = T7 - t
      rw [htr, ← ht]
      ring
    change t ≤ T7
    linarith

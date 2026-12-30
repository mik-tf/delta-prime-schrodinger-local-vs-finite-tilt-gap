import Mathlib

namespace DeltaPrimeGap

def outwardStep (E s : ℚ) (n : ℕ) (st : ℚ × ℚ × ℚ × ℚ × ℚ) : ℚ × ℚ × ℚ × ℚ × ℚ :=
  let (am3, am2, am1, sumA, sumC) := st
  let an := ((s - E) * am2 - s * am3) / ((n * (n - 1) : ℕ) : ℚ)
  (am2, am1, an, sumA + an, sumC + (n : ℚ) * an)

private def outwardLoop (E s : ℚ) : ℕ → ℕ → ℚ × ℚ × ℚ × ℚ × ℚ → ℚ × ℚ × ℚ × ℚ × ℚ
  | 0, _, st => st
  | k + 1, n, st => outwardLoop E s k (n + 1) (outwardStep E s n st)

private theorem outwardLoop_eq_natRec (E s : ℚ) (k n : ℕ) (st : ℚ × ℚ × ℚ × ℚ × ℚ) :
    Nat.rec (motive := fun _ => ℕ → ℚ × ℚ × ℚ × ℚ × ℚ → ℚ × ℚ × ℚ × ℚ × ℚ)
      (fun _ x => x) (fun _ ih m x => ih (m + 1) (outwardStep E s m x)) k n st =
    outwardLoop E s k n st := by
  induction k generalizing n st with
  | zero => rfl
  | succ k ih => exact ih (n + 1) (outwardStep E s n st)

def outward81 (E s : ℚ) : ℚ × ℚ × ℚ × ℚ × ℚ :=
  Nat.rec (motive := fun _ => ℕ → ℚ × ℚ × ℚ × ℚ × ℚ → ℚ × ℚ × ℚ × ℚ × ℚ)
    (fun _ st => st)
    (fun _ ih n st => ih (n + 1) (outwardStep E s n st))
    80 2 (0, 0, 1, 1, 1)

def tailMax81 (E s : ℚ) : ℚ :=
  let st := outward81 E s
  max |st.1| (max |st.2.1| |st.2.2.1|)

def tailErrA (E s : ℚ) : ℚ := 3 * tailMax81 E s / 79

def tailErrC (E s : ℚ) : ℚ := 4 * tailMax81 E s

def evalF81 (E s beta : ℚ) : ℚ :=
  let p := outward81 E s
  let m := outward81 E (-s)
  p.2.2.2.2 * m.2.2.2.2 + (p.2.2.2.2 * m.2.2.2.1 + m.2.2.2.2 * p.2.2.2.1) / beta

def fTailMargin (E s beta : ℚ) : ℚ :=
  let p := outward81 E s
  let m := outward81 E (-s)
  let eAp := tailErrA E s
  let eCp := tailErrC E s
  let eAm := tailErrA E (-s)
  let eCm := tailErrC E (-s)
  (|p.2.2.2.2| + eCp) * eCm + |m.2.2.2.2| * eCp +
    ((|p.2.2.2.2| + eCp) * eAm + |m.2.2.2.1| * eCp +
     (|m.2.2.2.2| + eCm) * eAp + |p.2.2.2.1| * eCm) / |beta|

theorem trace_matrix_pos (A B C D r x y : ℝ)
    (hA : 0 < A) (hB : 0 < B) (hp : 0 < C / A + r)
    (hF : 0 < C * D + r * (C * B + D * A)) (hxy : (x, y) ≠ (0, 0)) :
    0 < (C / A + r) * x ^ 2 - 2 * r * x * y + (D / B + r) * y ^ 2 := by
  have hAB : 0 < A * B := mul_pos hA hB
  have hid : (C / A + r) * ((C / A + r) * x ^ 2 - 2 * r * x * y + (D / B + r) * y ^ 2) =
      ((C / A + r) * x - r * y) ^ 2 + ((C * D + r * (C * B + D * A)) / (A * B)) * y ^ 2 := by
    field_simp [hA.ne', hB.ne']
    ring
  have hpos_prod : 0 < (C / A + r) * ((C / A + r) * x ^ 2 - 2 * r * x * y + (D / B + r) * y ^ 2) := by
    rw [hid]
    by_cases hy : y = 0
    · have hx : x ≠ 0 := fun hx0 => hxy (Prod.ext hx0 hy)
      have hx2 : 0 < ((C / A + r) * x - r * y) ^ 2 := by
        rw [hy, mul_zero, sub_zero]
        exact sq_pos_of_ne_zero (mul_ne_zero hp.ne' hx)
      have hterm2 : 0 ≤ ((C * D + r * (C * B + D * A)) / (A * B)) * y ^ 2 := by
        rw [hy]; simp
      linarith
    · have h1 : 0 ≤ ((C / A + r) * x - r * y) ^ 2 := sq_nonneg _
      have h2 : 0 < ((C * D + r * (C * B + D * A)) / (A * B)) * y ^ 2 :=
        mul_pos (div_pos hF hAB) (sq_pos_of_ne_zero hy)
      linarith
  exact pos_of_mul_pos_right hpos_prod hp.le

theorem trace_matrix_neg_dir (A B C D r : ℝ)
    (hA : 0 < A) (hB : 0 < B) (hp : 0 < C / A + r)
    (hF : C * D + r * (C * B + D * A) < 0) :
    let p := C / A + r
    (C / A + r) * r ^ 2 - 2 * r * r * p + (D / B + r) * p ^ 2 < 0 := by
  intro p
  have hAB : 0 < A * B := mul_pos hA hB
  have hid : p * ((C / A + r) * r ^ 2 - 2 * r * r * p + (D / B + r) * p ^ 2) =
      ((C * D + r * (C * B + D * A)) / (A * B)) * p ^ 2 := by
    dsimp [p]
    field_simp [hA.ne', hB.ne']
    ring
  have hneg : p * ((C / A + r) * r ^ 2 - 2 * r * r * p + (D / B + r) * p ^ 2) < 0 := by
    rw [hid]
    exact mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos hF hAB) (sq_pos_of_pos hp)
  nlinarith

theorem even_convex_half_nondec (V : ℝ → ℝ)
    (heven : ∀ x, V (-x) = V x)
    (hconv : ConvexOn ℝ (Set.Icc (-1 : ℝ) 1) V)
    {x₁ x₂ : ℝ} (hx₁0 : 0 ≤ x₁) (hx₁₂ : x₁ ≤ x₂) (hx₂1 : x₂ ≤ 1) :
    V x₁ ≤ V x₂ := by
  have hx₂0 : 0 ≤ x₂ := hx₁0.trans hx₁₂
  by_cases h0 : x₂ = 0
  · have hx₁eq : x₁ = 0 := le_antisymm (hx₁₂.trans h0.le) hx₁0
    rw [hx₁eq, h0]
  · have hx₂pos : 0 < x₂ := lt_of_le_of_ne hx₂0 (Ne.symm h0)
    have hV0 : V 0 ≤ V x₂ := by
      have hx2_mem : x₂ ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith, hx₂1⟩
      have hmx2_mem : -x₂ ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
      have hmid := hconv.2 hx2_mem hmx2_mem (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      have hzero : (1 / 2 : ℝ) • x₂ + (1 / 2 : ℝ) • (-x₂) = 0 := by ring
      rw [hzero, smul_eq_mul, smul_eq_mul, heven x₂] at hmid
      linarith
    have h0_mem : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hx2_mem : x₂ ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith, hx₂1⟩
    let t : ℝ := x₁ / x₂
    have ht0 : 0 ≤ t := div_nonneg hx₁0 hx₂pos.le
    have ht1 : t ≤ 1 := (div_le_one hx₂pos).mpr hx₁₂
    have hcomb := hconv.2 h0_mem hx2_mem (sub_nonneg.mpr ht1) ht0 (by ring)
    rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul] at hcomb
    have hx1_eq : (1 - t) * (0 : ℝ) + t * x₂ = x₁ := by
      dsimp [t]; field_simp [hx₂pos.ne']; ring
    rw [hx1_eq] at hcomb
    nlinarith

theorem jet_curvature_cmp (ne_lo de_lo de_hi no_hi do_lo do_hi : ℚ)
    (hde : 0 < de_lo) (hde_le : de_lo ≤ de_hi)
    (hdo : 0 < do_lo) (_hdo_le : do_lo ≤ do_hi)
    (h_cross : no_hi * de_hi < ne_lo * do_lo) :
    no_hi / do_lo < ne_lo / de_hi := by
  have hde_hi : 0 < de_hi := lt_of_lt_of_le hde hde_le
  exact (div_lt_div_iff₀ hdo hde_hi).mpr h_cross

theorem evalF_tail_perturbation (Ap Cp Am Cm Ap' Cp' Am' Cm' eAp eCp eAm eCm beta : ℝ)
    (hb : beta ≠ 0)
    (hAp : |Ap' - Ap| ≤ eAp) (hCp : |Cp' - Cp| ≤ eCp)
    (hAm : |Am' - Am| ≤ eAm) (hCm : |Cm' - Cm| ≤ eCm) :
    |(Cp' * Cm' + (Cp' * Am' + Cm' * Ap') / beta) -
      (Cp * Cm + (Cp * Am + Cm * Ap) / beta)| ≤
      (|Cp| + eCp) * eCm + |Cm| * eCp +
        ((|Cp| + eCp) * eAm + |Am| * eCp + (|Cm| + eCm) * eAp + |Ap| * eCm) / |beta| := by
  have hCp'_abs : |Cp'| ≤ |Cp| + eCp := by
    calc |Cp'| = |Cp + (Cp' - Cp)| := by ring_nf
      _ ≤ |Cp| + |Cp' - Cp| := abs_add_le _ _
      _ ≤ |Cp| + eCp := add_le_add le_rfl hCp
  have hCm'_abs : |Cm'| ≤ |Cm| + eCm := by
    calc |Cm'| = |Cm + (Cm' - Cm)| := by ring_nf
      _ ≤ |Cm| + |Cm' - Cm| := abs_add_le _ _
      _ ≤ |Cm| + eCm := add_le_add le_rfl hCm
  have prod_bd : ∀ a b a' b' ea eb : ℝ, |a' - a| ≤ ea → |b' - b| ≤ eb → |a'| ≤ |a| + ea →
      |a' * b' - a * b| ≤ (|a| + ea) * eb + |b| * ea := by
    intro a b a' b' ea eb ha hb' ha'
    have hid : a' * b' - a * b = a' * (b' - b) + (a' - a) * b := by ring
    rw [hid]
    calc |a' * (b' - b) + (a' - a) * b|
        ≤ |a' * (b' - b)| + |(a' - a) * b| := abs_add_le _ _
      _ = |a'| * |b' - b| + |a' - a| * |b| := by rw [abs_mul, abs_mul]
      _ ≤ (|a| + ea) * eb + ea * |b| :=
          add_le_add (mul_le_mul ha' hb' (abs_nonneg _) (le_trans (abs_nonneg _) ha'))
                     (mul_le_mul_of_nonneg_right ha (abs_nonneg _))
      _ = (|a| + ea) * eb + |b| * ea := by ring
  have hCC := prod_bd Cp Cm Cp' Cm' eCp eCm hCp hCm hCp'_abs
  have hCA := prod_bd Cp Am Cp' Am' eCp eAm hCp hAm hCp'_abs
  have hCA2 := prod_bd Cm Ap Cm' Ap' eCm eAp hCm hAp hCm'_abs
  have hid_all : (Cp' * Cm' + (Cp' * Am' + Cm' * Ap') / beta) -
      (Cp * Cm + (Cp * Am + Cm * Ap) / beta) =
      (Cp' * Cm' - Cp * Cm) + ((Cp' * Am' - Cp * Am) + (Cm' * Ap' - Cm * Ap)) / beta := by
    field_simp [hb]; ring
  rw [hid_all]
  have hdiv : |((Cp' * Am' - Cp * Am) + (Cm' * Ap' - Cm * Ap)) / beta| ≤
      ((|Cp| + eCp) * eAm + |Am| * eCp + (|Cm| + eCm) * eAp + |Ap| * eCm) / |beta| := by
    rw [abs_div]
    apply div_le_div_of_nonneg_right _ (abs_nonneg _)
    calc |(Cp' * Am' - Cp * Am) + (Cm' * Ap' - Cm * Ap)|
        ≤ |Cp' * Am' - Cp * Am| + |Cm' * Ap' - Cm * Ap| := abs_add_le _ _
      _ ≤ ((|Cp| + eCp) * eAm + |Am| * eCp) + ((|Cm| + eCm) * eAp + |Ap| * eCm) :=
          add_le_add hCA hCA2
      _ = (|Cp| + eCp) * eAm + |Am| * eCp + (|Cm| + eCm) * eAp + |Ap| * eCm := by ring
  calc |(Cp' * Cm' - Cp * Cm) + ((Cp' * Am' - Cp * Am) + (Cm' * Ap' - Cm * Ap)) / beta|
      ≤ |Cp' * Cm' - Cp * Cm| + |((Cp' * Am' - Cp * Am) + (Cm' * Ap' - Cm * Ap)) / beta| :=
        abs_add_le _ _
    _ ≤ ((|Cp| + eCp) * eCm + |Cm| * eCp) +
        ((|Cp| + eCp) * eAm + |Am| * eCp + (|Cm| + eCm) * eAp + |Ap| * eCm) / |beta| :=
        add_le_add hCC hdiv
    _ = _ := by ring

-- =========================================================================
-- Integer-interval certified reflection of the degree-81 rational recurrence
-- =========================================================================

private def S_scale : ℤ := 10 ^ 42

private theorem S_scale_pos : (0 : ℤ) < S_scale := by norm_num [S_scale]

private structure Iv where
  lo : ℤ
  hi : ℤ
  deriving DecidableEq

private def ivMem (x : ℚ) (v : Iv) : Prop :=
  (v.lo : ℚ) ≤ (S_scale : ℚ) * x ∧ (S_scale : ℚ) * x ≤ (v.hi : ℚ)

private def ivExact (k : ℤ) : Iv := ⟨S_scale * k, S_scale * k⟩

private theorem ivExact_mem (k : ℤ) : ivMem (k : ℚ) (ivExact k) := by
  constructor <;> dsimp [ivExact] <;> push_cast <;> exact le_rfl

private def ivAdd (a b : Iv) : Iv := ⟨a.lo + b.lo, a.hi + b.hi⟩

private theorem ivAdd_mem {x y : ℚ} {a b : Iv} (hx : ivMem x a) (hy : ivMem y b) :
    ivMem (x + y) (ivAdd a b) := by
  constructor <;> dsimp [ivAdd] <;> push_cast <;> linarith [hx.1, hx.2, hy.1, hy.2]

private def ivSub (a b : Iv) : Iv := ⟨a.lo - b.hi, a.hi - b.lo⟩

private theorem ivSub_mem {x y : ℚ} {a b : Iv} (hx : ivMem x a) (hy : ivMem y b) :
    ivMem (x - y) (ivSub a b) := by
  constructor <;> dsimp [ivSub] <;> push_cast <;> linarith [hx.1, hx.2, hy.1, hy.2]

private def ivAbs (a : Iv) : Iv :=
  ⟨max 0 (max (-a.hi) a.lo), max (-a.lo) a.hi⟩

private theorem ivAbs_mem {x : ℚ} {a : Iv} (hx : ivMem x a) : ivMem |x| (ivAbs a) := by
  have hS : (0 : ℚ) ≤ (S_scale : ℚ) := by norm_num [S_scale]
  have hSx : (S_scale : ℚ) * |x| = |(S_scale : ℚ) * x| := by
    rw [abs_mul, abs_of_nonneg hS]
  dsimp [ivMem, ivAbs]
  rw [hSx]
  push_cast
  constructor
  · apply max_le (abs_nonneg _)
    apply max_le
    · exact le_trans (neg_le_neg hx.2) (neg_le_abs _)
    · exact le_trans hx.1 (le_abs_self _)
  · refine abs_le.mpr ⟨?_, le_trans hx.2 (le_max_right _ _)⟩
    have hneg : -max (-(a.lo : ℚ)) (a.hi : ℚ) ≤ -(-(a.lo : ℚ)) :=
      neg_le_neg (le_max_left (-(a.lo : ℚ)) (a.hi : ℚ))
    linarith [hx.1, hneg]

private def ivMax (a b : Iv) : Iv := ⟨max a.lo b.lo, max a.hi b.hi⟩

private theorem ivMax_mem {x y : ℚ} {a b : Iv} (hx : ivMem x a) (hy : ivMem y b) :
    ivMem (max x y) (ivMax a b) := by
  have hS : (0 : ℚ) ≤ (S_scale : ℚ) := by norm_num [S_scale]
  constructor <;> dsimp [ivMax] <;> push_cast
  · rw [mul_max_of_nonneg _ _ hS]
    exact max_le_max hx.1 hy.1
  · rw [mul_max_of_nonneg _ _ hS]
    exact max_le_max hx.2 hy.2

private def ivMulRat (p q : ℤ) (a : Iv) : Iv :=
  if 0 ≤ p then
    ⟨(p * a.lo) / q, -((-(p * a.hi)) / q)⟩
  else
    ⟨(p * a.hi) / q, -((-(p * a.lo)) / q)⟩

private theorem ivMulRat_mem (p q : ℤ) (hq : 0 < q) {x : ℚ} {a : Iv} (hx : ivMem x a) :
    ivMem (((p : ℚ) / (q : ℚ)) * x) (ivMulRat p q a) := by
  have hq_q : (0 : ℚ) < (q : ℚ) := Int.cast_pos.mpr hq
  have hmul : (S_scale : ℚ) * (((p : ℚ) / (q : ℚ)) * x) =
      ((p : ℚ) * ((S_scale : ℚ) * x)) / (q : ℚ) := by ring
  dsimp [ivMem]
  rw [hmul]
  by_cases hp : 0 ≤ p
  · have hp_q : (0 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp
    have hlo_z : (p * a.lo) / q * q ≤ p * a.lo := Int.ediv_mul_le _ hq.ne'
    have hhi_z : p * a.hi ≤ -((-(p * a.hi)) / q) * q := by
      have h := Int.ediv_mul_le (-(p * a.hi)) hq.ne'
      linarith
    have hlo_q : (((p * a.lo) / q : ℤ) : ℚ) * (q : ℚ) ≤ (p : ℚ) * (a.lo : ℚ) := by
      exact_mod_cast hlo_z
    have hhi_q : (p : ℚ) * (a.hi : ℚ) ≤ ((-((-(p * a.hi)) / q) : ℤ) : ℚ) * (q : ℚ) := by
      exact_mod_cast hhi_z
    constructor <;> dsimp [ivMulRat] <;> simp only [hp, ↓reduceIte]
    · exact (le_div_iff₀ hq_q).mpr (le_trans hlo_q (mul_le_mul_of_nonneg_left hx.1 hp_q))
    · exact (div_le_iff₀ hq_q).mpr (le_trans (mul_le_mul_of_nonneg_left hx.2 hp_q) hhi_q)
  · have hp_neg : p ≤ 0 := le_of_not_ge hp
    have hp_q : (p : ℚ) ≤ 0 := by exact_mod_cast hp_neg
    have hlo_z : (p * a.hi) / q * q ≤ p * a.hi := Int.ediv_mul_le _ hq.ne'
    have hhi_z : p * a.lo ≤ -((-(p * a.lo)) / q) * q := by
      have h := Int.ediv_mul_le (-(p * a.lo)) hq.ne'
      linarith
    have hlo_q : (((p * a.hi) / q : ℤ) : ℚ) * (q : ℚ) ≤ (p : ℚ) * (a.hi : ℚ) := by
      exact_mod_cast hlo_z
    have hhi_q : (p : ℚ) * (a.lo : ℚ) ≤ ((-((-(p * a.lo)) / q) : ℤ) : ℚ) * (q : ℚ) := by
      exact_mod_cast hhi_z
    constructor <;> dsimp [ivMulRat] <;> simp only [hp, ↓reduceIte]
    · exact (le_div_iff₀ hq_q).mpr (le_trans hlo_q (mul_le_mul_of_nonpos_left hx.2 hp_q))
    · exact (div_le_iff₀ hq_q).mpr (le_trans (mul_le_mul_of_nonpos_left hx.1 hp_q) hhi_q)

private def ivMul (a b : Iv) : Iv :=
  let p1 := a.lo * b.lo
  let p2 := a.lo * b.hi
  let p3 := a.hi * b.lo
  let p4 := a.hi * b.hi
  let mn := min (min p1 p2) (min p3 p4)
  let mx := max (max p1 p2) (max p3 p4)
  ⟨mn / S_scale, -((-mx) / S_scale)⟩

private theorem ivMul_mem {x y : ℚ} {a b : Iv} (hx : ivMem x a) (hy : ivMem y b) :
    ivMem (x * y) (ivMul a b) := by
  have hS_pos : (0 : ℤ) < S_scale := S_scale_pos
  have hS_q : (0 : ℚ) < (S_scale : ℚ) := Int.cast_pos.mpr hS_pos
  set X : ℚ := (S_scale : ℚ) * x
  set Y : ℚ := (S_scale : ℚ) * y
  have hXY : (S_scale : ℚ) * (x * y) = (X * Y) / (S_scale : ℚ) := by
    dsimp [X, Y]; field_simp [hS_q.ne']
  have hmn : min (min ((a.lo : ℚ) * (b.lo : ℚ)) ((a.lo : ℚ) * (b.hi : ℚ)))
      (min ((a.hi : ℚ) * (b.lo : ℚ)) ((a.hi : ℚ) * (b.hi : ℚ))) ≤ X * Y := by
    have hstep1 : min ((a.lo : ℚ) * Y) ((a.hi : ℚ) * Y) ≤ X * Y := by
      rcases le_total 0 Y with hY | hY
      · exact le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_right hx.1 hY)
      · exact le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_right hx.2 hY)
    have h1 : min ((a.lo : ℚ) * (b.lo : ℚ)) ((a.lo : ℚ) * (b.hi : ℚ)) ≤ (a.lo : ℚ) * Y := by
      rcases le_total 0 (a.lo : ℚ) with h | h
      · exact le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_left hy.1 h)
      · exact le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_left hy.2 h)
    have h2 : min ((a.hi : ℚ) * (b.lo : ℚ)) ((a.hi : ℚ) * (b.hi : ℚ)) ≤ (a.hi : ℚ) * Y := by
      rcases le_total 0 (a.hi : ℚ) with h | h
      · exact le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_left hy.1 h)
      · exact le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_left hy.2 h)
    exact le_trans (min_le_min h1 h2) hstep1
  have hmx : X * Y ≤ max (max ((a.lo : ℚ) * (b.lo : ℚ)) ((a.lo : ℚ) * (b.hi : ℚ)))
      (max ((a.hi : ℚ) * (b.lo : ℚ)) ((a.hi : ℚ) * (b.hi : ℚ))) := by
    have hstep1 : X * Y ≤ max ((a.lo : ℚ) * Y) ((a.hi : ℚ) * Y) := by
      rcases le_total 0 Y with hY | hY
      · exact le_trans (mul_le_mul_of_nonneg_right hx.2 hY) (le_max_right _ _)
      · exact le_trans (mul_le_mul_of_nonpos_right hx.1 hY) (le_max_left _ _)
    have h1 : (a.lo : ℚ) * Y ≤ max ((a.lo : ℚ) * (b.lo : ℚ)) ((a.lo : ℚ) * (b.hi : ℚ)) := by
      rcases le_total 0 (a.lo : ℚ) with h | h
      · exact le_trans (mul_le_mul_of_nonneg_left hy.2 h) (le_max_right _ _)
      · exact le_trans (mul_le_mul_of_nonpos_left hy.1 h) (le_max_left _ _)
    have h2 : (a.hi : ℚ) * Y ≤ max ((a.hi : ℚ) * (b.lo : ℚ)) ((a.hi : ℚ) * (b.hi : ℚ)) := by
      rcases le_total 0 (a.hi : ℚ) with h | h
      · exact le_trans (mul_le_mul_of_nonneg_left hy.2 h) (le_max_right _ _)
      · exact le_trans (mul_le_mul_of_nonpos_left hy.1 h) (le_max_left _ _)
    exact le_trans hstep1 (max_le_max h1 h2)
  dsimp [ivMem]
  rw [hXY]
  constructor
  · rw [le_div_iff₀ hS_q]
    have hdiv_z := Int.ediv_mul_le (min (min (a.lo * b.lo) (a.lo * b.hi)) (min (a.hi * b.lo) (a.hi * b.hi))) hS_pos.ne'
    have hdiv_q : ((ivMul a b).lo : ℚ) * (S_scale : ℚ) ≤
        min (min ((a.lo : ℚ) * (b.lo : ℚ)) ((a.lo : ℚ) * (b.hi : ℚ)))
          (min ((a.hi : ℚ) * (b.lo : ℚ)) ((a.hi : ℚ) * (b.hi : ℚ))) := by
      dsimp [ivMul]; exact_mod_cast hdiv_z
    exact le_trans hdiv_q hmn
  · rw [div_le_iff₀ hS_q]
    have hdiv_z : max (max (a.lo * b.lo) (a.lo * b.hi)) (max (a.hi * b.lo) (a.hi * b.hi)) ≤
        -((-(max (max (a.lo * b.lo) (a.lo * b.hi)) (max (a.hi * b.lo) (a.hi * b.hi)))) / S_scale) * S_scale := by
      have h := Int.ediv_mul_le (-(max (max (a.lo * b.lo) (a.lo * b.hi)) (max (a.hi * b.lo) (a.hi * b.hi)))) hS_pos.ne'
      linarith
    have hdiv_q : max (max ((a.lo : ℚ) * (b.lo : ℚ)) ((a.lo : ℚ) * (b.hi : ℚ)))
          (max ((a.hi : ℚ) * (b.lo : ℚ)) ((a.hi : ℚ) * (b.hi : ℚ))) ≤
        ((ivMul a b).hi : ℚ) * (S_scale : ℚ) := by
      dsimp [ivMul]; exact_mod_cast hdiv_z
    exact le_trans hmx hdiv_q

private def ivDivPos (a b : Iv) : Iv :=
  let invLo := (S_scale * S_scale) / b.hi
  let invHi := -((-(S_scale * S_scale)) / b.lo)
  ivMul a ⟨invLo, invHi⟩

private theorem ivDivPos_mem {x y : ℚ} {a b : Iv} (hx : ivMem x a) (hy : ivMem y b)
    (hb : 0 < b.lo) : ivMem (x / y) (ivDivPos a b) := by
  have hS_pos : (0 : ℤ) < S_scale := S_scale_pos
  have hS_q : (0 : ℚ) < (S_scale : ℚ) := Int.cast_pos.mpr hS_pos
  have hblo_q : (0 : ℚ) < (b.lo : ℚ) := Int.cast_pos.mpr hb
  have hy_pos : 0 < y := pos_of_mul_pos_right (lt_of_lt_of_le hblo_q hy.1) hS_q.le
  have hbhi_pos : (0 : ℤ) < b.hi :=
    Int.cast_lt.mp (lt_of_lt_of_le hblo_q (le_trans hy.1 hy.2))
  have hinv : ivMem y⁻¹ ⟨(S_scale * S_scale) / b.hi, -((-(S_scale * S_scale)) / b.lo)⟩ := by
    have h1_z := Int.ediv_mul_le (S_scale * S_scale) hbhi_pos.ne'
    have h2_z : S_scale * S_scale ≤ -((-(S_scale * S_scale)) / b.lo) * b.lo := by
      have h := Int.ediv_mul_le (-(S_scale * S_scale)) hb.ne'
      linarith
    have h1_q : (((S_scale * S_scale) / b.hi : ℤ) : ℚ) * (b.hi : ℚ) ≤ (S_scale : ℚ) * (S_scale : ℚ) := by
      exact_mod_cast h1_z
    have h2_q : (S_scale : ℚ) * (S_scale : ℚ) ≤
        ((-((-(S_scale * S_scale)) / b.lo) : ℤ) : ℚ) * (b.lo : ℚ) := by
      exact_mod_cast h2_z
    have hinvLo_nn : (0 : ℚ) ≤ (((S_scale * S_scale) / b.hi : ℤ) : ℚ) := by
      exact_mod_cast Int.ediv_nonneg (mul_nonneg hS_pos.le hS_pos.le) hbhi_pos.le
    constructor
    · refine (le_mul_inv_iff₀ hy_pos).mpr ?_
      have hstep : (((S_scale * S_scale) / b.hi : ℤ) : ℚ) * ((S_scale : ℚ) * y) ≤
          (((S_scale * S_scale) / b.hi : ℤ) : ℚ) * (b.hi : ℚ) :=
        mul_le_mul_of_nonneg_left hy.2 hinvLo_nn
      nlinarith
    · refine (mul_inv_le_iff₀ hy_pos).mpr ?_
      have hinvHi_nn : (0 : ℚ) ≤ ((-((-(S_scale * S_scale)) / b.lo) : ℤ) : ℚ) := by
        have : (0 : ℚ) < (S_scale : ℚ) * (S_scale : ℚ) := mul_pos hS_q hS_q
        nlinarith [h2_q, hblo_q]
      have hstep : ((-((-(S_scale * S_scale)) / b.lo) : ℤ) : ℚ) * (b.lo : ℚ) ≤
          ((-((-(S_scale * S_scale)) / b.lo) : ℤ) : ℚ) * ((S_scale : ℚ) * y) :=
        mul_le_mul_of_nonneg_left hy.1 hinvHi_nn
      nlinarith
  rw [div_eq_mul_inv]
  exact ivMul_mem hx hinv

private structure Iv5 where
  am3 : Iv
  am2 : Iv
  am1 : Iv
  sumA : Iv
  sumC : Iv

private def ivOutwardStep (cp cq sp sq : ℤ) (n : ℕ) (st : Iv5) : Iv5 :=
  let t1 := ivMulRat cp cq st.am2
  let t2 := ivMulRat sp sq st.am3
  let diff := ivSub t1 t2
  let an := ivMulRat 1 (n * (n - 1) : ℕ) diff
  let sumA' := ivAdd st.sumA an
  let sumC' := ivAdd st.sumC (ivMulRat (n : ℤ) 1 an)
  ⟨st.am2, st.am1, an, sumA', sumC'⟩

private def ivOutwardLoop (cp cq sp sq : ℤ) : ℕ → ℕ → Iv5 → Iv5
  | 0, _, st => st
  | k + 1, n, st => ivOutwardLoop cp cq sp sq k (n + 1) (ivOutwardStep cp cq sp sq n st)

private def ivOutward81 (Ep Eq sp sq : ℤ) : Iv5 :=
  let cp := sp * Eq - Ep * sq
  let cq := sq * Eq
  let z := ivExact 0
  let o := ivExact 1
  ivOutwardLoop cp cq sp sq 80 2 ⟨z, z, o, o, o⟩

private def iv5Mem (st : ℚ × ℚ × ℚ × ℚ × ℚ) (v : Iv5) : Prop :=
  ivMem st.1 v.am3 ∧ ivMem st.2.1 v.am2 ∧ ivMem st.2.2.1 v.am1 ∧
    ivMem st.2.2.2.1 v.sumA ∧ ivMem st.2.2.2.2 v.sumC

private theorem ivOutwardStep_mem (E s : ℚ) (cp cq sp sq : ℤ) (hcq : 0 < cq) (hsq : 0 < sq)
    (hc : s - E = (cp : ℚ) / (cq : ℚ)) (hs : s = (sp : ℚ) / (sq : ℚ))
    (n : ℕ) (hn : 2 ≤ n) (st : ℚ × ℚ × ℚ × ℚ × ℚ) (v : Iv5) (hmem : iv5Mem st v) :
    iv5Mem (outwardStep E s n st) (ivOutwardStep cp cq sp sq n v) := by
  have hdn_pos : (0 : ℤ) < ((n * (n - 1) : ℕ) : ℤ) := by
    have : 0 < n * (n - 1) := Nat.mul_pos (by omega) (Nat.sub_pos_of_lt (by omega))
    exact_mod_cast this
  have han : ivMem (((s - E) * st.2.1 - s * st.1) / ((n * (n - 1) : ℕ) : ℚ))
      (ivMulRat 1 (n * (n - 1) : ℕ) (ivSub (ivMulRat cp cq v.am2) (ivMulRat sp sq v.am3))) := by
    have heq : (((s - E) * st.2.1 - s * st.1) / ((n * (n - 1) : ℕ) : ℚ)) =
        ((1 : ℚ) / (((n * (n - 1) : ℕ) : ℤ) : ℚ)) *
          (((cp : ℚ) / (cq : ℚ)) * st.2.1 - ((sp : ℚ) / (sq : ℚ)) * st.1) := by
      rw [← hc, ← hs]; push_cast; ring
    rw [heq]
    exact ivMulRat_mem 1 (n * (n - 1) : ℕ) hdn_pos
      (ivSub_mem (ivMulRat_mem cp cq hcq hmem.2.1) (ivMulRat_mem sp sq hsq hmem.1))
  have hnc : ivMem ((n : ℚ) * (((s - E) * st.2.1 - s * st.1) / ((n * (n - 1) : ℕ) : ℚ)))
      (ivMulRat (n : ℤ) 1 (ivMulRat 1 (n * (n - 1) : ℕ)
        (ivSub (ivMulRat cp cq v.am2) (ivMulRat sp sq v.am3)))) := by
    have heq : (n : ℚ) * (((s - E) * st.2.1 - s * st.1) / ((n * (n - 1) : ℕ) : ℚ)) =
        (((n : ℤ) : ℚ) / (1 : ℚ)) * (((s - E) * st.2.1 - s * st.1) / ((n * (n - 1) : ℕ) : ℚ)) := by
      push_cast; ring
    rw [heq]
    exact ivMulRat_mem (n : ℤ) 1 (by norm_num) han
  refine ⟨hmem.2.1, hmem.2.2.1, han, ivAdd_mem hmem.2.2.2.1 han, ivAdd_mem hmem.2.2.2.2 hnc⟩

private theorem ivOutwardLoop_mem (E s : ℚ) (cp cq sp sq : ℤ) (hcq : 0 < cq) (hsq : 0 < sq)
    (hc : s - E = (cp : ℚ) / (cq : ℚ)) (hs : s = (sp : ℚ) / (sq : ℚ)) :
    ∀ k n st v, 2 ≤ n → iv5Mem st v →
      iv5Mem (outwardLoop E s k n st) (ivOutwardLoop cp cq sp sq k n v) := by
  intro k
  induction k with
  | zero =>
    intro n st v _ hmem
    exact hmem
  | succ k ih =>
    intro n st v hn hmem
    exact ih (n + 1) _ _ (by omega) (ivOutwardStep_mem E s cp cq sp sq hcq hsq hc hs n hn st v hmem)

private theorem ivOutward81_mem (Ep Eq sp sq : ℤ) (hEq : 0 < Eq) (hsq : 0 < sq) :
    iv5Mem (outward81 ((Ep : ℚ) / (Eq : ℚ)) ((sp : ℚ) / (sq : ℚ))) (ivOutward81 Ep Eq sp sq) := by
  have hcq : 0 < sq * Eq := mul_pos hsq hEq
  have hEq_ne : (Eq : ℚ) ≠ 0 := (Int.cast_pos.mpr hEq).ne'
  have hsq_ne : (sq : ℚ) ≠ 0 := (Int.cast_pos.mpr hsq).ne'
  have hc : (sp : ℚ) / (sq : ℚ) - (Ep : ℚ) / (Eq : ℚ) =
      ((sp * Eq - Ep * sq : ℤ) : ℚ) / ((sq * Eq : ℤ) : ℚ) := by
    push_cast; field_simp [hEq_ne, hsq_ne]
  dsimp [outward81]
  rw [outwardLoop_eq_natRec]
  exact ivOutwardLoop_mem ((Ep : ℚ) / (Eq : ℚ)) ((sp : ℚ) / (sq : ℚ))
    (sp * Eq - Ep * sq) (sq * Eq) sp sq hcq hsq hc rfl 80 2 _ _ (by norm_num)
    ⟨ivExact_mem 0, ivExact_mem 0, ivExact_mem 1, ivExact_mem 1, ivExact_mem 1⟩

private def ivTailMax5 (v : Iv5) : Iv :=
  ivMax (ivAbs v.am3) (ivMax (ivAbs v.am2) (ivAbs v.am1))

private theorem ivTailMax81_mem (Ep Eq sp sq : ℤ) (hEq : 0 < Eq) (hsq : 0 < sq) :
    ivMem (tailMax81 ((Ep : ℚ) / (Eq : ℚ)) ((sp : ℚ) / (sq : ℚ)))
      (ivTailMax5 (ivOutward81 Ep Eq sp sq)) := by
  have h := ivOutward81_mem Ep Eq sp sq hEq hsq
  exact ivMax_mem (ivAbs_mem h.1) (ivMax_mem (ivAbs_mem h.2.1) (ivAbs_mem h.2.2.1))

private theorem ivTailErrA_mem (Ep Eq sp sq : ℤ) (hEq : 0 < Eq) (hsq : 0 < sq) :
    ivMem (tailErrA ((Ep : ℚ) / (Eq : ℚ)) ((sp : ℚ) / (sq : ℚ)))
      (ivMulRat 3 79 (ivTailMax5 (ivOutward81 Ep Eq sp sq))) := by
  have h := ivTailMax81_mem Ep Eq sp sq hEq hsq
  have heq : tailErrA ((Ep : ℚ) / (Eq : ℚ)) ((sp : ℚ) / (sq : ℚ)) =
      ((3 : ℚ) / (79 : ℚ)) * tailMax81 ((Ep : ℚ) / (Eq : ℚ)) ((sp : ℚ) / (sq : ℚ)) := by
    dsimp [tailErrA]; ring
  rw [heq]
  exact ivMulRat_mem 3 79 (by norm_num) h

private theorem ivTailErrC_mem (Ep Eq sp sq : ℤ) (hEq : 0 < Eq) (hsq : 0 < sq) :
    ivMem (tailErrC ((Ep : ℚ) / (Eq : ℚ)) ((sp : ℚ) / (sq : ℚ)))
      (ivMulRat 4 1 (ivTailMax5 (ivOutward81 Ep Eq sp sq))) := by
  have h := ivTailMax81_mem Ep Eq sp sq hEq hsq
  have heq : tailErrC ((Ep : ℚ) / (Eq : ℚ)) ((sp : ℚ) / (sq : ℚ)) =
      ((4 : ℚ) / (1 : ℚ)) * tailMax81 ((Ep : ℚ) / (Eq : ℚ)) ((sp : ℚ) / (sq : ℚ)) := by
    dsimp [tailErrC]; ring
  rw [heq]
  exact ivMulRat_mem 4 1 (by norm_num) h

private def ivEvalF_of5 (p m : Iv5) : Iv :=
  let t1 := ivMul p.sumC m.sumC
  let t2 := ivAdd (ivMul p.sumC m.sumA) (ivMul m.sumC p.sumA)
  ivAdd t1 (ivMulRat (-20) 13 t2)

private theorem ivEvalF81_beta1320_mem (Ep Eq sp sq : ℤ) (hEq : 0 < Eq) (hsq : 0 < sq) :
    ivMem (evalF81 ((Ep : ℚ) / (Eq : ℚ)) ((sp : ℚ) / (sq : ℚ)) (-13 / 20))
      (ivEvalF_of5 (ivOutward81 Ep Eq sp sq) (ivOutward81 Ep Eq (-sp) sq)) := by
  have hp := ivOutward81_mem Ep Eq sp sq hEq hsq
  have hm := ivOutward81_mem Ep Eq (-sp) sq hEq hsq
  have hneg : -((sp : ℚ) / (sq : ℚ)) = ((-sp : ℤ) : ℚ) / (sq : ℚ) := by push_cast; ring
  dsimp [evalF81]
  rw [hneg]
  have heq : (outward81 ((Ep : ℚ) / (Eq : ℚ)) ((sp : ℚ) / (sq : ℚ))).2.2.2.2 *
        (outward81 ((Ep : ℚ) / (Eq : ℚ)) (((-sp : ℤ) : ℚ) / (sq : ℚ))).2.2.2.2 +
      ((outward81 ((Ep : ℚ) / (Eq : ℚ)) ((sp : ℚ) / (sq : ℚ))).2.2.2.2 *
          (outward81 ((Ep : ℚ) / (Eq : ℚ)) (((-sp : ℤ) : ℚ) / (sq : ℚ))).2.2.2.1 +
        (outward81 ((Ep : ℚ) / (Eq : ℚ)) (((-sp : ℤ) : ℚ) / (sq : ℚ))).2.2.2.2 *
          (outward81 ((Ep : ℚ) / (Eq : ℚ)) ((sp : ℚ) / (sq : ℚ))).2.2.2.1) /
        (-13 / 20 : ℚ) =
      (outward81 ((Ep : ℚ) / (Eq : ℚ)) ((sp : ℚ) / (sq : ℚ))).2.2.2.2 *
        (outward81 ((Ep : ℚ) / (Eq : ℚ)) (((-sp : ℤ) : ℚ) / (sq : ℚ))).2.2.2.2 +
      ((-20 : ℚ) / (13 : ℚ)) *
        ((outward81 ((Ep : ℚ) / (Eq : ℚ)) ((sp : ℚ) / (sq : ℚ))).2.2.2.2 *
          (outward81 ((Ep : ℚ) / (Eq : ℚ)) (((-sp : ℤ) : ℚ) / (sq : ℚ))).2.2.2.1 +
         (outward81 ((Ep : ℚ) / (Eq : ℚ)) (((-sp : ℤ) : ℚ) / (sq : ℚ))).2.2.2.2 *
          (outward81 ((Ep : ℚ) / (Eq : ℚ)) ((sp : ℚ) / (sq : ℚ))).2.2.2.1) := by ring
  rw [heq]
  exact ivAdd_mem (ivMul_mem hp.2.2.2.2 hm.2.2.2.2)
    (ivMulRat_mem (-20) 13 (by norm_num)
      (ivAdd_mem (ivMul_mem hp.2.2.2.2 hm.2.2.2.1) (ivMul_mem hm.2.2.2.2 hp.2.2.2.1)))

private def ivFTailMargin_of5 (p m : Iv5) : Iv :=
  let tmP := ivTailMax5 p
  let tmM := ivTailMax5 m
  let eAp := ivMulRat 3 79 tmP
  let eCp := ivMulRat 4 1 tmP
  let eAm := ivMulRat 3 79 tmM
  let eCm := ivMulRat 4 1 tmM
  let term1 := ivAdd (ivMul (ivAdd (ivAbs p.sumC) eCp) eCm) (ivMul (ivAbs m.sumC) eCp)
  let num := ivAdd
    (ivAdd (ivMul (ivAdd (ivAbs p.sumC) eCp) eAm) (ivMul (ivAbs m.sumA) eCp))
    (ivAdd (ivMul (ivAdd (ivAbs m.sumC) eCm) eAp) (ivMul (ivAbs p.sumA) eCm))
  ivAdd term1 (ivMulRat 20 13 num)

private theorem ivFTailMargin_beta1320_mem (Ep Eq sp sq : ℤ) (hEq : 0 < Eq) (hsq : 0 < sq) :
    ivMem (fTailMargin ((Ep : ℚ) / (Eq : ℚ)) ((sp : ℚ) / (sq : ℚ)) (-13 / 20))
      (ivFTailMargin_of5 (ivOutward81 Ep Eq sp sq) (ivOutward81 Ep Eq (-sp) sq)) := by
  have hp := ivOutward81_mem Ep Eq sp sq hEq hsq
  have hm := ivOutward81_mem Ep Eq (-sp) sq hEq hsq
  have hneg : -((sp : ℚ) / (sq : ℚ)) = ((-sp : ℤ) : ℚ) / (sq : ℚ) := by push_cast; ring
  have heAp := ivTailErrA_mem Ep Eq sp sq hEq hsq
  have heCp := ivTailErrC_mem Ep Eq sp sq hEq hsq
  have heAm := ivTailErrA_mem Ep Eq (-sp) sq hEq hsq
  have heCm := ivTailErrC_mem Ep Eq (-sp) sq hEq hsq
  have hm_absC := ivAbs_mem hm.2.2.2.2
  have hm_absA := ivAbs_mem hm.2.2.2.1
  have hp_absC := ivAbs_mem hp.2.2.2.2
  have hp_absA := ivAbs_mem hp.2.2.2.1
  dsimp [fTailMargin]
  rw [hneg]
  have hab : |(-13 / 20 : ℚ)| = 13 / 20 := by norm_num
  rw [hab]
  have heq_main :
      (|(outward81 (↑Ep / ↑Eq) (↑sp / ↑sq)).2.2.2.2| + tailErrC (↑Ep / ↑Eq) (↑sp / ↑sq)) *
          tailErrC (↑Ep / ↑Eq) (↑(-sp) / ↑sq) +
        |(outward81 (↑Ep / ↑Eq) (↑(-sp) / ↑sq)).2.2.2.2| * tailErrC (↑Ep / ↑Eq) (↑sp / ↑sq) +
      ((|(outward81 (↑Ep / ↑Eq) (↑sp / ↑sq)).2.2.2.2| + tailErrC (↑Ep / ↑Eq) (↑sp / ↑sq)) *
          tailErrA (↑Ep / ↑Eq) (↑(-sp) / ↑sq) +
        |(outward81 (↑Ep / ↑Eq) (↑(-sp) / ↑sq)).2.2.2.1| * tailErrC (↑Ep / ↑Eq) (↑sp / ↑sq) +
       (|(outward81 (↑Ep / ↑Eq) (↑(-sp) / ↑sq)).2.2.2.2| + tailErrC (↑Ep / ↑Eq) (↑(-sp) / ↑sq)) *
          tailErrA (↑Ep / ↑Eq) (↑sp / ↑sq) +
        |(outward81 (↑Ep / ↑Eq) (↑sp / ↑sq)).2.2.2.1| * tailErrC (↑Ep / ↑Eq) (↑(-sp) / ↑sq)) /
      (13 / 20 : ℚ) =
      ((|(outward81 (↑Ep / ↑Eq) (↑sp / ↑sq)).2.2.2.2| + tailErrC (↑Ep / ↑Eq) (↑sp / ↑sq)) *
          tailErrC (↑Ep / ↑Eq) (↑(-sp) / ↑sq) +
        |(outward81 (↑Ep / ↑Eq) (↑(-sp) / ↑sq)).2.2.2.2| * tailErrC (↑Ep / ↑Eq) (↑sp / ↑sq)) +
      ((20 : ℚ) / (13 : ℚ)) *
        (((|(outward81 (↑Ep / ↑Eq) (↑sp / ↑sq)).2.2.2.2| + tailErrC (↑Ep / ↑Eq) (↑sp / ↑sq)) *
            tailErrA (↑Ep / ↑Eq) (↑(-sp) / ↑sq) +
          |(outward81 (↑Ep / ↑Eq) (↑(-sp) / ↑sq)).2.2.2.1| * tailErrC (↑Ep / ↑Eq) (↑sp / ↑sq)) +
         ((|(outward81 (↑Ep / ↑Eq) (↑(-sp) / ↑sq)).2.2.2.2| + tailErrC (↑Ep / ↑Eq) (↑(-sp) / ↑sq)) *
            tailErrA (↑Ep / ↑Eq) (↑sp / ↑sq) +
          |(outward81 (↑Ep / ↑Eq) (↑sp / ↑sq)).2.2.2.1| * tailErrC (↑Ep / ↑Eq) (↑(-sp) / ↑sq))) := by
    ring
  rw [heq_main]
  exact ivAdd_mem
    (ivAdd_mem (ivMul_mem (ivAdd_mem hp_absC heCp) heCm) (ivMul_mem hm_absC heCp))
    (ivMulRat_mem 20 13 (by norm_num)
      (ivAdd_mem
        (ivAdd_mem (ivMul_mem (ivAdd_mem hp_absC heCp) heAm) (ivMul_mem hm_absA heCp))
        (ivAdd_mem (ivMul_mem (ivAdd_mem hm_absC heCm) heAp) (ivMul_mem hp_absA heCm))))

private theorem iv_lt_rat {x : ℚ} {v : Iv} {p : ℤ} {q : ℕ} (hq : 0 < q)
    (hx : ivMem x v) (hdec : v.hi * (q : ℤ) < S_scale * p) :
    x < (p : ℚ) / (q : ℚ) := by
  have hS_q : (0 : ℚ) < (S_scale : ℚ) := Int.cast_pos.mpr S_scale_pos
  have hq_q : (0 : ℚ) < (q : ℚ) := Nat.cast_pos.mpr hq
  have h1 : (v.hi : ℚ) * (q : ℚ) < (S_scale : ℚ) * (p : ℚ) := by exact_mod_cast hdec
  have h2 : (S_scale : ℚ) * x * (q : ℚ) < (S_scale : ℚ) * (p : ℚ) := by
    nlinarith [hx.2, hq_q]
  have h3 : x * (q : ℚ) < (p : ℚ) := by nlinarith [hS_q]
  exact (lt_div_iff₀ hq_q).mpr h3

private theorem rat_lt_iv {x : ℚ} {v : Iv} (hx : ivMem x v) (hdec : 0 < v.lo) :
    0 < x := by
  have hS_q : (0 : ℚ) < (S_scale : ℚ) := Int.cast_pos.mpr S_scale_pos
  have h1 : (0 : ℚ) < (v.lo : ℚ) := Int.cast_pos.mpr hdec
  exact pos_of_mul_pos_right (lt_of_lt_of_le h1 hx.1) hS_q.le

private def certCheckE1 : Bool :=
  let p := ivOutward81 (-64) 5 30 1
  let m := ivOutward81 (-64) 5 (-30) 1
  let tmP := ivTailMax5 p
  let tmM := ivTailMax5 m
  let eAp := ivMulRat 3 79 tmP
  let eCp := ivMulRat 4 1 tmP
  let eAm := ivMulRat 3 79 tmM
  let apSub := ivSub p.sumA eAp
  let amSub := ivSub m.sumA eAm
  let apAdd := ivAdd p.sumA eAp
  let cpSub := ivSub p.sumC eCp
  let diag := ivSub (ivDivPos cpSub apAdd) (ivMulRat 1 13 (ivExact 20))
  let fLow := ivSub (ivEvalF_of5 p m) (ivFTailMargin_of5 p m)
  decide (tmP.hi < 2 * 10 ^ 7) &&
  decide (tmM.hi < 2 * 10 ^ 7) &&
  decide (0 < apSub.lo) &&
  decide (0 < amSub.lo) &&
  decide (0 < apAdd.lo) &&
  decide (0 < diag.lo) &&
  decide (0 < fLow.lo)

private def certCheckE2 : Bool :=
  let p := ivOutward81 (-10) 1 30 1
  let m := ivOutward81 (-10) 1 (-30) 1
  let tmP := ivTailMax5 p
  let tmM := ivTailMax5 m
  let eAp := ivMulRat 3 79 tmP
  let eCp := ivMulRat 4 1 tmP
  let eAm := ivMulRat 3 79 tmM
  let apSub := ivSub p.sumA eAp
  let amSub := ivSub m.sumA eAm
  let apAdd := ivAdd p.sumA eAp
  let cpSub := ivSub p.sumC eCp
  let diag := ivSub (ivDivPos cpSub apAdd) (ivMulRat 1 13 (ivExact 20))
  let fHigh := ivAdd (ivEvalF_of5 p m) (ivFTailMargin_of5 p m)
  decide (tmP.hi < 2 * 10 ^ 7) &&
  decide (tmM.hi < 2 * 10 ^ 7) &&
  decide (0 < apSub.lo) &&
  decide (0 < amSub.lo) &&
  decide (0 < apAdd.lo) &&
  decide (0 < diag.lo) &&
  decide (fHigh.hi < 0)

private def certCheckE3 : Bool :=
  let p := ivOutward81 (-13) 10 30 1
  let m := ivOutward81 (-13) 10 (-30) 1
  let tmP := ivTailMax5 p
  let tmM := ivTailMax5 m
  let fLow := ivSub (ivEvalF_of5 p m) (ivFTailMargin_of5 p m)
  decide (tmP.hi < 2 * 10 ^ 7) &&
  decide (tmM.hi < 2 * 10 ^ 7) &&
  decide (0 < fLow.lo)

section
set_option maxRecDepth 4000000
private theorem certCheckE1_ok : certCheckE1 = true := by decide
private theorem certCheckE2_ok : certCheckE2 = true := by decide
private theorem certCheckE3_ok : certCheckE3 = true := by decide
end

theorem recurrence_F_signs :
    let s : ℚ := 30
    let b : ℚ := -13 / 20
    let E1 : ℚ := -64 / 5
    let E2 : ℚ := -10
    let E3 : ℚ := -13 / 10
    (|s - E1| + |s|) / (82 * 81 : ℚ) < 1 / 80 ∧
    (|-s - E1| + |s|) / (82 * 81 : ℚ) < 1 / 80 ∧
    (|s - E2| + |s|) / (82 * 81 : ℚ) < 1 / 80 ∧
    (|-s - E2| + |s|) / (82 * 81 : ℚ) < 1 / 80 ∧
    (|s - E3| + |s|) / (82 * 81 : ℚ) < 1 / 80 ∧
    (|-s - E3| + |s|) / (82 * 81 : ℚ) < 1 / 80 ∧
    tailMax81 E1 s < 2 / (10 ^ 35 : ℚ) ∧
    tailMax81 E1 (-s) < 2 / (10 ^ 35 : ℚ) ∧
    tailMax81 E2 s < 2 / (10 ^ 35 : ℚ) ∧
    tailMax81 E2 (-s) < 2 / (10 ^ 35 : ℚ) ∧
    tailMax81 E3 s < 2 / (10 ^ 35 : ℚ) ∧
    tailMax81 E3 (-s) < 2 / (10 ^ 35 : ℚ) ∧
    0 < (outward81 E1 s).2.2.2.1 - tailErrA E1 s ∧
    0 < (outward81 E1 (-s)).2.2.2.1 - tailErrA E1 (-s) ∧
    0 < ((outward81 E1 s).2.2.2.2 - tailErrC E1 s) /
          ((outward81 E1 s).2.2.2.1 + tailErrA E1 s) + 1 / b ∧
    0 < (outward81 E2 s).2.2.2.1 - tailErrA E2 s ∧
    0 < (outward81 E2 (-s)).2.2.2.1 - tailErrA E2 (-s) ∧
    0 < ((outward81 E2 s).2.2.2.2 - tailErrC E2 s) /
          ((outward81 E2 s).2.2.2.1 + tailErrA E2 s) + 1 / b ∧
    0 < evalF81 E1 s b - fTailMargin E1 s b ∧
    evalF81 E2 s b + fTailMargin E2 s b < 0 ∧
    0 < evalF81 E3 s b - fTailMargin E3 s b := by
  intro s b E1 E2 E3
  have hc1p : (|s - E1| + |s|) / (82 * 81 : ℚ) < 1 / 80 := by dsimp [s, E1]; norm_num
  have hc1m : (|-s - E1| + |s|) / (82 * 81 : ℚ) < 1 / 80 := by dsimp [s, E1]; norm_num
  have hc2p : (|s - E2| + |s|) / (82 * 81 : ℚ) < 1 / 80 := by dsimp [s, E2]; norm_num
  have hc2m : (|-s - E2| + |s|) / (82 * 81 : ℚ) < 1 / 80 := by dsimp [s, E2]; norm_num
  have hc3p : (|s - E3| + |s|) / (82 * 81 : ℚ) < 1 / 80 := by dsimp [s, E3]; norm_num
  have hc3m : (|-s - E3| + |s|) / (82 * 81 : ℚ) < 1 / 80 := by dsimp [s, E3]; norm_num
  have c1 := certCheckE1_ok
  have c2 := certCheckE2_ok
  have c3 := certCheckE3_ok
  dsimp [certCheckE1] at c1
  simp only [Bool.and_eq_true, decide_eq_true_eq] at c1
  rcases c1 with ⟨⟨⟨⟨⟨⟨h1tmP, h1tmM⟩, h1apS⟩, h1amS⟩, h1apA⟩, h1diag⟩, h1fLow⟩
  dsimp [certCheckE2] at c2
  simp only [Bool.and_eq_true, decide_eq_true_eq] at c2
  rcases c2 with ⟨⟨⟨⟨⟨⟨h2tmP, h2tmM⟩, h2apS⟩, h2amS⟩, h2apA⟩, h2diag⟩, h2fHi⟩
  dsimp [certCheckE3] at c3
  simp only [Bool.and_eq_true, decide_eq_true_eq] at c3
  rcases c3 with ⟨⟨h3tmP, h3tmM⟩, h3fLow⟩
  have hE1 : E1 = ((-64 : ℤ) : ℚ) / (5 : ℚ) := by norm_num [E1]
  have hE2 : E2 = ((-10 : ℤ) : ℚ) / (1 : ℚ) := by norm_num [E2]
  have hE3 : E3 = ((-13 : ℤ) : ℚ) / (10 : ℚ) := by norm_num [E3]
  have hs : s = ((30 : ℤ) : ℚ) / (1 : ℚ) := by norm_num [s]
  have hns : -s = ((-30 : ℤ) : ℚ) / (1 : ℚ) := by norm_num [s]
  have hb : b = -13 / 20 := rfl
  have hten : (2 : ℚ) / (10 ^ 35 : ℚ) = ((2 : ℤ) : ℚ) / ((10 ^ 35 : ℕ) : ℚ) := by norm_num
  have tm1p : tailMax81 E1 s < 2 / (10 ^ 35 : ℚ) := by
    rw [hE1, hs, hten]
    exact iv_lt_rat (by norm_num) (ivTailMax81_mem (-64) 5 30 1 (by norm_num) (by norm_num))
      (by dsimp [S_scale]; omega)
  have tm1m : tailMax81 E1 (-s) < 2 / (10 ^ 35 : ℚ) := by
    rw [hE1, hns, hten]
    exact iv_lt_rat (by norm_num) (ivTailMax81_mem (-64) 5 (-30) 1 (by norm_num) (by norm_num))
      (by dsimp [S_scale]; omega)
  have tm2p : tailMax81 E2 s < 2 / (10 ^ 35 : ℚ) := by
    rw [hE2, hs, hten]
    exact iv_lt_rat (by norm_num) (ivTailMax81_mem (-10) 1 30 1 (by norm_num) (by norm_num))
      (by dsimp [S_scale]; omega)
  have tm2m : tailMax81 E2 (-s) < 2 / (10 ^ 35 : ℚ) := by
    rw [hE2, hns, hten]
    exact iv_lt_rat (by norm_num) (ivTailMax81_mem (-10) 1 (-30) 1 (by norm_num) (by norm_num))
      (by dsimp [S_scale]; omega)
  have tm3p : tailMax81 E3 s < 2 / (10 ^ 35 : ℚ) := by
    rw [hE3, hs, hten]
    exact iv_lt_rat (by norm_num) (ivTailMax81_mem (-13) 10 30 1 (by norm_num) (by norm_num))
      (by dsimp [S_scale]; omega)
  have tm3m : tailMax81 E3 (-s) < 2 / (10 ^ 35 : ℚ) := by
    rw [hE3, hns, hten]
    exact iv_lt_rat (by norm_num) (ivTailMax81_mem (-13) 10 (-30) 1 (by norm_num) (by norm_num))
      (by dsimp [S_scale]; omega)
  have h1Ap : 0 < (outward81 E1 s).2.2.2.1 - tailErrA E1 s := by
    rw [hE1, hs]
    exact rat_lt_iv (ivSub_mem (ivOutward81_mem (-64) 5 30 1 (by norm_num) (by norm_num)).2.2.2.1
      (ivTailErrA_mem (-64) 5 30 1 (by norm_num) (by norm_num))) h1apS
  have h1Am : 0 < (outward81 E1 (-s)).2.2.2.1 - tailErrA E1 (-s) := by
    rw [hE1, hns]
    exact rat_lt_iv (ivSub_mem (ivOutward81_mem (-64) 5 (-30) 1 (by norm_num) (by norm_num)).2.2.2.1
      (ivTailErrA_mem (-64) 5 (-30) 1 (by norm_num) (by norm_num))) h1amS
  have h1d : 0 < ((outward81 E1 s).2.2.2.2 - tailErrC E1 s) /
      ((outward81 E1 s).2.2.2.1 + tailErrA E1 s) + 1 / b := by
    have hb_eq : (1 : ℚ) / b = -(((1 : ℚ) / 13) * (20 : ℚ)) := by dsimp [b]; norm_num
    rw [hb_eq, ← sub_eq_add_neg, hE1, hs]
    exact rat_lt_iv (ivSub_mem
      (ivDivPos_mem
        (ivSub_mem (ivOutward81_mem (-64) 5 30 1 (by norm_num) (by norm_num)).2.2.2.2
          (ivTailErrC_mem (-64) 5 30 1 (by norm_num) (by norm_num)))
        (ivAdd_mem (ivOutward81_mem (-64) 5 30 1 (by norm_num) (by norm_num)).2.2.2.1
          (ivTailErrA_mem (-64) 5 30 1 (by norm_num) (by norm_num)))
        h1apA)
      (ivMulRat_mem 1 13 (by norm_num) (ivExact_mem 20))) h1diag
  have h2Ap : 0 < (outward81 E2 s).2.2.2.1 - tailErrA E2 s := by
    rw [hE2, hs]
    exact rat_lt_iv (ivSub_mem (ivOutward81_mem (-10) 1 30 1 (by norm_num) (by norm_num)).2.2.2.1
      (ivTailErrA_mem (-10) 1 30 1 (by norm_num) (by norm_num))) h2apS
  have h2Am : 0 < (outward81 E2 (-s)).2.2.2.1 - tailErrA E2 (-s) := by
    rw [hE2, hns]
    exact rat_lt_iv (ivSub_mem (ivOutward81_mem (-10) 1 (-30) 1 (by norm_num) (by norm_num)).2.2.2.1
      (ivTailErrA_mem (-10) 1 (-30) 1 (by norm_num) (by norm_num))) h2amS
  have h2d : 0 < ((outward81 E2 s).2.2.2.2 - tailErrC E2 s) /
      ((outward81 E2 s).2.2.2.1 + tailErrA E2 s) + 1 / b := by
    have hb_eq : (1 : ℚ) / b = -(((1 : ℚ) / 13) * (20 : ℚ)) := by dsimp [b]; norm_num
    rw [hb_eq, ← sub_eq_add_neg, hE2, hs]
    exact rat_lt_iv (ivSub_mem
      (ivDivPos_mem
        (ivSub_mem (ivOutward81_mem (-10) 1 30 1 (by norm_num) (by norm_num)).2.2.2.2
          (ivTailErrC_mem (-10) 1 30 1 (by norm_num) (by norm_num)))
        (ivAdd_mem (ivOutward81_mem (-10) 1 30 1 (by norm_num) (by norm_num)).2.2.2.1
          (ivTailErrA_mem (-10) 1 30 1 (by norm_num) (by norm_num)))
        h2apA)
      (ivMulRat_mem 1 13 (by norm_num) (ivExact_mem 20))) h2diag
  have hF1 : 0 < evalF81 E1 s b - fTailMargin E1 s b := by
    rw [hE1, hs, hb]
    exact rat_lt_iv (ivSub_mem (ivEvalF81_beta1320_mem (-64) 5 30 1 (by norm_num) (by norm_num))
      (ivFTailMargin_beta1320_mem (-64) 5 30 1 (by norm_num) (by norm_num))) h1fLow
  have hF2 : evalF81 E2 s b + fTailMargin E2 s b < 0 := by
    rw [hE2, hs, hb]
    have hmem := ivAdd_mem (ivEvalF81_beta1320_mem (-10) 1 30 1 (by norm_num) (by norm_num))
      (ivFTailMargin_beta1320_mem (-10) 1 30 1 (by norm_num) (by norm_num))
    have h0 : ((0 : ℤ) : ℚ) / (1 : ℕ) = 0 := by norm_num
    rw [← h0]
    exact iv_lt_rat (by norm_num) hmem (by simpa using h2fHi)
  have hF3 : 0 < evalF81 E3 s b - fTailMargin E3 s b := by
    rw [hE3, hs, hb]
    exact rat_lt_iv (ivSub_mem (ivEvalF81_beta1320_mem (-13) 10 30 1 (by norm_num) (by norm_num))
      (ivFTailMargin_beta1320_mem (-13) 10 30 1 (by norm_num) (by norm_num))) h3fLow
  exact ⟨hc1p, hc1m, hc2p, hc2m, hc3p, hc3m, tm1p, tm1m, tm2p, tm2m, tm3p, tm3m,
    h1Ap, h1Am, h1d, h2Ap, h2Am, h2d, hF1, hF2, hF3⟩

end DeltaPrimeGap

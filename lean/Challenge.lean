import Mathlib

/-!
Compact statement-audit file (`Challenge.lean`) for:
  "Local Convex Stability versus Finite-Tilt Fundamental Gap Loss for the
   One-Dimensional delta'-Interaction Schrodinger Operator"
-/

namespace DeltaPrimeGap

def outwardStep (E s : ℚ) (n : ℕ) (st : ℚ × ℚ × ℚ × ℚ × ℚ) : ℚ × ℚ × ℚ × ℚ × ℚ :=
  let (am3, am2, am1, sumA, sumC) := st
  let an := ((s - E) * am2 - s * am3) / ((n * (n - 1) : ℕ) : ℚ)
  (am2, am1, an, sumA + an, sumC + (n : ℚ) * an)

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
  sorry

theorem trace_matrix_neg_dir (A B C D r : ℝ)
    (hA : 0 < A) (hB : 0 < B) (hp : 0 < C / A + r)
    (hF : C * D + r * (C * B + D * A) < 0) :
    (let p := C / A + r
     (C / A + r) * r ^ 2 - 2 * r * r * p + (D / B + r) * p ^ 2 < 0) := by
  sorry

theorem even_convex_half_nondec (V : ℝ → ℝ)
    (heven : ∀ x, V (-x) = V x)
    (hconv : ConvexOn ℝ (Set.Icc (-1 : ℝ) 1) V)
    {x₁ x₂ : ℝ} (hx₁0 : 0 ≤ x₁) (hx₁₂ : x₁ ≤ x₂) (hx₂1 : x₂ ≤ 1) :
    V x₁ ≤ V x₂ := by
  sorry

theorem jet_curvature_cmp (ne_lo de_lo de_hi no_hi do_lo do_hi : ℚ)
    (hde : 0 < de_lo) (hde_le : de_lo ≤ de_hi)
    (hdo : 0 < do_lo) (hdo_le : do_lo ≤ do_hi)
    (h_cross : no_hi * de_hi < ne_lo * do_lo) :
    no_hi / do_lo < ne_lo / de_hi := by
  sorry

theorem evalF_tail_perturbation (Ap Cp Am Cm Ap' Cp' Am' Cm' eAp eCp eAm eCm beta : ℝ)
    (hb : beta ≠ 0)
    (hAp : |Ap' - Ap| ≤ eAp) (hCp : |Cp' - Cp| ≤ eCp)
    (hAm : |Am' - Am| ≤ eAm) (hCm : |Cm' - Cm| ≤ eCm) :
    |(Cp' * Cm' + (Cp' * Am' + Cm' * Ap') / beta) -
      (Cp * Cm + (Cp * Am + Cm * Ap) / beta)| ≤
      (|Cp| + eCp) * eCm + |Cm| * eCp +
        ((|Cp| + eCp) * eAm + |Am| * eCp + (|Cm| + eCm) * eAp + |Ap| * eCm) / |beta| := by
  sorry

theorem recurrence_F_signs :
    (let s : ℚ := 30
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
     0 < evalF81 E3 s b - fTailMargin E3 s b) := by
  sorry

end DeltaPrimeGap

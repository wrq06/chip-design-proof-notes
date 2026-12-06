import Mathlib.Tactic
import Mathlib.Analysis.Complex.Basic

/-! # A three-sample component-count certificate for passive RLC one-ports

This file proves a finite-data interpolation result; it does not solve the general
minimum RLC synthesis problem or establish literature priority. Frequencies and
impedances are dimensionless; `I` denotes the imaginary unit.

In `Obs`, for a conventional oriented branch incidence column B and positive
component value, insert bR=B/sqrt(R), bL=B/sqrt(L), bC=B*sqrt(C), with normalized
states sqrt(R) times resistor current, sqrt(L) times inductor current, and sqrt(C)
times capacitor voltage. The current injection vector is d and its amplitude 1.
Then kvR, kvL, kvC and kcl are exactly Kirchhoff's and the constitutive laws.
Allowing general real columns only strengthens the lower bound. The result concerns
uncontrolled, lumped, frequency-independent components, not distributed lines,
active devices, lossless couplers sold as components, or a silicon area bound. -/

set_option linter.unnecessarySeqFocus false
open scoped BigOperators ComplexConjugate
open Complex
noncomputable section
namespace RFSamples

/-- Cross power of two finite normalized branch arrays. -/
def gram {n : ℕ} (x y : Fin n → ℂ) : ℂ := ∑ i, x i * conj (y i)

theorem gram_swap {n : ℕ} (x y : Fin n → ℂ) : conj (gram x y) = gram y x := by
  simp [gram, mul_comm]

theorem gram_self {n : ℕ} (x : Fin n → ℂ) :
    gram x x = (↑(∑ i, ‖x i‖ ^ 2) : ℂ) := by
  simp [gram, Complex.mul_conj, Complex.sq_norm]

theorem gram_norm_le {n : ℕ} (x y : Fin n → ℂ) (r : ℝ) (hr : 0 ≤ r)
    (hx : ∑ i, ‖x i‖ ^ 2 = r) (hy : ∑ i, ‖y i‖ ^ 2 = r) : ‖gram x y‖ ≤ r := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n)) (fun i => ‖x i‖) (fun i => ‖y i‖)
  rw [hx,hy] at h
  calc
    ‖gram x y‖ ≤ ∑ i, ‖x i * conj (y i)‖ := norm_sum_le _ _
    _ = ∑ i, ‖x i‖ * ‖y i‖ := by simp
    _ ≤ r := by nlinarith [sq_nonneg ((∑ i, ‖x i‖ * ‖y i‖) - r)]

/-- Discrete Tellegen identity: transposing a real incidence/coupling matrix. -/
theorem cross {n k : ℕ} (b : Fin n → Fin k → ℝ) (p : Fin n → ℂ) (i : Fin k → ℂ) :
    (∑ a, p a * conj (∑ e, (b a e : ℂ) * i e)) =
      ∑ e, (∑ a, (b a e : ℂ) * p a) * conj (i e) := by
  simp_rw [map_sum, map_mul, Complex.conj_ofReal, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  apply Finset.sum_congr rfl
  intro a _
  ring

/-- The three positive, dimensionless angular frequencies. -/
def w : Fin 3 → ℝ := ![1/2, 1, 2]
def Z (r : ℝ) (i : Fin 3) : ℂ := r + I * ↑((w i)⁻¹ - w i)

structure Obs (r : ℝ) (nr nl nc nv : ℕ) where
  d : Fin nv → ℝ
  bR : Fin nv → Fin nr → ℝ
  bL : Fin nv → Fin nl → ℝ
  bC : Fin nv → Fin nc → ℝ
  p : Fin 3 → Fin nv → ℂ
  uR : Fin 3 → Fin nr → ℂ
  uL : Fin 3 → Fin nl → ℂ
  uC : Fin 3 → Fin nc → ℂ
  kvR : ∀ i e, ∑ a, (bR a e : ℂ) * p i a = uR i e
  kvL : ∀ i e, ∑ a, (bL a e : ℂ) * p i a = (I * (w i : ℂ)) * uL i e
  kvC : ∀ i e, ∑ a, (bC a e : ℂ) * p i a = uC i e
  kcl : ∀ i a, (d a : ℂ) = (∑ e, (bR a e : ℂ) * uR i e) +
    (∑ e, (bL a e : ℂ) * uL i e) + (∑ e, (bC a e : ℂ) * (I * (w i : ℂ) * uC i e))
  portZ : ∀ i, ∑ a, p i a * (d a : ℂ) = Z r i

theorem balance {r : ℝ} {nr nl nc nv : ℕ} (o : Obs r nr nl nc nv) (i j : Fin 3) :
    Z r i = gram (o.uR i) (o.uR j) +
      I * (w i : ℂ) * gram (o.uL i) (o.uL j) - I * (w j : ℂ) * gram (o.uC i) (o.uC j) := by
  rw [← o.portZ i]
  calc
    _ = ∑ a, o.p i a * conj ((o.d a : ℝ) : ℂ) := by simp
    _ = _ := by
      simp_rw [o.kcl j, map_add, mul_add, Finset.sum_add_distrib]
      rw [cross, cross, cross]
      simp_rw [o.kvR i, o.kvL i, o.kvC i, map_mul, Complex.conj_I, Complex.conj_ofReal]
      simp only [gram, Finset.mul_sum, mul_assoc, neg_mul, mul_neg, Finset.sum_neg_distrib]
      ring_nf
      simp only [mul_comm, mul_left_comm, mul_assoc]

theorem loss {r : ℝ} {nr nl nc nv : ℕ} (o : Obs r nr nl nc nv) (i : Fin 3) :
    ∑ e, ‖o.uR i e‖ ^ 2 = r := by
  have h := balance o i i
  simp only [gram_self] at h
  have h' := congrArg Complex.re h
  simp only [Z, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im] at h'
  linarith

theorem balance' {r : ℝ} {nr nl nc nv : ℕ} (o : Obs r nr nl nc nv) (i j : Fin 3) :
    conj (Z r j) = gram (o.uR i) (o.uR j) -
      I * (w j : ℂ) * gram (o.uL i) (o.uL j) + I * (w i : ℂ) * gram (o.uC i) (o.uC j) := by
  have h := congrArg (starRingEnd ℂ) (balance o j i)
  simp [gram_swap] at h
  linear_combination h

/-- Algebraic extraction of each storage cross term. -/
theorem extract {a b r : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b)
    {R L C : ℂ}
    (h : (r:ℂ) + I * ((a:ℂ)⁻¹ - a) = R + I*a*L - I*b*C)
    (k : (r:ℂ) - I * ((b:ℂ)⁻¹ - b) = R - I*b*L + I*a*C) :
    L + 1 = I/(a-b) * (R-r) ∧
    (a:ℂ)*b*C + 1 = (a:ℂ)*b*I/(a-b) * (R-r) := by
  have hca : (a : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt ha
  have hcb : (b : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hb
  have hd : (a:ℂ) - b ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hab)
  have hs : (a:ℂ) + b ≠ 0 := by exact_mod_cast ne_of_gt (add_pos ha hb)
  constructor
  · apply (mul_left_inj' hs).mp
    field_simp [hd,hca,hcb] at h k ⊢
    linear_combination (norm := ring_nf) I*h + I*k
    all_goals simp only [Complex.I_sq] <;> ring
  · apply (mul_left_inj' hs).mp
    field_simp [hd,hca,hcb] at h k ⊢
    linear_combination (norm := ring_nf) I*(b:ℂ)^2*h + I*(a:ℂ)^2*k
    all_goals simp only [Complex.I_sq] <;> ring

theorem wpos (i : Fin 3) : 0 < w i := by fin_cases i <;> norm_num [w, Matrix.cons_val_one]

def scaled {n : ℕ} (x : Fin 3 → Fin n → ℂ) (i : Fin 3) (e : Fin n) : ℂ := (w i : ℂ) * x i e

theorem scaled_gram {n : ℕ} (x : Fin 3 → Fin n → ℂ) (i j : Fin 3) :
    gram (scaled x i) (scaled x j) = (w i : ℂ) * w j * gram (x i) (x j) := by
  simp only [gram, scaled, map_mul, Complex.conj_ofReal, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  ring

theorem bounds {r : ℝ} {nr nl nc nv : ℕ} (o : Obs r nr nl nc nv)
    (hr : 0 ≤ r) (i j : Fin 3) (hij : w i ≠ w j) :
    ‖gram (o.uL i) (o.uL j) + 1‖ ≤ 2*r / |w i - w j| ∧
    ‖gram (scaled o.uC i) (scaled o.uC j) + 1‖ ≤ (w i*w j)*(2*r) / |w i - w j| := by
  have hh := balance o i j
  have hk := balance' o i j
  simp only [Z, Complex.ofReal_sub, Complex.ofReal_inv] at hh
  simp only [Z, map_add, map_mul, map_sub, map_inv₀, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_sub,
    Complex.ofReal_inv, neg_mul, ← sub_eq_add_neg] at hk
  obtain ⟨hL,hC⟩ := extract (wpos i) (wpos j) hij hh hk
  have hR := gram_norm_le (o.uR i) (o.uR j) r hr (loss o i) (loss o j)
  have hR' : ‖gram (o.uR i) (o.uR j) - ↑r‖ ≤ 2*r := calc
    _ ≤ ‖gram (o.uR i) (o.uR j)‖ + ‖(r:ℂ)‖ := norm_sub_le _ _
    _ ≤ 2*r := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr]; linarith
  rw [scaled_gram, hL,hC]
  simp only [norm_mul, norm_div, Complex.norm_I, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (wpos i), abs_of_pos (wpos j), mul_one]
  constructor
  · simpa [div_eq_mul_inv, mul_comm] using mul_le_mul_of_nonneg_right hR' (inv_nonneg.mpr (abs_nonneg (w i - w j)))
  · rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hR' (mul_pos (wpos i) (wpos j)).le) (abs_nonneg _)

/-- Three small disks incompatible with a single complex Gram coordinate. -/
theorem needTwo {n : ℕ} (x : Fin 3 → Fin n → ℂ) {a b c : ℝ}
    (h01 : ‖gram (x 0) (x 1) + 1‖ ≤ a)
    (h12 : ‖gram (x 1) (x 2) + 1‖ ≤ b)
    (h02 : ‖gram (x 0) (x 2) + 1‖ ≤ c) (hab : a+b<1) (hc : c<1) : 2 ≤ n := by
  by_contra! hn
  let z := gram (x 0) (x 1)
  let y := gram (x 1) (x 2)
  let t := gram (x 0) (x 2)
  have hprod : z*y = t*gram (x 1) (x 1) := by
    dsimp [z,y,t]
    interval_cases n <;> simp [gram] <;> ring
  change ‖z+1‖ ≤ a at h01
  change ‖y+1‖ ≤ b at h12
  change ‖t+1‖ ≤ c at h02
  have ha := (norm_nonneg (z+1)).trans h01
  have hb := (norm_nonneg (y+1)).trans h12
  have hzr := (Complex.re_le_norm (z+1)).trans h01
  have hyr := (Complex.re_le_norm (y+1)).trans h12
  have htr := (Complex.re_le_norm (t+1)).trans h02
  have hzi := (Complex.abs_im_le_norm (z+1)).trans h01
  have hyi := (Complex.abs_im_le_norm (y+1)).trans h12
  simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, add_zero] at hzr hyr htr hzi hyi
  have hz0 : 1-a ≤ -z.re := by linarith
  have hy0 : 1-b ≤ -y.re := by linarith
  have hrr := mul_le_mul hz0 hy0 (by linarith : 0 ≤ 1-b) (by linarith : 0 ≤ -z.re)
  have hii : z.im*y.im ≤ a*b := calc
    _ ≤ |z.im*y.im| := le_abs_self _
    _ = |z.im| * |y.im| := abs_mul _ _
    _ ≤ a*b := mul_le_mul hzi hyi (abs_nonneg _) ha
  have lhs : 0 < (z*y).re := by rw [Complex.mul_re]; nlinarith
  rw [hprod,gram_self, Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero] at lhs
  have hrhs := mul_nonpos_of_nonpos_of_nonneg (by linarith : t.re≤0)
    (by positivity : 0 ≤ ∑ e, ‖x 1 e‖ ^2)
  linarith

/-- Any normalized Kirchhoff realization fitting the three port samples has ≥1 R, ≥2 L and ≥2 C. -/
theorem three_sample_lower {r : ℝ} {nr nl nc nv : ℕ} (o : Obs r nr nl nc nv)
    (hr : 0 < r) (hu : r < 1/6) : 1 ≤ nr ∧ 2 ≤ nl ∧ 2 ≤ nc := by
  have w0 : w 0 = 1/2 := rfl
  have w1 : w 1 = 1 := rfl
  have w2 : w 2 = 2 := rfl
  have h01 := bounds o hr.le 0 1 (by norm_num [w0,w1,w2])
  have h12 := bounds o hr.le 1 2 (by norm_num [w0,w1,w2])
  have h02 := bounds o hr.le 0 2 (by norm_num [w0,w1,w2])
  norm_num [w0, w1, w2, abs_div] at h01 h12 h02
  refine ⟨?_, needTwo o.uL h01.1 h12.1 h02.1 (by linarith) (by linarith),
    needTwo (scaled o.uC) h01.2 h12.2 h02.2 (by linarith) (by linarith)⟩
  by_contra! h
  have hz : nr = 0 := by omega
  subst nr
  have eq := loss o 0
  simp at eq
  linarith

/-- Impedance of a lossless parallel tank with inductance L and capacitance C at a
frequency where its denominator is nonzero, divided by the imaginary unit. -/
def tank (w L C : ℝ) : ℝ := w * L / (1 - w^2 * L * C)

/-- The upper witness consists of one series resistor of value r and two tanks. -/
theorem two_tank_samples (r : ℝ) (i : Fin 3) :
    (r:ℂ) + I * ↑(tank (w i) (7/6) (12/7) + tank (w i) (7/12) (6/7)) = Z r i := by
  fin_cases i <;> norm_num [Z, w, tank, Matrix.cons_val_one]

#print axioms three_sample_lower
#print axioms two_tank_samples
end RFSamples

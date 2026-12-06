import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

namespace RCMoments

/-- The tail of a normalized positive two-exponential step response. -/
noncomputable def tail (a b p t : ℝ) : ℝ :=
  p * Real.exp (-t/a) + (1-p) * Real.exp (-t/b)

/-- Two values of moments before multiplication by k!. -/
noncomputable def moment (a b p : ℝ) (k : ℕ) : ℝ := p*a^k + (1-p)*b^k

/-- Positive component values in the two-capacitor circuit, for a source resistance of 1. -/
theorem positive_components (a b p : ℝ) (ha : 0 < a) (hab : a < b)
    (hp : 0 < p) (hq : p < 1) :
    let z := p*b + (1-p)*a
    0 < a*b/z ∧ 0 < (z-a)*(b-z)/z ∧ 0 < z/((z-a)*(b-z)/z) := by
  dsimp
  have hz₁ : a < p*b+(1-p)*a := by nlinarith [mul_pos hp (sub_pos.mpr hab)]
  have hz₂ : p*b+(1-p)*a < b := by nlinarith [mul_pos (sub_pos.mpr hq) (sub_pos.mpr hab)]
  exact ⟨div_pos (mul_pos ha (lt_trans ha hab)) (lt_trans ha hz₁),
    div_pos (mul_pos (sub_pos.mpr hz₁) (sub_pos.mpr hz₂)) (lt_trans ha hz₁),
    div_pos (lt_trans ha hz₁)
      (div_pos (mul_pos (sub_pos.mpr hz₁) (sub_pos.mpr hz₂)) (lt_trans ha hz₁))⟩

/-- The reciprocal of 1 plus the star admittance equals the desired transfer.
We prove the cross-multiplied identity. -/
theorem star_transfer_identity (a b z s : ℝ) (hz : z ≠ 0) :
    ((1 + s*(a*b/z)) * (1+s*z) + s*((z-a)*(b-z)/z)) =
      (1+s*a)*(1+s*b) := by
  field_simp
  ring

theorem two_pole_obstruction (a : ℝ) (ha : 0 < a) (hsmall : a ≤ 1/2) :
    let b := (3-a)/(1-a)
    let p := (b-1)/(b-a)
    a < b ∧ 0 < p ∧ p < 1 ∧
    moment a b p 1 = moment (1/2) 5 (8/9) 1 ∧
    moment a b p 2 = moment (1/2) 5 (8/9) 2 ∧
    tail a b p (2*a) < 1/2 ∧
    ∀ t : ℝ, 0 ≤ t → t ≤ 1/4 → 1/2 < tail (1/2) 5 (8/9) t := by
  dsimp
  set b : ℝ := (3-a)/(1-a)
  set p : ℝ := (b-1)/(b-a)
  have hd : 0 < 1-a := by linarith
  have hbprod : b*(1-a) = 3-a := by
    change (3-a)/(1-a)*(1-a) = 3-a
    exact div_mul_cancel₀ _ hd.ne'
  have hb : 3 ≤ b := by
    change 3 ≤ (3-a)/(1-a)
    exact (le_div_iff₀ hd).2 (by linarith)
  have hba : 0 < b-a := by linarith
  have hpprod : p*(b-a) = b-1 := by
    change (b-1)/(b-a)*(b-a)=b-1
    exact div_mul_cancel₀ _ hba.ne'
  have hp : 0 < p := div_pos (by linarith) hba
  have hq : p < 1 := (div_lt_one hba).2 (by linarith)
  have hp2 : 2/3 ≤ p := by
    change (2:ℝ)/3 ≤ (b-1)/(b-a)
    rw [le_div_iff₀ hba]
    linarith
  refine ⟨by linarith, hp, hq, ?_, ?_, ?_, ?_⟩
  · norm_num [moment]
    linarith
  · norm_num [moment]
    calc
      p*a^2 + (1-p)*b^2 = (a+b)*(p*a+(1-p)*b)-a*b := by ring
      _ = 3 := by
        have hm : p*a+(1-p)*b = 1 := by linarith
        rw [hm]
        nlinarith
  · have he : Real.exp (-2) < 1/4 := by
      rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
      have ht : 2 < Real.exp 1 := by
        calc (2:ℝ) = 1+1 := by norm_num
          _ < Real.exp 1 := Real.add_one_lt_exp (by norm_num)
      rw [show (2:ℝ) = 1+1 by norm_num, Real.exp_add]
      nlinarith
    have hz : -(2*a)/a = -2 := by field_simp
    have hout : Real.exp (-(2*a)/b) ≤ 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
    rw [tail, hz]
    have h1 := mul_lt_mul_of_pos_left he hp
    have h2 := mul_le_mul_of_nonneg_left hout (by linarith : 0 ≤ 1-p)
    linarith
  · intro t ht ht'
    have he : 1/2 < Real.exp (-(1/2 : ℝ)) := by
      calc
        (1/2 : ℝ) = -(1/2 : ℝ)+1 := by norm_num
        _ < Real.exp (-(1/2 : ℝ)) := Real.add_one_lt_exp (by norm_num)
    have h₁ : Real.exp (-(1/2 : ℝ)) ≤ Real.exp (-t/(1/2 : ℝ)) := by
      apply Real.exp_le_exp.mpr
      linarith
    have h₂ : Real.exp (-(1/2 : ℝ)) ≤ Real.exp (-t/5) := by
      apply Real.exp_le_exp.mpr
      linarith
    have b₁ := mul_le_mul_of_nonneg_left h₁ (by norm_num : (0:ℝ) ≤ 8/9)
    have b₂ := mul_le_mul_of_nonneg_left h₂ (by norm_num : (0:ℝ) ≤ 1-8/9)
    rw [tail]
    linarith

theorem tail_continuous (a b p : ℝ) : Continuous (tail a b p) := by
  unfold tail
  fun_prop

theorem tail_strictAnti {a b p : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hp : 0 < p) (hq : p < 1) : StrictAnti (tail a b p) := by
  intro x y h
  have hx : Real.exp (-y/a) < Real.exp (-x/a) :=
    Real.exp_lt_exp.mpr (div_lt_div_of_pos_right (by linarith) ha)
  have hy : Real.exp (-y/b) < Real.exp (-x/b) :=
    Real.exp_lt_exp.mpr (div_lt_div_of_pos_right (by linarith) hb)
  exact add_lt_add (mul_lt_mul_of_pos_left hx hp) (mul_lt_mul_of_pos_left hy (by linarith))

theorem tail_at_zero (a b p : ℝ) : tail a b p 0 = 1 := by
  simp [tail]

theorem tail_slow_at_five : tail (1/2) 5 (8/9) 5 < 1/2 := by
  have h : Real.exp (-1) < 1/2 := by
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
    have hx := Real.add_one_lt_exp (x := 1) (by norm_num)
    linarith
  simp only [tail]
  have h₁ : Real.exp (-(5:ℝ)/(1/2)) ≤ Real.exp (-1) := by
    apply Real.exp_le_exp.mpr
    norm_num
  have h₂ : Real.exp (-(5:ℝ)/5) = Real.exp (-1) := by norm_num
  rw [h₂]
  calc
    (8/9 : ℝ)*Real.exp (-(5:ℝ)/(1/2))+(1-8/9)*Real.exp (-1) ≤
        (8/9 : ℝ)*Real.exp (-1)+(1-8/9)*Real.exp (-1) :=
      add_le_add_right (mul_le_mul_of_nonneg_left h₁ (by norm_num)) _
    _ = Real.exp (-1) := by ring
    _ < 1/2 := h

/-- The same fixed pair of moments allows arbitrarily large ratios of the exact
    half-amplitude times. All time constants and both weights are positive. -/
theorem fixed_two_moments_unbounded_ratio (L : ℝ) (hL : 0 < L) :
    ∃ a b p tf ts : ℝ,
      0 < a ∧ a < b ∧ 0 < p ∧ p < 1 ∧ 0 < tf ∧
      moment a b p 1 = 1 ∧ moment a b p 2 = 3 ∧
      tail a b p tf = 1/2 ∧ tail (1/2) 5 (8/9) ts = 1/2 ∧ L*tf < ts := by
  let a : ℝ := 1/(8*(L+1))
  have ha : 0 < a := by dsimp [a]; positivity
  have ha_bound : a ≤ 1/2 := by
    dsimp [a]
    apply (div_le_iff₀ (by positivity)).2
    linarith
  have hLa : L*(2*a) < 1/4 := by
    dsimp [a]
    have hd : (0:ℝ) < 8*(L+1) := by positivity
    rw [← mul_div_assoc, ← mul_div_assoc]
    apply (div_lt_iff₀ hd).2
    nlinarith
  let b := (3-a)/(1-a)
  let p := (b-1)/(b-a)
  obtain ⟨hab, hp, hq, h₁, h₂, hfast, hslow⟩ := two_pole_obstruction a ha ha_bound
  have f0 := tail_at_zero a b p
  obtain ⟨tf, htfI, htf⟩ := intermediate_value_Icc' (show (0:ℝ) ≤ 2*a by positivity)
    (tail_continuous a b p).continuousOn (show (1/2:ℝ) ∈ Set.Icc (tail a b p (2*a))
      (tail a b p 0) from ⟨hfast.le, by rw [f0]; norm_num⟩)
  have s0 := tail_at_zero (1/2) 5 (8/9)
  obtain ⟨ts, htsI, hts⟩ := intermediate_value_Icc' (show (0:ℝ) ≤ 5 by norm_num)
    (tail_continuous (1/2) 5 (8/9)).continuousOn
      (show (1/2:ℝ) ∈ Set.Icc (tail (1/2) 5 (8/9) 5) (tail (1/2) 5 (8/9) 0)
        from ⟨tail_slow_at_five.le, by rw [s0]; norm_num⟩)
  have htf_pos : 0 < tf := by
    have hne : tf ≠ 0 := by intro hh; rw [hh, f0] at htf; norm_num at htf
    exact lt_of_le_of_ne htfI.1 hne.symm
  have hts_gt : 1/4 < ts := by
    exact lt_of_not_ge (fun hz => (ne_of_gt (hslow ts htsI.1 hz)) hts)
  refine ⟨a,b,p,tf,ts,ha,hab,hp,hq,htf_pos,?_,?_,htf,hts,?_⟩
  · norm_num [moment] at h₁ ⊢
    exact h₁
  · norm_num [moment] at h₂ ⊢
    exact h₂
  · exact lt_trans (lt_of_le_of_lt (mul_le_mul_of_nonneg_left htfI.2 hL.le) hLa) hts_gt

#print axioms fixed_two_moments_unbounded_ratio
#print axioms two_pole_obstruction
#print axioms star_transfer_identity
end RCMoments

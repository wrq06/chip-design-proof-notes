import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic
namespace RCMomentCriterion
open Finset
private theorem tail_minorant {x t c r : ℝ} (_hx : 0 < x) (hc : 0 < c)
    (hr : 0 ≤ r) (ht : 0 ≤ t) (htc : t ≤ c) :
    (1-t/c)*(2*r*x-(r*x)^2-2*r*c) ≤ Real.exp (-t/x) := by
  have htc' : 0 ≤ 1-t/c := sub_nonneg.mpr ((div_le_one hc).mpr htc)
  by_cases h : x < c
  · have hq : 2*r*x-(r*x)^2-2*r*c ≤ 0 := by
      nlinarith [mul_nonneg hr (sub_nonneg.mpr h.le), sq_nonneg (r*x)]
    exact (mul_nonpos_of_nonneg_of_nonpos htc' hq).trans (Real.exp_pos _).le
  · have hq : 2*r*x-(r*x)^2-2*r*c ≤ 1 := by
      nlinarith [sq_nonneg (r*x-1), mul_nonneg hr hc.le]
    have hfrac : t/x ≤ t/c := div_le_div_of_nonneg_left ht hc (le_of_not_gt h)
    calc
      _ ≤ (1-t/c)*1 := mul_le_mul_of_nonneg_left hq htc'
      _ ≤ -t/x + 1 := by rw [neg_div]; linarith
      _ ≤ _ := Real.add_one_le_exp _
theorem mixed_tail_lower {ι : Type*} (s : Finset ι) (w x : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hx : ∀ i ∈ s, 0 < x i) (hn : ∑ i ∈ s, w i = 1)
    (a b c r t : ℝ) (h₁ : ∑ i ∈ s, w i * x i = a)
    (h₂ : ∑ i ∈ s, w i * (x i)^2 = b)
    (hc : 0 < c) (hr : 0 ≤ r) (ht : 0 ≤ t) (htc : t ≤ c) :
    (1-t/c)*(2*r*a-r^2*b-2*r*c) ≤ ∑ i ∈ s, w i * Real.exp (-t/x i) := by
  have H := sum_le_sum (s:=s) (fun i hi =>
    mul_le_mul_of_nonneg_left (tail_minorant (hx i hi) hc hr ht htc) (hw i hi))
  convert H using 1
  have h : ∀ i ∈ s, w i*((1-t/c)*(2*r*x i-(r*x i)^2-2*r*c)) =
      (1-t/c)*(2*r*(w i*x i)-r^2*(w i*(x i)^2)-2*r*c*w i) := by
    intro i hi
    ring
  rw [sum_congr rfl h, ← mul_sum, sum_sub_distrib, sum_sub_distrib,
      ← mul_sum, ← mul_sum, ← mul_sum, h₁,h₂,hn,mul_one]
theorem positive_uniform_floor {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hgap : b < 2*a^2) :
    ∃ d : ℝ, 0 < d ∧ ∀ (n : ℕ) (w x : Fin n → ℝ),
      (∀ i, 0 ≤ w i) → (∀ i, 0 < x i) → (∑ i, w i) = 1 →
      (∑ i, w i * x i) = a → (∑ i, w i * (x i)^2) = b →
      ∀ t : ℝ, 0 ≤ t → t ≤ d → 1/2 < ∑ i, w i * Real.exp (-t/x i) := by
  let c := (2*a^2-b)/(8*a)
  have hc : 0 < c := div_pos (by linarith) (by positivity)
  let r := a/b
  have hr : 0 < r := div_pos ha hb
  let B := 2*r*a-r^2*b-2*r*c
  have hB : 1/2 < B := by
    have H : B = (2*a^2+b)/(4*b) := by
      dsimp [B,r,c]
      field_simp [ha.ne',hb.ne']
      ring
    rw [H]
    apply (lt_div_iff₀ (by positivity)).2
    nlinarith
  let d := c*((B-1/2)/(2*B))
  have hb' : 0 < B := lt_trans (by norm_num : (0:ℝ)<1/2) hB
  have hd : 0 < d := mul_pos hc (div_pos (by linarith) (by positivity))
  have hdc : d ≤ c := by
    change c * _ ≤ c
    have ht : (B-1/2)/(2*B) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
    simpa using mul_le_mul_of_nonneg_left ht hc.le
  refine ⟨d,hd,?_⟩
  intro n w x hw hx hn h₁ h₂ t ht htd
  have h := mixed_tail_lower univ w x (by simpa using hw) (by simpa using hx) hn
    a b c r t h₁ h₂ hc hr.le ht (htd.trans hdc)
  apply lt_of_lt_of_le _ h
  change 1/2 < (1-t/c)*B
  have ht' : t/c ≤ (B-1/2)/(2*B) :=
    (div_le_iff₀ hc).2 (by simpa only [d, mul_comm] using htd)
  have H := mul_le_mul_of_nonneg_right ht' hb'.le
  have HE : (B-1/2)/(2*B)*B = (B-1/2)/2 := by field_simp; ring
  rw [HE] at H
  linarith
theorem no_uniform_floor {a b : ℝ} (ha : 0 < a) (hg : 2*a^2 ≤ b)
    (t : ℝ) (ht : 0 < t) :
    ∃ x y p : ℝ, 0 < x ∧ x < y ∧ 0 < p ∧ p < 1 ∧
      p*x + (1-p)*y = a ∧ p*x^2+(1-p)*y^2=b ∧
      p*Real.exp (-t/x)+(1-p)*Real.exp (-t/y)<1/2 := by
  have hb : 0 < b := lt_of_lt_of_le (by positivity) hg
  let D := 2*b/a
  have hD : 0 < D := by dsimp [D]; positivity
  let S := Real.exp (-t/D)
  have hS : S < 1 := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_lt_zero.mpr ht) hD)
  let x := min (a/2) (t*(1-S)/2)
  have hx : 0 < x := lt_min (by positivity) (div_pos (mul_pos ht (sub_pos.mpr hS)) (by norm_num))
  have hx₁ : x ≤ a/2 := min_le_left _ _
  have hx₂ : x ≤ t*(1-S)/2 := min_le_right _ _
  have hd : 0 < a-x := by linarith
  let y := (b-a*x)/(a-x)
  have hxy : y*(a-x) = b-a*x := div_mul_cancel₀ _ hd.ne'
  have hay : a < y := (lt_div_iff₀ hd).mpr (by nlinarith [sq_pos_of_pos ha])
  have hxy' : x < y := by linarith
  have hyD : y ≤ D := by
    calc
      y ≤ b/(a-x) := (div_le_div_iff_of_pos_right hd).2
        (by nlinarith [mul_pos ha hx])
      _ ≤ b/(a/2) := div_le_div_of_nonneg_left hb.le (by positivity) (by linarith)
      _ = D := by dsimp [D]; ring
  let p := (y-a)/(y-x)
  have hden : 0 < y-x := sub_pos.mpr hxy'
  have hp₀ : 0 < p := div_pos (sub_pos.mpr hay) hden
  have hp₁ : p < 1 := (div_lt_one hden).2 (by linarith)
  have hpy : p*(y-x) = y-a := div_mul_cancel₀ _ hden.ne'
  have hp₂ : 1/2 ≤ p := by
    have h : 2*a-x ≤ y := (le_div_iff₀ hd).2 (by nlinarith [mul_pos hx hd])
    exact (le_div_iff₀ hden).2 (by linarith)
  have hm₁ : p*x + (1-p)*y = a := by linarith
  have hm₂ : p*x^2 + (1-p)*y^2 = b := by
    calc
      _ = (x+y)*(p*x+(1-p)*y)-x*y := by ring
      _ = _ := by rw [hm₁]; nlinarith
  have htdiv : 0 < t/x := div_pos ht hx
  have hex : Real.exp (-t/x) < x/t := by
    rw [neg_div, Real.exp_neg, ← inv_div t x]
    exact (inv_lt_inv₀ (Real.exp_pos _) htdiv).2
      (lt_of_lt_of_le (by linarith) (Real.add_one_le_exp (t/x)))
  have hex' : Real.exp (-t/x) < 1-S := by
    apply lt_of_lt_of_le hex
    apply (div_le_iff₀ ht).2
    nlinarith [mul_pos ht (sub_pos.mpr hS)]
  have hf : Real.exp (-t/y) ≤ S := by
    apply Real.exp_le_exp.mpr
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left ht.le (lt_trans ha hay) hyD
  have hf₂ : Real.exp (-t/x) ≤ S := by
    apply Real.exp_le_exp.mpr
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left ht.le hx (hxy'.le.trans hyD)
  refine ⟨x,y,p,hx,hxy',hp₀,hp₁,hm₁,hm₂,?_⟩
  have h := mul_le_mul_of_nonneg_left hf (sub_nonneg.mpr hp₁.le)
  nlinarith [mul_nonneg (sub_nonneg.mpr hp₂) (sub_nonneg.mpr hf₂)]
#print axioms mixed_tail_lower
#print axioms positive_uniform_floor
#print axioms no_uniform_floor
def HalfFloor (a b : ℝ) : Prop :=
  ∃ d : ℝ, 0 < d ∧ ∀ (n : ℕ) (w x : Fin n → ℝ),
    (∀ i, 0 ≤ w i) → (∀ i, 0 < x i) → (∑ i, w i) = 1 →
    (∑ i, w i * x i) = a → (∑ i, w i * (x i)^2) = b →
    ∀ t : ℝ, 0 ≤ t → t ≤ d → 1/2 < ∑ i, w i * Real.exp (-t/x i)
theorem halfFloor_iff {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    HalfFloor a b ↔ b < 2*a^2 := by
  refine ⟨?_, positive_uniform_floor ha hb⟩
  rintro ⟨d,hd,hd'⟩
  by_contra! h
  obtain ⟨x,y,p,hx,hxy,hp,hq,h₁,h₂,hf⟩ := no_uniform_floor ha h d hd
  let w : Fin 2 → ℝ := ![p,1-p]
  let z : Fin 2 → ℝ := ![x,y]
  have hw : ∀ i, 0 ≤ w i := by
    intro i
    fin_cases i <;> simp [w] <;> linarith
  have hz : ∀ i, 0 < z i := by
    intro i
    fin_cases i <;> simp [z] <;> linarith
  have H := hd' 2 w z hw hz (by simp [w,Fin.sum_univ_two])
    (by simpa [w,z,Fin.sum_univ_two] using h₁)
    (by simpa [w,z,Fin.sum_univ_two] using h₂) d hd.le (le_refl _)
  simp [w,z,Fin.sum_univ_two] at H
  linarith
#print axioms halfFloor_iff
end RCMomentCriterion

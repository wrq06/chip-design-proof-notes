import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
namespace Routing
def axis (a b c d i j : ℝ) : ℝ := |a-i|+|b-i|+|c-j|+|d-j|+|i-j|
private theorem linearLB (a b c d i j : ℝ) :
    let M := axis a b c d i j
    d-a ≤ M ∧ c-b ≤ M ∧ b-c ≤ M ∧ d-c ≤ M ∧
    (b-a)+(d-c) ≤ M ∧ (a-b)+(c-d) ≤ M := by
  dsimp [axis]
  repeat' constructor
  all_goals linarith only [
    le_abs_self (a-i), neg_le_abs (a-i), le_abs_self (b-i), neg_le_abs (b-i),
    le_abs_self (c-j), neg_le_abs (c-j), le_abs_self (d-j), neg_le_abs (d-j),
    le_abs_self (i-j), neg_le_abs (i-j)]

/-- The three resolved quartet topologies, with arbitrary real branch locations. -/
def realized (W a b H u v c : ℝ) : Prop := ∃ i j k l : ℝ,
  c = axis 0 a b W i j + axis u 0 H v k l ∨
  c = axis 0 b a W i j + axis u H 0 v k l ∨
  c = axis 0 W a b i j + axis u v 0 H k l
def optimal (W a b H u v c : ℝ) := realized W a b H u v c ∧
  ∀ d, realized W a b H u v d → c ≤ d
def clip (D u v : ℝ) := min D (max 0 (u-v))

theorem quartet_optimum (W a b H u v : ℝ)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ W)
    (hu : 0 ≤ u) (hu' : u ≤ H) (hv : 0 ≤ v) (hv' : v ≤ H) :
    optimal W a b H u v (W + H + clip (b-a) u v) := by
  have hd : 0 ≤ b-a := by linarith
  constructor
  · by_cases huv : u ≤ v
    · refine ⟨a,b,u,v,Or.inl ?_⟩
      simp only [axis,clip,sub_self,abs_zero,zero_sub,abs_neg,abs_of_nonneg ha,
        abs_of_nonneg hu,abs_of_nonneg (show 0 ≤ W-b by linarith),
        abs_of_nonneg (show 0 ≤ H-v by linarith),
        abs_of_nonpos (show a-b ≤ 0 by linarith),abs_of_nonpos (show u-v ≤ 0 by linarith),
        max_eq_left (show u-v ≤ 0 by linarith),min_eq_right hd]
      linarith
    · have ht : 0 ≤ u-v := by linarith
      by_cases hsmall : u-v ≤ b-a
      · refine ⟨a,b,v,v,Or.inl ?_⟩
        simp only [axis,clip,sub_self,abs_zero,zero_sub,abs_neg,abs_of_nonneg ha,
          abs_of_nonneg hv,abs_of_nonneg ht,abs_of_nonneg (show 0 ≤ W-b by linarith),
          abs_of_nonneg (show 0 ≤ H-v by linarith),
          abs_of_nonpos (show a-b ≤ 0 by linarith),max_eq_right ht,min_eq_right hsmall]
        linarith
      · refine ⟨a,a,u,v,Or.inr (Or.inl ?_)⟩
        simp only [axis,clip,sub_self,abs_zero,zero_sub,abs_neg,abs_of_nonneg ha,
          abs_of_nonneg hv,abs_of_nonneg ht,abs_of_nonneg hd,
          abs_of_nonneg (show 0 ≤ W-a by linarith),abs_of_nonneg (show 0 ≤ H-u by linarith),
          max_eq_right ht,min_eq_left (show b-a ≤ u-v by linarith)]
        linarith
  · rintro d ⟨i,j,k,l,h|h|h⟩
    · have x := (linearLB 0 a b W i j).1
      have p := (linearLB u 0 H v k l).2.1
      have q := (linearLB u 0 H v k l).2.2.2.2.2
      have m : max 0 (u-v) ≤ axis u 0 H v k l - H := max_le (by linarith) (by linarith)
      have z := min_le_right (b-a) (max 0 (u-v))
      unfold clip; linarith
    · have x := (linearLB 0 b a W i j).2.2.2.2.1
      have y := (linearLB u H 0 v k l).2.2.1
      have z := min_le_left (b-a) (max 0 (u-v))
      unfold clip; linarith
    · have x := (linearLB 0 W a b i j).2.2.2.2.1
      have y := (linearLB u v 0 H k l).2.2.2.1
      have z := min_le_left (b-a) (max 0 (u-v))
      unfold clip; linarith

def hinge (r : ℝ) := max 0 r
def defect (D u U v V : ℝ) := clip D u v + clip D U V - clip D u V - clip D U v
private theorem convex_hinge (u U v V : ℝ) (hu : u ≤ U) (hv : v ≤ V) :
    hinge (u-v) + hinge (U-V) ≤ hinge (u-V) + hinge (U-v) := by
  simp only [hinge,max_def]; split_ifs <;> linarith
private theorem clip_repr (D u v : ℝ) (h : 0 ≤ D) :
    clip D u v = hinge (u-v) - hinge (u-v-D) := by
  simp only [hinge,clip,max_def,min_def]; split_ifs <;> linarith
def maxDefect (D H : ℝ) := min D (max 0 (H-D))
theorem defect_upper (D H u U v V : ℝ) (hD : 0 ≤ D) (hu : u ≤ U)
    (hv : v ≤ V) (hU : U ≤ H) (hv0 : 0 ≤ v) :
    defect D u U v V ≤ maxDefect D H := by
  have mon : clip D u v ≤ clip D U v :=
    min_le_min_left _ (max_le_max_left _ (by linarith))
  have cap : clip D U V ≤ D := min_le_left _ _
  have pos : 0 ≤ clip D u V := le_min hD (le_max_left _ _)
  apply le_min
  · unfold defect; linarith
  · have t := convex_hinge u U v V hu hv
    have h1 : hinge (u-v-D) ≥ 0 := le_max_left _ _
    have h2 : hinge (U-v-D) ≤ max 0 (H-D) := max_le_max_left _ (by linarith)
    have h3 : hinge (u-V-D) ≤ hinge (U-V-D) := max_le_max_left _ (by linarith)
    simp only [defect,clip_repr D _ _ hD]
    linarith
theorem defect_attained (D H : ℝ) (hD : 0 ≤ D) (hH : 0 ≤ H) :
    ∃ u U v V : ℝ, 0 ≤ u ∧ u ≤ U ∧ U ≤ H ∧ 0 ≤ v ∧ v ≤ V ∧ V ≤ H ∧
      defect D u U v V = maxDefect D H := by
  by_cases small : D ≤ H
  · let e := min D (H-D)
    have he : 0 ≤ e := le_min hD (by linarith)
    have heD : e ≤ D := min_le_left _ _
    have heH : e ≤ H-D := min_le_right _ _
    have c1 : clip D D 0 = D := by simp [clip,max_eq_right hD]
    have c2 : clip D (D+e) e = D := by simp [clip,max_eq_right hD]
    have c3 : clip D D e = D-e := by
      simp [clip, max_eq_right (show 0 ≤ D-e by linarith), min_eq_right (show D-e ≤ D by linarith)]
    have c4 : clip D (D+e) 0 = D := by
      simp [clip, max_eq_right (show 0 ≤ D+e by linarith), min_eq_left (show D ≤ D+e by linarith)]
    refine ⟨D,D+e,0,e,hD,by linarith,by linarith,by linarith,he,by linarith,?_⟩
    rw [defect,c1,c2,c3,c4,maxDefect,max_eq_right (show 0 ≤ H-D by linarith)]
    change D+D-(D-e)-D=e; linarith
  · refine ⟨0,0,0,0,by linarith,by linarith,hH,by linarith,by linarith,hH,?_⟩
    simp [defect,maxDefect,max_eq_left (show H-D ≤ 0 by linarith),min_eq_right hD]
theorem monge_iff (D H : ℝ) (hD : 0 ≤ D) (hH : 0 ≤ H) :
    (∀ u U v V : ℝ, 0 ≤ u → u ≤ U → U ≤ H → 0 ≤ v → v ≤ V → V ≤ H →
      defect D u U v V ≤ 0) ↔ D = 0 ∨ H ≤ D := by
  constructor
  · intro allM
    obtain ⟨u,U,v,V,h0,hu,hU,h1,hv,hV,hE⟩ := defect_attained D H hD hH
    have q := allM u U v V h0 hu hU h1 hv hV
    rw [hE,maxDefect,min_le_iff] at q
    rcases q with h | h
    · left; linarith
    · right; have j := le_max_right 0 (H-D); linarith
  · intro crit u U v V _ hu hU hv0 hv _
    have q := defect_upper D H u U v V hD hu hv hU hv0
    rcases crit with h | h
    · unfold maxDefect at q
      exact q.trans ((min_le_left _ _).trans h.le)
    · simpa [maxDefect,max_eq_left (show H-D ≤ 0 by linarith),min_eq_right hD] using q

#print axioms quartet_optimum
#print axioms defect_upper
#print axioms defect_attained
#print axioms monge_iff
end Routing


namespace Routing
/-- A two-direction, possibly saturated linear port-transfer penalty. -/
def stepCost (p q u v : ℝ) := clip p u v + clip q v u
private theorem clipTriangle (p r u t v : ℝ) (hp : 0 ≤ p) (hr : 0 ≤ r) :
    clip (min p r) u v ≤ clip p u t + clip r t v := by
  have h := le_max_right (0:ℝ) (u-t)
  have k := le_max_right (0:ℝ) (t-v)
  have z := le_max_left (0:ℝ) (u-t)
  have w := le_max_left (0:ℝ) (t-v)
  by_cases a : p ≤ max 0 (u-t)
  · have c := (min_le_left (min p r) (max 0 (u-v))).trans (min_le_left p r)
    have e := le_min hr w
    simpa only [clip,min_eq_left a] using (show min (min p r) (max 0 (u-v)) ≤ p + min r (max 0 (t-v)) by linarith)
  · by_cases b : r ≤ max 0 (t-v)
    · have c := (min_le_left (min p r) (max 0 (u-v))).trans (min_le_right p r)
      have e := le_min hp z
      simpa only [clip,min_eq_left b] using (show min (min p r) (max 0 (u-v)) ≤ min p (max 0 (u-t)) + r by linarith)
    · have c := min_le_right (min p r) (max 0 (u-v))
      have e : max 0 (u-v) ≤ max 0 (u-t) + max 0 (t-v) := max_le (by linarith) (by linarith)
      simp only [clip,min_eq_right (le_of_not_ge a),min_eq_right (le_of_not_ge b)]
      linarith
private theorem split_lower (p q r s u t v : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hr : 0 ≤ r) (hs : 0 ≤ s) : stepCost (min p r) (min q s) u v ≤
      stepCost p q u t + stepCost r s t v := by
  unfold stepCost
  have h := clipTriangle s q v t u hs hq
  rw [min_comm s q] at h
  linarith only [clipTriangle p r u t v hp hr,h]
private theorem step_self (p q u : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    stepCost p q u u = 0 := by simp [stepCost,clip,min_eq_right hp,min_eq_right hq]
private theorem two_choice (p q r s u v : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hr : 0 ≤ r) (hs : 0 ≤ s) : stepCost (min p r) (min q s) u v =
       min (stepCost p q u v) (stepCost r s u v) := by
  by_cases h : u ≤ v
  · simp only [stepCost,clip, max_eq_left (show u-v ≤ 0 by linarith),
      min_eq_right hp,min_eq_right hr,min_eq_right (le_min hp hr),zero_add]
    simp only [min_assoc, min_left_comm,min_comm,min_self]
  · simp only [stepCost,clip, max_eq_left (show v-u ≤ 0 by linarith),
      min_eq_right hq,min_eq_right hs,min_eq_right (le_min hq hs),add_zero]
    simp only [min_assoc, min_left_comm,min_comm,min_self]

inductive Chain where
| block (p q : ℝ)
| next (previous : Chain) (p q : ℝ)
def Chain.cap : Chain → ℝ × ℝ
| .block p q => (p,q)
| .next c p q => (min c.cap.1 p, min c.cap.2 q)
def Chain.valid : Chain → Prop
| .block p q => 0 ≤ p ∧ 0 ≤ q
| .next c p q => c.valid ∧ 0 ≤ p ∧ 0 ≤ q
private theorem cap_nonneg (c : Chain) (h : c.valid) : 0 ≤ c.cap.1 ∧ 0 ≤ c.cap.2 := by
  induction c with
  | block p q => exact h
  | next c p q ih => exact ⟨le_min (ih h.1).1 h.2.1,le_min (ih h.1).2 h.2.2⟩
def costRealized (H : ℝ) : Chain → ℝ → ℝ → ℝ → Prop
| .block p q,u,v,c => c = stepCost p q u v
| .next C p q,u,v,c => ∃ t e, 0 ≤ t ∧ t ≤ H ∧ costRealized H C u t e ∧ c=e+stepCost p q t v

theorem serial_optimum (H : ℝ) (c : Chain) (h : c.valid) (u v : ℝ)
    (hu : 0 ≤ u) (hu' : u ≤ H) (hv : 0 ≤ v) (hv' : v ≤ H) :
    let k := stepCost c.cap.1 c.cap.2 u v
    costRealized H c u v k ∧ ∀ z, costRealized H c u v z → k ≤ z := by
  induction c generalizing u v with
  | block p q => exact ⟨rfl, fun z hz => le_of_eq hz.symm⟩
  | next c p q ih =>
    obtain ⟨h1,h2,h3⟩ := h
    obtain ⟨hp,hq⟩ := cap_nonneg c h1
    constructor
    · change costRealized H (.next c p q) u v (stepCost (min c.cap.1 p) (min c.cap.2 q) u v)
      rw [two_choice _ _ _ _ _ _ hp hq h2 h3]
      by_cases hL : stepCost c.cap.1 c.cap.2 u v ≤ stepCost p q u v
      · refine ⟨v,_,hv,hv',(ih h1 u v hu hu' hv hv').1,?_⟩
        rw [min_eq_left hL,step_self p q v h2 h3,add_zero]
      · refine ⟨u,_,hu,hu',(ih h1 u u hu hu' hu hu').1,?_⟩
        rw [min_eq_right (le_of_not_ge hL),step_self _ _ u hp hq,zero_add]
    · rintro z ⟨t,e,ht,ht',he,rfl⟩
      exact (split_lower _ _ _ _ _ _ _ hp hq h2 h3).trans (add_le_add_right ((ih h1 u t hu hu' ht ht').2 e he) _)
#print axioms serial_optimum
end Routing


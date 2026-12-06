import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.EquivFin
namespace SteinerSix
open Finset BigOperators

/-- A maximum-weight distinct representative for each bin dominates every unused
row in every bin. No assumptions on signs are needed. -/
theorem max_assignment_dominates {J T : Type*} [Fintype J] [Fintype T]
    (p : T → J → ℝ) (e : J ↪ T) :
    ∃ a : J → T, Function.Injective a ∧
      ∀ u, (∀ j, a j ≠ u) → ∀ j, p u j ≤ p (a j) j := by
  classical
  let S := (univ : Finset (J → T)).filter Function.Injective
  let score (a : J → T) := ∑ j, p (a j) j
  have hS : S.Nonempty := ⟨e, by simp [S, e.injective]⟩
  obtain ⟨a, ha, hmax⟩ := S.exists_max_image score hS
  have ia : Function.Injective a := by simpa [S] using ha
  refine ⟨a, ia, ?_⟩
  intro u hu j
  let b : J → T := fun k => if k = j then u else a k
  have ib : Function.Injective b := by
    intro k l h
    by_cases hk : k = j <;> by_cases hl : l = j
    · exact hk.trans hl.symm
    · exact (hu l (by simpa [b,hk,hl] using h.symm)).elim
    · exact (hu k (by simpa [b,hk,hl] using h)).elim
    · exact ia (by simpa [b,hk,hl] using h)
  have hb := hmax b (by simp [S,ib])
  dsimp [score] at hb
  have hj : j ∈ (univ : Finset J) := mem_univ j
  have hh := sum_erase_add univ (fun k => p (b k) k) hj
  have ha' := sum_erase_add univ (fun k => p (a k) k) hj
  have he : (∑ k ∈ univ.erase j, p (b k) k) = ∑ k ∈ univ.erase j, p (a k) k := by
    apply sum_congr rfl
    intro k hk
    simp [b,ne_of_mem_erase hk]
  rw [he] at hh
  simp [b] at hh
  linarith

/-- Absolute-value bound used for the eight-terminal double-star. -/
theorem shifted_abs_six (x : Fin 6 → ℝ) (δ : ℝ) (hδ : 0 ≤ δ)
    (hx : ∑ j, x j = -δ) :
    ∑ j, (|x j| - |x j + δ/2|) ≤ 2*δ := by
  classical
  by_cases H : ∃ i, 0 ≤ x i
  · obtain ⟨i, hi⟩ := H
    have point (j : Fin 6) : |x j| - |x j + δ/2| ≤ δ/2 := by
      have k := abs_sub_abs_le_abs_sub (x j) (x j+δ/2)
      have subeq : x j - (x j+δ/2) = -(δ/2) := by ring
      rw [subeq,abs_neg,abs_of_nonneg (by linarith : 0 ≤ δ/2)] at k
      exact k
    have hp := sum_le_sum (s := (univ : Finset (Fin 6)).erase i)
      (fun j _ => point j)
    have hcard : ((univ : Finset (Fin 6)).erase i).card = 5 := by
      rw [card_erase_of_mem (mem_univ i)]
      simp
    rw [sum_const,hcard,nsmul_eq_mul] at hp
    norm_num only [Nat.cast_ofNat] at hp
    have he := sum_erase_add univ (fun j => |x j| - |x j + δ/2|) (mem_univ i)
    simp only [abs_of_nonneg hi, abs_of_nonneg (by linarith : 0 ≤ x i + δ/2)] at he
    linarith
  · push_neg at H
    have he : (∑ j, |x j|) = δ := by
      calc
        (∑ j, |x j|) = ∑ j, -x j := by
          apply sum_congr rfl
          intro j _
          exact abs_of_neg (H j)
        _ = δ := by rw [sum_neg_distrib,hx,neg_neg]
    have he' : (∑ j, (x j+δ/2)) = 2*δ := by
      rw [sum_add_distrib,hx,sum_const,nsmul_eq_mul]
      simp
      ring
    have ht := abs_sum_le_sum_abs (fun j => x j+δ/2) univ
    rw [he',abs_of_nonneg (by linarith : 0 ≤ 2*δ)] at ht
    rw [sum_sub_distrib,he]
    linarith

end SteinerSix
#print axioms SteinerSix.max_assignment_dominates
#print axioms SteinerSix.shifted_abs_six
namespace SteinerSix
open Finset BigOperators

/-- Total length of the six leaf-to-center edges and the center-to-center
edge, each estimated from the componentwise matching guarantee. -/
theorem double_star_bound (r u v : Fin 6 → ℝ) (a b R : ℝ)
    (ha : ∑ j, u j = a) (hb : ∑ j, v j = b)
    (hab : a ≤ b) (hbR : b ≤ R) (hr : ∀ j, r j ≤ R) :
    (∑ j, |u j - v j|) +
      (∑ j, min (r j + a - 2*u j) (r j + b - 2*v j)) ≤ 10*R := by
  let δ := b-a
  have hδ : 0 ≤ δ := sub_nonneg.mpr hab
  have hx : (∑ j, (u j-v j)) = -δ := by
    rw [sum_sub_distrib,ha,hb]
    dsimp [δ]
    ring
  have hs := shifted_abs_six (fun j => u j-v j) δ hδ hx
  change (∑ j, (|u j - v j| - |u j - v j + δ/2|)) ≤ 2*δ at hs
  rw [sum_sub_distrib] at hs
  have hmin (j : Fin 6) :
      min (r j + a - 2*u j) (r j + b - 2*v j)
       = r j+a/2+b/2-u j-v j-|u j-v j+δ/2| := by
    have he : r j+a-2*u j - (r j+b-2*v j) = -2*(u j-v j+δ/2) := by
      dsimp [δ]
      ring
    by_cases h : r j+a-2*u j ≤ r j+b-2*v j
    · rw [min_eq_left h,abs_of_nonneg]
      · dsimp [δ]; ring
      · linarith only [h,he]
    · have h' : r j+b-2*v j ≤ r j+a-2*u j := by linarith only [h]
      rw [min_eq_right h',abs_of_nonpos]
      · dsimp [δ]; ring
      · linarith only [h',he]
  simp only [hmin,sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul]
  rw [ha,hb]
  have hR := sum_le_sum (s := (univ : Finset (Fin 6))) (fun j _ => hr j)
  rw [sum_const,nsmul_eq_mul] at hR
  simp only [card_univ,Fintype.card_fin,Nat.cast_ofNat] at hR ⊢
  dsimp [δ] at hs ⊢
  linarith

theorem one_star_bound (r u : Fin 6 → ℝ) (a R : ℝ)
    (ha : ∑ j, u j = a) (haR : a ≤ R) (hr : ∀ j, r j ≤ R) :
    (∑ j, (r j + a - 2*u j)) ≤ 10*R := by
  simp_rw [sum_sub_distrib,sum_add_distrib,sum_const,← mul_sum,nsmul_eq_mul]
  rw [ha]
  have hR := sum_le_sum (s := (univ : Finset (Fin 6))) (fun j _ => hr j)
  rw [sum_const,nsmul_eq_mul] at hR
  simp only [card_univ,Fintype.card_fin,Nat.cast_ofNat] at hR ⊢
  linarith

end SteinerSix
#print axioms SteinerSix.double_star_bound
#print axioms SteinerSix.one_star_bound

namespace SteinerSix
open Finset BigOperators

abbrev Vec3 := Fin 3 → ℝ
def signed (x : Vec3) (j : Fin 6) : ℝ :=
  Fin.addCases (m := 3) (n := 3) (motive := fun _ => ℝ) (fun j : Fin 3 => max (x j) 0) (fun j : Fin 3 => max (-x j) 0) j

def radius (u : Vec3) : ℝ := ∑ j, signed u j
def mdist (u v : Vec3) : ℝ := ∑ j, |u j - v j|

theorem signed_nonneg (u : Vec3) (j : Fin 6) : 0 ≤ signed u j := by
  refine Fin.addCases (m := 3) (n := 3) (fun k => ?_) (fun k => ?_) j
  · simp [signed]
  · simp only [signed,Fin.addCases_right,le_max_right]

theorem mdist_as_rays (u v : Vec3) :
    mdist u v = ∑ j, |signed u j - signed v j| := by
  rw [mdist,Fin.sum_univ_add (a := 3) (b := 3),←sum_add_distrib]
  apply sum_congr rfl
  intro j _
  simp only [signed,Fin.addCases_left,Fin.addCases_right]
  generalize u j = x
  generalize v j = y
  by_cases hx : 0 ≤ x
  · by_cases hy : 0 ≤ y
    · simp [max_eq_left hx,max_eq_left hy,max_eq_right (by linarith only [hx] : -x ≤ 0),
        max_eq_right (by linarith only [hy] : -y ≤ 0)]
    · have hy' : y ≤ 0 := by linarith only [hy]
      rw [max_eq_left hx,max_eq_right hy',max_eq_right (by linarith only [hx] : -x ≤ 0),
        max_eq_left (by linarith only [hy'] : 0 ≤ -y),sub_zero,
        abs_of_nonneg hx,zero_sub,neg_neg,abs_of_nonpos hy',
        abs_of_nonneg (by linarith only [hx,hy'] : 0 ≤ x-y)]
      ring
  · have hx' : x ≤ 0 := by linarith only [hx]
    by_cases hy : 0 ≤ y
    · rw [max_eq_right hx',max_eq_left hy,max_eq_left (by linarith only [hx'] : 0 ≤ -x),
        max_eq_right (by linarith only [hy] : -y ≤ 0),sub_zero,
        abs_of_nonneg (by linarith only [hx'] : 0 ≤ -x),zero_sub,abs_neg,abs_of_nonneg hy,
        abs_of_nonpos (by linarith only [hx',hy] : x-y ≤ 0)]
      ring
    · have hy' : y ≤ 0 := by linarith only [hy]
      simp only [max_eq_right hx',max_eq_right hy',
        max_eq_left (by linarith only [hx'] : 0 ≤ -x),max_eq_left (by linarith only [hy'] : 0 ≤ -y),
        sub_self,abs_zero,zero_add]
      rw [show -x- -y = -(x-y) by ring,abs_neg]

theorem radius_mdist (u : Vec3) : radius u = mdist u (fun _ => 0) := by
  rw [mdist_as_rays,radius]
  apply sum_congr rfl
  intro j _
  have z : signed (fun _ => 0) j = 0 := by
    refine Fin.addCases (m := 3) (n := 3) (fun k => ?_) (fun k => ?_) j
    · simp only [signed,Fin.addCases_left,max_self]
    · change signed (fun _ => 0) (Fin.natAdd 3 k) = 0
      simp only [signed,Fin.addCases_right,neg_zero,max_self]
  simp [z,abs_of_nonneg (signed_nonneg u j)]

theorem mdist_self (u : Vec3) : mdist u u = 0 := by simp [mdist]

theorem mdist_swap (u v : Vec3) : mdist u v = mdist v u := by
  apply sum_congr rfl
  intro j _
  exact abs_sub_comm _ _

theorem ray_dominated_edge (u v : Vec3) (j : Fin 6) (hd : signed v j ≤ signed u j) :
    mdist u v ≤ radius u + radius v - 2*signed v j := by
  have point (k : Fin 6) : |signed u k - signed v k| ≤ signed u k + signed v k := by
    simpa [abs_of_nonneg (signed_nonneg u k),abs_of_nonpos (neg_nonpos.mpr (signed_nonneg v k))] using
      abs_sub_le (signed u k) 0 (signed v k)
  classical
  have h1 := sum_erase_add univ (fun k => |signed u k - signed v k|) (mem_univ j)
  have h2 := sum_erase_add univ (fun k => signed u k + signed v k) (mem_univ j)
  have h3 := sum_le_sum (s := (univ : Finset (Fin 6)).erase j) (fun k _ => point k)
  rw [mdist_as_rays,radius,radius,←h1,←sum_add_distrib,←h2]
  simp only [abs_of_nonneg (sub_nonneg.mpr hd)]
  linarith

end SteinerSix

namespace SteinerSix
open Finset BigOperators
variable {T : Type*} [Fintype T]

/-- Terminal-only tree certificate: the nonroot vertices specify their parent,
and every vertex reaches the root in at most two parent steps. Its length is
the sum over all parent edges (the root contributes zero). -/
def HasShallowTree (P : T → Vec3) (B : ℝ) : Prop :=
  ∃ (root : T) (parent : T → T), parent root = root ∧
    (∀ t, parent (parent t) = root) ∧
    (∑ t, mdist (P t) (P (parent t))) ≤ B

private theorem assignment_for (P : T → Vec3) (hn : 6 ≤ Fintype.card T) :
    ∃ a : Fin 6 → T, Function.Injective a ∧
      ∀ u, (∀ j, a j ≠ u) → ∀ j, signed (P u) j ≤ signed (P (a j)) j := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin 6) ≤ Fintype.card T by simpa using hn)
  exact max_assignment_dominates (fun v j => signed (P v) j) e

theorem seven_radius (P : T → Vec3) (R : ℝ) (hr : ∀ t, radius (P t) ≤ R)
    (hN : Fintype.card T = 7) : HasShallowTree P (10*R) := by
  classical
  obtain ⟨a, ha, hd⟩ := assignment_for P (by omega)
  let S := univ.image a
  let U := (univ : Finset T) \ S
  have hS : S.card = 6 := by
    simp [S,card_image_of_injective univ ha]
  have hu₁ : U.card = 1 := by
    simp [U,card_sdiff (subset_univ S),hN,hS]
  obtain ⟨u, hu⟩ := card_eq_one.mp hu₁
  have ua (j : Fin 6) : a j ≠ u := by
    intro he
    have hm : u ∈ U := by simp [hu]
    have hs : u ∈ S := mem_image.mpr ⟨j, mem_univ _, he⟩
    exact (mem_sdiff.mp hm).2 hs
  let wf (t : T) := mdist (P t) (P u)
  refine ⟨u,fun _ => u,rfl,fun _ => rfl,?_⟩
  change (∑ t, wf t) ≤ _
  have hsplit : S ∪ U = univ := union_sdiff_of_subset (subset_univ _)
  have hdisj : Disjoint S U := by
    apply disjoint_left.mpr
    intro k hk hs
    exact (mem_sdiff.mp hs).2 hk
  rw [←hsplit,sum_union hdisj,hu,sum_singleton,show wf u = 0 by simp [wf,mdist_self],
      add_zero,show (∑ t ∈ S, wf t) = ∑ j, wf (a j) by exact sum_image (fun _ _ _ _ he => ha he)]
  exact (sum_le_sum (fun j _ => ray_dominated_edge _ _ j (hd u ua j))).trans
      (one_star_bound _ _ _ _ rfl (hr u) (fun j => hr (a j)))

private theorem double_tree_of_assignment [DecidableEq T] (P : T → Vec3) (R : ℝ)
    (hr : ∀ t, radius (P t) ≤ R) (a : Fin 6 → T) (ha : Function.Injective a)
    (hd : ∀ u, (∀ j, a j ≠ u) → ∀ j, signed (P u) j ≤ signed (P (a j)) j)
    (u v : T) (uv : u ≠ v) (horder : radius (P u) ≤ radius (P v))
    (hu : (univ : Finset T) \ univ.image a = {u,v}) :
    HasShallowTree P (10*R) := by
  classical
  let S : Finset T := univ.image a
  let U := (univ : Finset T) \ S
  have hsplit : S ∪ U = univ := union_sdiff_of_subset (subset_univ _)
  have hdisj : Disjoint S U := by
    apply disjoint_left.mpr
    intro k hk hs
    exact (mem_sdiff.mp hs).2 hk
  have ua (j : Fin 6) : a j ≠ u := by
    intro he
    have hm : u ∈ U := by change u ∈ univ \ univ.image a; simp [hu]
    have hs : u ∈ S := mem_image.mpr ⟨j, mem_univ _, he⟩
    exact (mem_sdiff.mp hm).2 hs
  have va (j : Fin 6) : a j ≠ v := by
    intro he
    have hm : v ∈ U := by change v ∈ univ \ univ.image a; simp [hu]
    have hs : v ∈ S := mem_image.mpr ⟨j, mem_univ _, he⟩
    exact (mem_sdiff.mp hm).2 hs
  let f (t : T) := if t = u ∨ t = v then u else
    if mdist (P t) (P u) ≤ mdist (P t) (P v) then u else v
  have fu : f u = u := by simp [f]
  have fv : f v = u := by simp [f]
  have fuf (t : T) : f t = u ∨ f t = v := by
    dsimp [f]
    split
    · exact Or.inl rfl
    · split
      · exact Or.inl rfl
      · exact Or.inr rfl
  have ff (t : T) : f (f t) = u := by
    obtain h | h := fuf t <;> rw [h]
    · exact fu
    · exact fv
  refine ⟨u,f,fu,ff,?_⟩
  let w (t : T) := mdist (P t) (P (f t))
  change (∑ t, w t) ≤ _
  rw [←hsplit, sum_union hdisj, show U = {u,v} from hu,
    sum_insert (by simpa using uv),sum_singleton,
    show w u = 0 by simp [w,fu,mdist_self],
    show w v = mdist (P u) (P v) by simp only [w,fv]; exact mdist_swap _ _,
    zero_add,show (∑ t ∈ S, w t) = ∑ j, w (a j) by exact sum_image (fun _ _ _ _ he => ha he),
    add_comm,mdist_as_rays]
  have hp (j : Fin 6) : w (a j) ≤ min
      (radius (P (a j)) + radius (P u) - 2*signed (P u) j)
      (radius (P (a j)) + radius (P v) - 2*signed (P v) j) := by
    have h1 := ray_dominated_edge _ _ j (hd u ua j)
    have h2 := ray_dominated_edge _ _ j (hd v va j)
    have h3 : w (a j) = min (mdist (P (a j)) (P u)) (mdist (P (a j)) (P v)) := by
      simp only [f,w,ua j,va j,or_self,if_false]
      split
      · rename_i h
        rw [min_eq_left h]
      · rename_i h
        rw [min_eq_right (le_of_not_ge h)]
    rw [h3]
    exact min_le_min h1 h2
  refine add_le_add_left (sum_le_sum (fun j _ => hp j)) _ |>.trans ?_
  exact double_star_bound (fun j => radius (P (a j))) (signed (P u)) (signed (P v))
    _ _ _ rfl rfl horder (hr v) (fun j => hr (a j))

theorem eight_radius (P : T → Vec3) (R : ℝ) (hr : ∀ t, radius (P t) ≤ R)
    (hN : Fintype.card T = 8) : HasShallowTree P (10*R) := by
  classical
  obtain ⟨a, ha, hd⟩ := assignment_for P (by omega)
  let S := univ.image a
  let U := (univ : Finset T) \ S
  have hS : S.card = 6 := by
    simp [S,card_image_of_injective univ ha]
  have hu₂ : U.card = 2 := by
    simp [U,card_sdiff (subset_univ S),hN,hS]
  obtain ⟨u,v, uv, huv⟩ := card_eq_two.mp hu₂
  obtain h | h := le_total (radius (P u)) (radius (P v))
  · exact double_tree_of_assignment P R hr a ha hd u v uv h huv
  · apply double_tree_of_assignment P R hr a ha hd v u uv.symm h
    change U = {v,u}
    rw [huv]
    ext t
    simp [or_comm]

end SteinerSix
#print axioms SteinerSix.seven_radius
#print axioms SteinerSix.eight_radius


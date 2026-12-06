import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic

open Finset Polynomial

namespace RCMoments

variable {F : Type*} [Field F] {ι : Type*} [DecidableEq ι]

/-- Ordered nodes can use the signs of the barycentric weights to split an
annihilating signed measure into two different low-moment-matching measures. -/
theorem barycentric_annihilates (s : Finset ι) (v : ι → F) (hv : Set.InjOn v s)
    (k : ℕ) (hk : k < s.card - 1) :
    ∑ i ∈ s, v i ^ k * Lagrange.nodalWeight s v i = 0 := by
  have hd : (X ^ k : F[X]).degree < (s.card : WithBot ℕ) := by
    rw [degree_X_pow]
    exact_mod_cast (show k < s.card by omega)
  have hid := Lagrange.eq_interpolate hv hd
  let n := s.card - 1
  have hc := congrArg (fun f : F[X] => f.coeff n) hid
  change (X ^ k : F[X]).coeff n =
    (Lagrange.interpolate s v (fun i => (X ^ k : F[X]).eval (v i))).coeff n at hc
  simp only [coeff_X_pow, if_neg (show n ≠ k by dsimp [n]; omega), Lagrange.interpolate_apply,
    eval_pow, eval_X, finset_sum_coeff, coeff_C_mul] at hc
  rw [hc]
  refine sum_congr rfl fun i hi => ?_
  congr 1
  rw [Lagrange.basis_eq_prod_sub_inv_mul_nodal_div hi,
    ← Lagrange.nodal_erase_eq_nodal_div hi, coeff_C_mul]
  have hmonic : (Lagrange.nodal (s.erase i) v).Monic := by
    rw [Lagrange.nodal]
    exact monic_prod_of_monic _ _ fun j _ => monic_X_sub_C _
  have hn : n = (Lagrange.nodal (s.erase i) v).natDegree := by
    simp [n, card_erase_of_mem hi]
  rw [hn, coeff_natDegree, hmonic.leadingCoeff, mul_one]

#print axioms barycentric_annihilates
end RCMoments

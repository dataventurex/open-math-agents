import OMAStatements.S_mo_466820
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_466820.main := by
  refine fun X => ⟨fun h => ⟨X 1, fun t ht => ?_⟩, fun ⟨c, hc⟩ t ht => ?_⟩
  · have hY : ∀ t : ℝ, 0 < t → HasDerivAt (fun t => t * X t) 0 t := fun t ht =>
      ((hasDerivAt_id t).mul (h t ht)).congr_deriv (by simp; field_simp; ring)
    have := isOpen_Ioi.is_const_of_deriv_eq_zero (f := fun t => t * X t) isPreconnected_Ioi
      (fun x hx => (hY x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => (hY x hx).deriv) ht (one_pos : (0 : ℝ) < 1)
    beta_reduce at this
    rw [eq_div_iff ht.ne']
    linear_combination this
  · exact (((hasDerivAt_inv ht.ne').const_mul c).congr_deriv (by rw [hc t ht]; ring)).congr_of_eventuallyEq
      ((eventually_gt_nhds ht).mono fun s hs => by rw [hc s hs, div_eq_mul_inv])

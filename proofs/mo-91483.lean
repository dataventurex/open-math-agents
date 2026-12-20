import OMAStatements.S_mo_91483
import Mathlib
-- Credit: @pankajarm

private def R (a b : Fin 6) : Prop :=
  (a.val, b.val) ∈ [(0,1),(1,0),(1,2),(2,1),(2,3),(3,2),(3,4),(4,3),(2,5),(5,2),(3,5),(5,3)]

private instance : DecidableRel R := fun _ _ => by unfold R; infer_instance

theorem OMA.solution : type_of% @OMA.S_mo_91483.main := by
  have key : ∀ σ : Equiv.Perm (Fin 6), (∀ a b, R (σ a) (σ b) ↔ R a b) → σ = 1 := by decide +kernel
  refine ⟨⟨R, ⟨by decide⟩, ⟨by decide⟩⟩, fun φ => RelIso.ext fun x => ?_⟩
  exact congrFun (congrArg DFunLike.coe (key φ.toEquiv fun a b => φ.map_rel_iff)) x

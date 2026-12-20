import OMAStatements.S_mo_322175
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_322175.main :=
  fun _ _ _ _ _ _ _ hQp hQN => hQp.sylow_mem_fixedPoints_iff.1 ((Subgroup.sylow_mem_fixedPoints_iff _).2 hQN)

import Target

private theorem permutation_order_four (v : VegaVertex 2) :
    VegaIndexTwoPermutation (VegaIndexTwoPermutation
      (VegaIndexTwoPermutation (VegaIndexTwoPermutation v))) = v := by
  cases v with
  | red j => fin_cases j <;> decide
  | blue j => fin_cases j <;> decide
  | green j => rfl
  | cycleX c => cases c <;> decide
  | cycleY c => cases c <;> decide
  | apexX => decide
  | apexY => decide

theorem wishpool_solution : wishpool_target_prop := by
  let inverse (v : VegaVertex 2) :=
    VegaIndexTwoPermutation (VegaIndexTwoPermutation (VegaIndexTwoPermutation v))
  have left : Function.LeftInverse inverse VegaIndexTwoPermutation := permutation_order_four
  have right : Function.RightInverse inverse VegaIndexTwoPermutation := permutation_order_four
  refine ⟨⟨left.injective, right.surjective⟩, rfl, ?_⟩
  intro u
  cases u
  all_goals first | (rename_i a; fin_cases a) | (rename_i a; cases a) | skip
  all_goals intro v
  all_goals cases v
  all_goals first | (rename_i a; fin_cases a) | (rename_i a; cases a) | skip
  all_goals simp [VegaIndexTwoPermutation, VegaAdj, VegaAllowed, VegaForward]

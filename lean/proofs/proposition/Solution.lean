import Target
import FinalWitness

open Matrix Finset WitnessRemoval
open scoped BigOperators Matrix ComplexOrder

theorem wishpool_solution : wishpool_target_prop := by
  refine ⟨4,5,by decide,by decide,basis,2,kept,?_⟩
  dsimp only
  refine ⟨basis_unitary,basis_zero,?_,?_,?_,full_not_psd,?_,reduced_not_decomposable⟩
  · intro b c h i j
    exact basis_unbiased b c h i j
  · decide
  · decide
  · exact ⟨embed decompAG,embed decompBG,decompA_psd,decompB_psd,decomp_full⟩

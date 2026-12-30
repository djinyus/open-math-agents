import OMAReductions.R_maximum_seven_qubit_distance_two_code_R1

-- Step maximum-seven-qubit-distance-two-code.R1.H3: hypothesis H3 of reduction maximum-seven-qubit-distance-two-code.R1
-- Credit: @djinyus
-- An idempotent matrix is a projection onto its range, and the trace of a projection is
-- the dimension of its range.

open OMA.S_maximum_seven_qubit_distance_two_code

theorem OMA.solution : OMA.R_maximum_seven_qubit_distance_two_code_R1.H3 := by
  intro P hP ht
  have hid : IsIdempotentElem (Matrix.toLin' P) := by
    unfold IsIdempotentElem
    rw [Module.End.mul_eq_comp, ← Matrix.toLin'_mul, hP]
  have hproj := LinearMap.IsIdempotentElem.isProj_range _ hid
  have htr := hproj.trace
  have h1 : LinearMap.trace ℂ (Bits → ℂ) (Matrix.toLin' P) = P.trace := by
    rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ Bits), LinearMap.toMatrix_eq_toMatrix',
      LinearMap.toMatrix'_toLin']
  rw [h1, ht] at htr
  have hr : P.rank = Module.finrank ℂ (LinearMap.range (Matrix.toLin' P)) := rfl
  rw [hr]
  exact_mod_cast htr.symm

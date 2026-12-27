import FlowshopBounds

open FlowshopBounds FlowshopBounds.CapWitness

-- Theorem 1 (First-machine dominance: 7/5 bound)
#print axioms theorem1_fmd_bound
#print axioms theorem1_fmd_strict

-- Theorem 2 (4-parameter Proposition 2 landscape)
#print axioms theorem2_exact_gap
#print axioms theorem2_exit_offset
#print axioms theorem2_transition_barrier
#print axioms theorem2_3214_localMin

-- Theorem 3 (n-move cap separation witnesses)
#print axioms witness8_strict_fmd
#print axioms witness8_uncapped_9_moves
#print axioms witness8_capped_8_suboptimal
#print axioms witness8_cap_not_local_min
#print axioms witness15_strict_fmd
#print axioms witness15_unique_eligible
#print axioms witness15_uncapped_16_moves
#print axioms witness15_capped_15_suboptimal

-- Theorem 4A & 4B (Reverse-machine dominance bound & n=6 refutation witness)
#print axioms theorem4A_rmd_bound
#print axioms theorem4A_rmd_strict
#print axioms rmd6_is_rmd
#print axioms rmd6_johnson_2_moves_trap
#print axioms rmd6_opt_score
#print axioms rmd6_refutes_seven_fifths

-- Theorem 5 (Universal n=3 exactness)
#print axioms theorem5_general_n3_exact

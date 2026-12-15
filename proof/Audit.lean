import Sarnak

-- The exact unconditioned propositions were compiled in isolation.
example : ExternalTarget.Sarnak := @SarnakClosure.sarnak
example : ExternalTarget.WeightedBlocks := SarnakClosure.weighted_concentration

#print axioms LFunction_ne_zero_of_half_lt_re
#print axioms SarnakClosure.ordinary
#print axioms SarnakClosure.even_correlations
#print axioms SarnakClosure.mobius_even
#print axioms SarnakBlocks.concentration_of_even
#print axioms SarnakBlocks.sarnak_of_even_correlations
#print axioms SarnakClosure.weighted_concentration
#print axioms SarnakClosure.sarnak

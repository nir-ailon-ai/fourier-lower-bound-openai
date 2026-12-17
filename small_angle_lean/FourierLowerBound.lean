module

public import FourierLowerBound.Main
public import FourierLowerBound.CutResolvent
public import FourierLowerBound.PerturbDet
public import FourierLowerBound.Pending

@[expose] public section

-- The full statement and its dependencies are part of the build log.
#check FourierLowerBound.V2.physical_one_twelfth
#print axioms FourierLowerBound.V2.physical_one_twelfth
#print axioms FourierLowerBound.V2.full_lower_bound
#print axioms FourierLowerBound.V2.Fixed.outer_all
#print axioms FourierLowerBound.V2.word_angles
#print axioms FourierLowerBound.Circuit.spectral_limit
#print axioms FourierLowerBound.V2.bound_of_score
#print axioms FourierLowerBound.physical_entropy_lower_bound
#print axioms FourierLowerBound.physical_linear_lower_bound

module

public import Chowla.Terminal.Proof
public import Chowla.Minimax.Complete
public import Chowla.Direct.Main
public import Chowla.Ladder.ThetaGRH
public import Chowla.Targets
public import Chowla.Paper.Patterns
public import Chowla.Paper.IntervalComparison
public import Chowla.Paper.Criterion
public import Chowla.Paper.Lengths

/-! # Ordinary Chowla correlations of all orders -/

public section
namespace Chowla

/-- From Dirichlet GRH to the ordinary Chowla conjecture for all nonempty
finite sets of distinct shifts. -/
theorem shift_chowla (hGRH : DirichletGRH) : ShiftChowla :=
  Minimax.ordinary_of_native (Ladder.theta_of_grh hGRH.nonvanishing)
    (Terminal.terminal_estimate hGRH) Minimax.all_comparisons
    Direct.exists_source Direct.exists_native_inverse

/-- The interval Gowers conclusion of Appendix A, simultaneously for every
sufficiently large length up to the starting scale. -/
theorem all_lengths (hGRH : DirichletGRH) : AllLengths :=
  (shift_chowla hGRH).localUniformity.allLengths

/-- The interval-cut conclusion of Appendix A for the rational nilmanifold
models and complexity convention specified in `Chowla.Paper.Lengths`. -/
theorem nil_lengths (hGRH : DirichletGRH) : NilLengths :=
  (all_lengths hGRH).nilLengths

end Chowla

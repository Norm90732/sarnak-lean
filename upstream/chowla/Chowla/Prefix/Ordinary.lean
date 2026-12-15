module

public import Chowla.Prefix.Pooling
public import Chowla.Sample.Selection
public import Chowla.Ascent.Books

/-! # Recovery on ordinary cutoffs

At each target accuracy choose the initial scale, then the two simultaneous
dictionaries, then a single prime band. The resulting ordinary prediction
has an unweighted sliding dictionary of the required size.
-/

@[expose] public section
noncomputable section
open Finset Chowla.Law
open scoped BigOperators
namespace Chowla.Prefix

theorem common_band (cut : Cut) : Combine.Supply cut := by
  intro ε hε N
  obtain ⟨Q, ξ, δ, τ, a, hξ, hξ', hK, hu, hs, _, hδ, hseed, hτ, he⟩ :=
    Sample.Schedule.select cut N hε
  obtain ⟨s⟩ := Bins.Supply.exists a.large.ranges
  obtain ⟨x⟩ := Ascent.books s cut a.large hseed
  exact a.books_candidate x hε hδ hξ hξ' hK hu hs hτ he

theorem ordinary_recovery (u : Cut) : Law.Recovery u :=
  Combine.recovery (common_band u)

end Chowla.Prefix

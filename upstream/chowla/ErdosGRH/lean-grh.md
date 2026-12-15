# Dirichlet GRH and the explicit formula

The [challenge](../Challenge.lean) uses the same Dirichlet GRH statement and trivial zeros as [OpenAI’s theorem for primitive characters](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/FormalConjectures.lean#L179). The definitions live under `Chowla` to keep the two libraries' names distinct. GRH is a theorem argument. Its proof is external to this project.

The [bridge from primitive characters](../Chowla/GRH/Bridge.lean) proves nonvanishing at every level to the right of the critical line, away from the pole of a principal character. It passes to the primitive character of conductor dividing the modulus and shows that each new Euler factor has nonzero modulus.

The [analytic bridge](https://github.com/anotb/grh-bridge-lean/tree/ab0e8163e21bc233c03754a61094256d8d1bb962) supplies logarithmic derivative estimates and the contour argument. The adapted sources retain their [notice](NOTICE) and licenses. [Regular.lean](../Chowla/PrimeTwist/Regular.lean) translates the estimates by a real frequency. [Pole.lean](../Chowla/PrimeTwist/Pole.lean) evaluates the displaced pole. [PrimeSum.lean](../Chowla/PrimeTwist/PrimeSum.lean) removes higher powers and logarithmic weights.

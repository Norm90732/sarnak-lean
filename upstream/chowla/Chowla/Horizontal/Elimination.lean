module

public import Chowla.Horizontal.Descent
public import Chowla.Terminal.ReductionStep

/-! # Horizontal elimination in the terminal induction -/

@[expose] public section
set_option autoImplicit false

open Filter
namespace Chowla.Horizontal
open Terminal

theorem elimination (a b B C : ℝ) (j s d : ℕ) :
    Elimination (scenes a b B C j) s d := by
  intro A k _
  obtain ⟨K,hK⟩ := descent a b B C j s d k A
  refine ⟨step s A,K,?_⟩
  filter_upwards [hK] with D h
  intro G χ hc hn hb hm
  obtain ⟨e,he,G',hg⟩ := h G χ hc hn hb hm
  exact ⟨step s A,e,le_rfl,he,G',hg⟩

end Chowla.Horizontal

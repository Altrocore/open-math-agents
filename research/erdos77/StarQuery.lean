import Mathlib.Data.Finset.Card

namespace Erdos77

variable {V : Type*} [DecidableEq V]

/-- Earlier queries whose incident color at the new vertex differs from
the recorded answer. -/
def starQueryDisagreements (red blue : Finset V) (incident : V → Bool) : Finset V :=
  (red.filter (fun v => incident v = false)) ∪ (blue.filter (fun v => incident v = true))

/-- A red witness and a blue witness each reserve agreeing coordinates. -/
theorem card_starQueryDisagreements_le
    (red blue redWitness blueWitness : Finset V) (incident : V → Bool)
    (hred : redWitness ⊆ red) (hblue : blueWitness ⊆ blue)
    (hagreesRed : ∀ v ∈ redWitness, incident v = true)
    (hagreesBlue : ∀ v ∈ blueWitness, incident v = false) :
    (starQueryDisagreements red blue incident).card ≤
      (red.card - redWitness.card) + (blue.card - blueWitness.card) := by
  have hsubset :
      starQueryDisagreements red blue incident ⊆ (red \ redWitness) ∪ (blue \ blueWitness) := by
    intro v hv
    rcases Finset.mem_union.mp hv with hr | hb
    · obtain ⟨hr, hwrong⟩ := Finset.mem_filter.mp hr
      refine Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨hr, ?_⟩))
      intro hwitness
      simpa only [hwrong, Bool.false_eq_true] using hagreesRed v hwitness
    · obtain ⟨hb, hwrong⟩ := Finset.mem_filter.mp hb
      refine Finset.mem_union.mpr (Or.inr (Finset.mem_sdiff.mpr ⟨hb, ?_⟩))
      intro hwitness
      simpa only [hwrong, Bool.true_eq_false] using hagreesBlue v hwitness
  calc
    _ ≤ ((red \ redWitness) ∪ (blue \ blueWitness)).card := Finset.card_le_card hsubset
    _ ≤ (red \ redWitness).card + (blue \ blueWitness).card := Finset.card_union_le _ _
    _ = _ := by rw [Finset.card_sdiff_of_subset hred, Finset.card_sdiff_of_subset hblue]

/-- When the same new query vertex extends old maximum cliques in the two
answer classes, disagreements are bounded by the sum of the two deficits. -/
theorem card_starQueryDisagreements_le_of_double_extension
    (red blue redClique blueClique : Finset V) (color : V → V → Bool) (query : V)
    (redMax blueMax : ℕ)
    (hred : redClique ⊆ red) (hblue : blueClique ⊆ blue)
    (hredCard : redClique.card = redMax) (hblueCard : blueClique.card = blueMax)
    (hfreshRed : query ∉ red) (hfreshBlue : query ∉ blue)
    (hredExtension : ∀ ⦃x y⦄, x ∈ insert query redClique → y ∈ insert query redClique →
      x ≠ y → color x y = true)
    (hblueExtension : ∀ ⦃x y⦄, x ∈ insert query blueClique → y ∈ insert query blueClique →
      x ≠ y → color x y = false) :
    (starQueryDisagreements red blue (color query)).card ≤
      (red.card - redMax) + (blue.card - blueMax) := by
  rw [← hredCard, ← hblueCard]
  apply card_starQueryDisagreements_le red blue redClique blueClique (color query) hred hblue
  · intro v hv
    apply hredExtension (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem hv)
    exact fun heq => hfreshRed (heq ▸ hred hv)
  · intro v hv
    apply hblueExtension (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem hv)
    exact fun heq => hfreshBlue (heq ▸ hblue hv)

#print axioms card_starQueryDisagreements_le
#print axioms card_starQueryDisagreements_le_of_double_extension

end Erdos77

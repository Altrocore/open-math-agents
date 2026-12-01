import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! A finite step for extending an induced embedding while preserving its signature cells. -/

namespace Erdos77.RichExtension

variable {V I : Type*} [DecidableEq V]

/-- Targets in a signature cell linked to the new root in the requested color.
The root itself is excluded from both child cells. -/
def splitCell (link : V → V → Bool) (cell : Finset V) (root : V)
    (color : Bool) : Finset V :=
  cell.filter fun v => v ≠ root ∧ link root v = color

/-- Splitting introduces no overlap and partitions the cell after removing the root. -/
theorem splitCell_partition (link : V → V → Bool) (cell : Finset V) (root : V) :
    Disjoint (splitCell link cell root false) (splitCell link cell root true) ∧
      splitCell link cell root false ∪ splitCell link cell root true = cell.erase root := by
  constructor
  · apply Finset.disjoint_left.mpr
    intro v hfalse htrue
    have hf := (Finset.mem_filter.mp hfalse).2.2
    have ht := (Finset.mem_filter.mp htrue).2.2
    exact Bool.false_ne_true (hf.symm.trans ht)
  · ext v
    cases h : link root v <;> simp [splitCell, h, and_comm]

/-- Candidates that fail to produce two sufficiently large child cells. -/
def exceptional (link : V → V → Bool) (candidates cell : Finset V) (quota : ℕ) :
    Finset V :=
  candidates.filter fun root =>
    (splitCell link cell root false).card < quota ∨
    (splitCell link cell root true).card < quota

/-- Candidates in one prescribed signature cell that split all the required cells. -/
def validRoots (link : V → V → Bool) (candidates : Finset V) (indices : Finset I)
    (cells : I → Finset V) (quota : I → ℕ) : Finset V :=
  candidates \ indices.biUnion fun i => exceptional link candidates (cells i) (quota i)

/-- At most the sum of the uniform exception budgets is lost from the prescribed cell. -/
theorem validRoots_card (link : V → V → Bool) (candidates : Finset V) (indices : Finset I)
    (cells : I → Finset V) (quota : I → ℕ) (budget : ℕ)
    (hbudget : ∀ i ∈ indices, (exceptional link candidates (cells i) (quota i)).card ≤ budget) :
    candidates.card ≤ (validRoots link candidates indices cells quota).card +
      indices.card * budget := by
  let bad := indices.biUnion fun i => exceptional link candidates (cells i) (quota i)
  have hbad : bad.card ≤ indices.card * budget :=
    Finset.card_biUnion_le_card_mul _ _ _ hbudget
  have hinter : (candidates ∩ bad).card ≤ bad.card :=
    Finset.card_le_card Finset.inter_subset_right
  calc
    candidates.card = (candidates \ bad).card + (candidates ∩ bad).card :=
      (Finset.card_sdiff_add_card_inter _ _).symm
    _ ≤ (validRoots link candidates indices cells quota).card + indices.card * budget :=
      Nat.add_le_add_left (hinter.trans hbad) _

/-- A valid root belongs to the prescribed cell and meets both quotas in every cell. -/
theorem mem_validRoots_iff (link : V → V → Bool) (candidates : Finset V) (indices : Finset I)
    (cells : I → Finset V) (quota : I → ℕ) (root : V) :
    root ∈ validRoots link candidates indices cells quota ↔
      root ∈ candidates ∧
        ∀ i ∈ indices, ∀ color, quota i ≤ (splitCell link (cells i) root color).card := by
  rw [validRoots, Finset.mem_sdiff]
  constructor
  · rintro ⟨hroot, hgood⟩
    refine ⟨hroot, ?_⟩
    intro i hi color
    apply Nat.le_of_not_gt
    intro hshort
    apply hgood
    apply Finset.mem_biUnion.mpr
    refine ⟨i, hi, Finset.mem_filter.mpr ⟨hroot, ?_⟩⟩
    cases color
    · exact Or.inl hshort
    · exact Or.inr hshort
  · rintro ⟨hroot, hgood⟩
    refine ⟨hroot, ?_⟩
    intro hbad
    obtain ⟨i, hi, hshort⟩ := Finset.mem_biUnion.mp hbad
    rcases (Finset.mem_filter.mp hshort).2 with h | h
    · exact (Nat.not_lt_of_ge (hgood i hi false)) h
    · exact (Nat.not_lt_of_ge (hgood i hi true)) h

/-- A prescribed signature cell larger than the union bound contains a legal next root. -/
theorem exists_valid_split (link : V → V → Bool) (candidates : Finset V)
    (indices : Finset I) (cells : I → Finset V) (quota : I → ℕ) (budget : ℕ)
    (hbudget : ∀ i ∈ indices, (exceptional link candidates (cells i) (quota i)).card ≤ budget)
    (hsize : indices.card * budget < candidates.card) :
    ∃ root ∈ candidates,
      ∀ i ∈ indices, ∀ color, quota i ≤ (splitCell link (cells i) root color).card := by
  have hcount := validRoots_card link candidates indices cells quota budget hbudget
  have hpositive : 0 < (validRoots link candidates indices cells quota).card := by omega
  obtain ⟨root, hroot⟩ := Finset.card_pos.mp hpositive
  exact ⟨root, (mem_validRoots_iff link candidates indices cells quota root).mp hroot⟩

#print axioms splitCell_partition
#print axioms validRoots_card
#print axioms mem_validRoots_iff
#print axioms exists_valid_split

end Erdos77.RichExtension

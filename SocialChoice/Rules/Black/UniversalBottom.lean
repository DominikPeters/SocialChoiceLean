import SocialChoice.Rules.Black.Condorcet
import SocialChoice.Rules.Black.CondorcetLoser
import SocialChoice.Rules.ScoringRules.Borda.Independence

namespace SocialChoice

/-- A survivor is a Condorcet winner after deleting a Condorcet loser
if and only if it was one before the deletion. -/
lemma CondorcetLoser.winner_restrict_iff {V A : Type} [Fintype V] [Fintype A]
    [DecidableEq A] {P : Profile V A} {d : A} (hd : CondorcetLoser P d)
    (x : {a : A // a ≠ d}) :
    CondorcetWinner (restrictCandidates P (fun a => a ≠ d)) x ↔ CondorcetWinner P x.val := by
  constructor
  · intro hw y hy
    by_cases h : y = d
    · subst y
      exact hd.1 x x.property
    · exact hw ⟨y, h⟩ (fun he => hy (congrArg Subtype.val he))
  · intro hw y hy
    exact hw y (fun he => hy (Subtype.ext he))

/-- Removing a candidate ranked last by every voter leaves Black's winner set unchanged. -/
theorem black_independenceOfUniversallyLeastPreferred :
    IndependenceOfUniversallyLeastPreferred black := by
  intro V A _ _ _ _ P c d hcd hbottom
  classical
  have hd : CondorcetLoser P d := by
    refine ⟨?_, c, hcd⟩
    intro x hx
    have hall : votersPreferring P x d = Finset.univ := by
      ext v
      simp [hbottom v x hx]
    rw [StrictMajority, hall, Finset.card_univ]
    have := Fintype.card_pos (α := V)
    omega
  by_cases h : ∃ x, CondorcetWinner P x
  · obtain ⟨x, hw⟩ := h
    have hxd : x ≠ d := fun he => CondorcetLoser_not_winner P hd (he ▸ hw)
    have hw' := (hd.winner_restrict_iff ⟨x, hxd⟩).mpr hw
    rw [black_condorcet_consistency _ _ hw', black_condorcet_consistency P x hw]
    simp [liftWinners]
  · have h' : ¬ ∃ x, CondorcetWinner (restrictCandidates P (fun a => a ≠ d)) x := by
      rintro ⟨x, hw⟩
      exact h ⟨x.val, (hd.winner_restrict_iff x).mp hw⟩
    simpa only [black, dite_eq_right h, dite_eq_right h'] using
      borda_independence_of_universally_least_preferred_nonempty P c d hcd hbottom

end SocialChoice

import Mathlib

/- Definitions adapted from UnicyclicScoreClasses.lean, MostafaSpearmanGraph.lean,
   and MostafaFiniteRank.lean at Trureturing 060fac089551160835dd585d40de3b7a4de1c0c2.
   The target follows MostafaSpearman.spearman_pos and states the positivity
   of the Pearson denominator implied by the two positive sums of squares. -/

open SimpleGraph Finset
open scoped BigOperators Sym2

noncomputable def mostafaProblemOneGeodesics {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (s t : V) : Finset (G.Walk s t) :=
  G.finsetWalkLength (G.dist s t) s t

theorem mostafaProblemOneMemGeodesics {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {s t : V} {p : G.Walk s t} :
    p ∈ mostafaProblemOneGeodesics G s t ↔ p.length = G.dist s t :=
  mem_finsetWalkLength_iff

noncomputable def mostafaProblemOneThroughCount {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v s t : V) : ℕ :=
  ((mostafaProblemOneGeodesics G s t).filter (fun p => v ∈ p.support)).card

noncomputable def mostafaProblemOnePathFraction {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v s t : V) : ℚ :=
  (mostafaProblemOneThroughCount G v s t : ℚ) / (mostafaProblemOneGeodesics G s t).card

/-- Reverse walks to exchange the endpoints, preserving distance and the through count. -/
theorem mostafaProblemOnePathFractionSwap {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (v s t : V) :
    mostafaProblemOnePathFraction G v s t = mostafaProblemOnePathFraction G v t s := by
  have lengths (p : G.Walk s t) :
      p.reverse ∈ mostafaProblemOneGeodesics G t s ↔ p ∈ mostafaProblemOneGeodesics G s t := by
    simp only [mostafaProblemOneMemGeodesics, Walk.length_reverse,
      dist_comm (G := G) (u := t) (v := s)]
  have lengths' (p : G.Walk t s) :
      p.reverse ∈ mostafaProblemOneGeodesics G s t ↔ p ∈ mostafaProblemOneGeodesics G t s := by
    simpa only [Walk.reverse_reverse] using (lengths p.reverse).symm
  have den : (mostafaProblemOneGeodesics G s t).card = (mostafaProblemOneGeodesics G t s).card :=
    Finset.card_bij' (fun p _ => p.reverse) (fun p _ => p.reverse)
      (fun p hp => (lengths p).mpr hp) (fun p hp => (lengths' p).mpr hp)
      (fun p _ => p.reverse_reverse) (fun p _ => p.reverse_reverse)
  have num : mostafaProblemOneThroughCount G v s t = mostafaProblemOneThroughCount G v t s := by
    unfold mostafaProblemOneThroughCount
    refine Finset.card_bij' (fun p _ => p.reverse) (fun p _ => p.reverse) ?_ ?_
      (fun p _ => p.reverse_reverse) (fun p _ => p.reverse_reverse)
    · intro p hp
      simpa only [Finset.mem_filter, lengths, Walk.support_reverse, List.mem_reverse] using hp
    · intro p hp
      simpa only [Finset.mem_filter, lengths', Walk.support_reverse, List.mem_reverse] using hp
  simp only [mostafaProblemOnePathFraction, num, den]

/-- The source fraction summed once per unordered pair of distinct endpoints away from v. -/
noncomputable def mostafaProblemOneBetweenness {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : ℚ := by
  classical
  exact ∑ e ∈ ((univ : Finset V).erase v).sym2 with ¬ e.IsDiag,
    Sym2.lift ⟨mostafaProblemOnePathFraction G v, mostafaProblemOnePathFractionSwap (G := G) v⟩ e

/-- The ascending average rank of the entire tie block, with ranks starting at one. -/
def mostafaProblemOneMidrank {V A : Type*} [Fintype V] [LinearOrder A]
    (score : V → A) (v : V) : ℚ :=
  ((univ.filter fun w => score w < score v).card : ℚ) +
    (((univ.filter fun w => score w = score v).card : ℚ) + 1) / 2

/-- The common mean of the midranks of any finite score. -/
def mostafaProblemOneRankCenter (V : Type*) [Fintype V] : ℚ :=
  ((Fintype.card V : ℚ) + 1) / 2

/-- The centered Pearson numerator for the two midrank vectors, over exact rationals. -/
def mostafaProblemOneRankDot {V A B : Type*} [Fintype V] [LinearOrder A] [LinearOrder B]
    (f : V → A) (g : V → B) : ℚ :=
  ∑ v, (mostafaProblemOneMidrank f v - mostafaProblemOneRankCenter V) *
    (mostafaProblemOneMidrank g v - mostafaProblemOneRankCenter V)

/-- The real Pearson denominator for the midrank vectors. -/
noncomputable def mostafaProblemOneSpearmanDenominator {V A B : Type*} [Fintype V]
    [LinearOrder A] [LinearOrder B] (f : V → A) (g : V → B) : ℝ :=
  Real.sqrt ((mostafaProblemOneRankDot f f : ℝ) * (mostafaProblemOneRankDot g g : ℝ))

/-- Spearman's rho as the Pearson correlation of ascending average ranks. -/
noncomputable def mostafaProblemOneSpearman {V A B : Type*} [Fintype V]
    [LinearOrder A] [LinearOrder B] (f : V → A) (g : V → B) : ℝ :=
  (mostafaProblemOneRankDot f g : ℝ) / mostafaProblemOneSpearmanDenominator f g

universe u

def wishpool_target_prop : Prop :=
  ∀ {V : Type u} [Fintype V] (G : SimpleGraph V), G.Connected →
    letI : DecidableRel G.Adj := Classical.decRel G.Adj
    ((G.IsTree ∧ 3 ≤ Fintype.card V) ∨
      (4 ≤ Fintype.card V ∧ Nat.card G.edgeSet = Fintype.card V ∧
        ∃ u v, G.degree u ≠ G.degree v)) →
    let d := fun v => G.degree v
    let b := mostafaProblemOneBetweenness G
    0 < mostafaProblemOneRankDot d d ∧ 0 < mostafaProblemOneRankDot b b ∧
      0 < mostafaProblemOneSpearmanDenominator d b ∧ 0 < mostafaProblemOneSpearman d b

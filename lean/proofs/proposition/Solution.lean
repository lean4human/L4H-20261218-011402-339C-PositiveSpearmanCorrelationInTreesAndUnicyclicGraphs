-- trureturing-ref: 060fac089551160835dd585d40de3b7a4de1c0c2
import Target
import D5.S3.Combinatorics.Graph.Betweenness.MostafaSpearman

open SimpleGraph

private theorem Mostafa339C.betweenness_eq {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    mostafaProblemOneBetweenness G = MostafaSpearmanGraph.betweenness G := by
  rfl

private theorem Mostafa339C.rankDot_eq {V A B : Type*} [Fintype V]
    [LinearOrder A] [LinearOrder B] (f : V → A) (g : V → B) :
    mostafaProblemOneRankDot f g = MostafaFiniteRank.rankDot f g := rfl

private theorem Mostafa339C.spearman_eq {V A B : Type*} [Fintype V]
    [LinearOrder A] [LinearOrder B] (f : V → A) (g : V → B) :
    mostafaProblemOneSpearman f g = MostafaFiniteRank.spearman f g := rfl

private theorem Mostafa339C.denominator_pos {V A B : Type*} [Fintype V]
    [LinearOrder A] [LinearOrder B] (f : V → A) (g : V → B)
    (hf : 0 < mostafaProblemOneRankDot f f) (hg : 0 < mostafaProblemOneRankDot g g) :
    0 < mostafaProblemOneSpearmanDenominator f g := by
  unfold mostafaProblemOneSpearmanDenominator
  exact Real.sqrt_pos.2 (mul_pos (by exact_mod_cast hf) (by exact_mod_cast hg))

theorem wishpool_solution : wishpool_target_prop := by
  intro V instV G hG
  letI : DecidableRel G.Adj := Classical.decRel G.Adj
  intro hclass
  let degree := fun v => G.degree v
  let score := mostafaProblemOneBetweenness G
  change 0 < mostafaProblemOneRankDot degree degree ∧
    0 < mostafaProblemOneRankDot score score ∧
    0 < mostafaProblemOneSpearmanDenominator degree score ∧
    0 < mostafaProblemOneSpearman degree score
  have h : 0 < mostafaProblemOneRankDot degree degree ∧
      0 < mostafaProblemOneRankDot score score ∧
      0 < mostafaProblemOneSpearman degree score := by
    dsimp only [degree, score]
    rw [Mostafa339C.betweenness_eq, Mostafa339C.rankDot_eq, Mostafa339C.rankDot_eq,
      Mostafa339C.spearman_eq]
    exact MostafaSpearman.spearman_pos G hG hclass
  exact ⟨h.1, h.2.1, Mostafa339C.denominator_pos degree score h.1 h.2.1, h.2.2⟩

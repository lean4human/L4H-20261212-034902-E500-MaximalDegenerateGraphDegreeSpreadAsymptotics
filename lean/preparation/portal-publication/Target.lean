import Mathlib

noncomputable def mdDegreeIn {n : ℕ} (G : SimpleGraph (Fin n))
    (vertices : Finset (Fin n)) (v : Fin n) : ℕ := by
  classical
  exact (vertices.filter (fun w => G.Adj v w)).card

def mdDegenerate {n : ℕ} (G : SimpleGraph (Fin n)) (d : ℕ) : Prop :=
  ∀ vertices : Finset (Fin n), vertices.Nonempty →
    ∃ v ∈ vertices, mdDegreeIn G vertices v ≤ d

def mdMaximalDegenerate {n : ℕ} (G : SimpleGraph (Fin n)) (d : ℕ) : Prop :=
  mdDegenerate G d ∧
    ∀ H : SimpleGraph (Fin n), G ≤ H → mdDegenerate H d → H = G

noncomputable def mdSpread {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) : ℕ := by
  classical
  exact (Finset.range n).sup fun a =>
    (Finset.univ.filter (fun v =>
      a ≤ mdDegreeIn G Finset.univ v ∧ mdDegreeIn G Finset.univ v ≤ a + k)).card

noncomputable def mdMinimumSpread (n d k : ℕ) : ℕ :=
  sInf {s : ℕ | ∃ G : SimpleGraph (Fin n), mdMaximalDegenerate G d ∧ mdSpread G k = s}

noncomputable def mdLeadingCoefficient (d k : ℕ) : ℝ :=
  let h := k + 1
  let t := max 1 ((2 * d + k) / h)
  2 * ((t : ℝ) * (h : ℝ) - (d : ℝ)) / ((h : ℝ) * (t : ℝ) * ((t : ℝ) + 1))

def wishpool_target_prop : Prop :=
  ∀ d k : ℕ, 0 < d →
    Filter.Tendsto (fun n : ℕ => (mdMinimumSpread n d k : ℝ) / (n : ℝ))
      Filter.atTop (nhds (mdLeadingCoefficient d k))

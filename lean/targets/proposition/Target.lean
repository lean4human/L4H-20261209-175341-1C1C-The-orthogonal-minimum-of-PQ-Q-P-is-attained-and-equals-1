import Mathlib

-- Source (note.tex, Sec. 1): `|A|` is the entrywise absolute value.
def absMat {K : ℕ} (A : Matrix (Fin K) (Fin K) ℝ) : Matrix (Fin K) (Fin K) ℝ :=
  Matrix.of fun i j => |A i j|

-- Source: `ρ(A)` is the maximum modulus of the complex eigenvalues of the real matrix `A`;
-- encoded as the spectral radius of the complexification in the ℂ-algebra of complex matrices.
noncomputable def rhoC {K : ℕ} (A : Matrix (Fin K) (Fin K) ℝ) : ENNReal :=
  spectralRadius ℂ (A.map (algebraMap ℝ ℂ))

-- Source: `M_P(Q) = |PQ| |Q^T P^{-1}|`.
noncomputable def MP {K : ℕ} (P Q : Matrix (Fin K) (Fin K) ℝ) : Matrix (Fin K) (Fin K) ℝ :=
  absMat (P * Q) * absMat (Q.transpose * P⁻¹)

-- Source: the matrix whose `j`-th column is the `j`-th vector of ordered Gram–Schmidt
-- applied to the rows `p_1, …, p_K` of `P`.
noncomputable def gsQ {K : ℕ} (P : Matrix (Fin K) (Fin K) ℝ) : Matrix (Fin K) (Fin K) ℝ :=
  Matrix.of fun i j =>
    WithLp.ofLp
      (InnerProductSpace.gramSchmidtNormed ℝ
        (fun r : Fin K => (WithLp.toLp 2 (P r) : EuclideanSpace ℝ (Fin K))) j) i

def wishpool_target_prop : Prop :=
  ∀ K : ℕ, 1 ≤ K → ∀ P : Matrix (Fin K) (Fin K) ℝ, IsUnit P.det →
    (∀ Q ∈ Matrix.orthogonalGroup (Fin K) ℝ, (1 : ENNReal) ≤ rhoC (MP P Q)) ∧
    (gsQ P ∈ Matrix.orthogonalGroup (Fin K) ℝ ∧ rhoC (MP P (gsQ P)) = 1) ∧
    (∃ Q ∈ Matrix.specialOrthogonalGroup (Fin K) ℝ, rhoC (MP P Q) = 1)

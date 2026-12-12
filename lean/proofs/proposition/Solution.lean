import Target

open scoped BigOperators Matrix Matrix.Norms.Operator

-- For the spectral lower bound, use the trace argument of Ma and Zhang.
private def OrthogonalMinimum.Orthogonal {K : ℕ} (Q : Matrix (Fin K) (Fin K) ℝ) : Prop :=
  Qᵀ * Q = 1 ∧ Q * Qᵀ = 1

open OrthogonalMinimum

private theorem OrthogonalMinimum.trace_bound {K : ℕ}
    (M : Matrix (Fin K) (Fin K) ℝ) (hK : 0 < K) (hd : ∀ i, 1 ≤ M i i) :
    1 ≤ rhoC M := by
  let C := M.map (algebraMap ℝ ℂ)
  change 1 ≤ spectralRadius ℂ C
  let r := spectralRadius ℂ C
  have hr : r ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top (spectralRadius_le_nnnorm C)
  have hroot (z : ℂ) (hz : z ∈ C.charpoly.roots) : z.re ≤ r.toReal := by
    have hspec := Matrix.mem_spectrum_iff_isRoot_charpoly.mpr (Polynomial.isRoot_of_mem_roots hz)
    have hz' : (‖z‖₊ : ENNReal) ≤ r := by
      dsimp [r]
      rw [spectralRadius_eq_of_unital]
      exact le_iSup_of_le z (le_iSup_of_le hspec le_rfl)
    exact (Complex.re_le_norm z).trans (ENNReal.toReal_mono hr hz')
  have hcard : C.charpoly.roots.card = K := by
    rw [← (IsAlgClosed.splits C.charpoly).natDegree_eq_card_roots,
        Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have htrace : (K : ℝ) ≤ C.trace.re := by
    change (K : ℝ) ≤ Complex.reAddGroupHom (∑ i : Fin K, C i i)
    rw [map_sum]
    have hentry (i : Fin K) : Complex.reAddGroupHom (C i i) = M i i := by
      change ((M i i : ℝ) : ℂ).re = M i i
      exact Complex.ofReal_re _
    simp only [hentry]
    simpa using (Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin K))) => hd i)
  have hsum : C.trace.re ≤ (K : ℝ) * r.toReal := by
    rw [Matrix.trace_eq_sum_roots_charpoly]
    change Complex.reAddGroupHom C.charpoly.roots.sum ≤ _
    rw [map_multiset_sum]
    have h := Multiset.sum_map_le_sum_map (s := C.charpoly.roots)
      Complex.re (fun _ => r.toReal) hroot
    simpa [Multiset.map_const', hcard, nsmul_eq_mul] using h
  have hnorm : (1 : ℝ) ≤ r.toReal := by
    have hK' : 0 < (K : ℝ) := by exact_mod_cast hK
    exact le_of_mul_le_mul_left (by simpa using htrace.trans hsum) hK'
  simpa [ENNReal.ofReal_toReal hr] using ENNReal.ofReal_le_ofReal hnorm


private theorem orthogonal_iff {K : ℕ} (Q : Matrix (Fin K) (Fin K) ℝ) :
    Q ∈ Matrix.orthogonalGroup (Fin K) ℝ ↔ Orthogonal Q := by
  unfold Orthogonal
  have hstar : star Q = Qᵀ := by
    change Qᴴ = Qᵀ
    simp only [Matrix.conjTranspose_eq_transpose_of_trivial]
  change (star Q * Q = 1 ∧ Q * star Q = 1) ↔ _
  rw [hstar]

private theorem complexification_eq {K : ℕ} (A : Matrix (Fin K) (Fin K) ℝ) :
    Complex.ofRealHom.mapMatrix A = A.map (algebraMap ℝ ℂ) := by
  ext i j
  rfl

private theorem lower_mul_diag {K : ℕ} (A B : Matrix (Fin K) (Fin K) ℝ)
    (hA : A.IsLowerTriangular) (hB : B.IsLowerTriangular) (i : Fin K) :
    (A * B) i i = A i i * B i i := by
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_single i
  · intro j _ hji
    rcases lt_or_gt_of_ne hji with hj | hj
    · rw [hB hj, mul_zero]
    · rw [hA hj, zero_mul]
  · simp

private theorem rhoC_of_lower {K : ℕ} (hK : 0 < K)
    (N : Matrix (Fin K) (Fin K) ℝ) (hN : N.IsLowerTriangular)
    (hd : ∀ i, N i i = 1) : rhoC N = 1 := by
  let : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
  let C := Complex.ofRealHom.mapMatrix N
  have ht : Cᵀ.IsUpperTriangular := by
    intro i j hij
    change (N j i : ℂ) = 0
    rw [hN hij, Complex.ofReal_zero]
  have hc : C.charpoly = (Polynomial.X - 1) ^ K := by
    rw [← Matrix.charpoly_transpose, Matrix.charpoly_of_isUpperTriangular _ ht]
    simp [C, RingHom.mapMatrix_apply, Matrix.transpose_apply, hd]
  have hs : spectrum ℂ C = {1} := by
    ext z
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, hc]
    simp [Polynomial.IsRoot, hK.ne', sub_eq_zero]
  change spectralRadius ℂ (N.map (algebraMap ℝ ℂ)) = 1
  rw [← complexification_eq]
  change spectralRadius ℂ C = 1
  rw [spectralRadius_eq_of_unital, hs]
  simp

private theorem independent_rows {K : ℕ} (P : Matrix (Fin K) (Fin K) ℝ)
    (hP : IsUnit P.det) :
    LinearIndependent ℝ (fun i : Fin K => (WithLp.toLp 2 (P i) : EuclideanSpace ℝ (Fin K))) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  let L : EuclideanSpace ℝ (Fin K) ≃ₗ[ℝ] (Fin K → ℝ) :=
    WithLp.linearEquiv 2 ℝ (Fin K → ℝ)
  have hL (j : Fin K) : L (WithLp.toLp 2 (P j)) = P j := rfl
  have hsum : ∑ j, c j • P j = 0 := by
    have h := congrArg (fun v : EuclideanSpace ℝ (Fin K) => L v) hc
    change L (∑ j, c j • WithLp.toLp 2 (P j)) = L 0 at h
    rw [map_sum, map_zero] at h
    simpa only [map_smul, hL] using h
  have hvec : Matrix.vecMul c P = 0 := by
    ext j
    simpa [Matrix.vecMul, dotProduct, Finset.sum_apply, smul_eq_mul] using congrFun hsum j
  have hcoeff : c = 0 := by
    calc
      c = Matrix.vecMul c (1 : Matrix (Fin K) (Fin K) ℝ) := by simp
      _ = Matrix.vecMul c (P * P⁻¹) := by rw [Matrix.mul_nonsing_inv _ hP]
      _ = Matrix.vecMul (Matrix.vecMul c P) P⁻¹ := by rw [Matrix.vecMul_vecMul]
      _ = 0 := by simp [hvec]
  exact congrFun hcoeff i

-- Identify the exact catalog witness in the lower-triangular construction.
private theorem gsQ_attains {K : ℕ} (hK : 0 < K)
    (P : Matrix (Fin K) (Fin K) ℝ) (hP : IsUnit P.det) :
    gsQ P ∈ Matrix.orthogonalGroup (Fin K) ℝ ∧ rhoC (MP P (gsQ P)) = 1 := by
  classical
  let f : Fin K → EuclideanSpace ℝ (Fin K) := fun i => WithLp.toLp 2 (P i)
  have hf : LinearIndependent ℝ f := independent_rows P hP
  let e := InnerProductSpace.gramSchmidtOrthonormalBasis
    (by simp : Module.finrank ℝ (EuclideanSpace ℝ (Fin K)) = Fintype.card (Fin K)) f
  have he (j : Fin K) : e j = InnerProductSpace.gramSchmidtNormed ℝ f j := by
    exact InnerProductSpace.gramSchmidtOrthonormalBasis_apply _
      ((InnerProductSpace.gramSchmidtNormed_linearIndependent hf).ne_zero j)
  let a := EuclideanSpace.basisFun (Fin K) ℝ
  let Q : Matrix (Fin K) (Fin K) ℝ := a.toBasis.toMatrix e
  have hQ : Orthogonal Q := by
    constructor
    · simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        a.toMatrix_orthonormalBasis_conjTranspose_mul_self e
    · simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        a.toMatrix_orthonormalBasis_self_mul_conjTranspose e
  have hQentry (i j : Fin K) : Q i j = e j i := by
    simp [Q, Module.Basis.toMatrix_apply, a, OrthonormalBasis.coe_toBasis_repr_apply]
  have hQgs : Q = gsQ P := by
    ext i j
    rw [hQentry]
    change WithLp.ofLp (e j) i = WithLp.ofLp (InnerProductSpace.gramSchmidtNormed ℝ f j) i
    rw [he j]
  rw [← hQgs]
  refine ⟨(orthogonal_iff Q).mpr hQ, ?_⟩
  let T := P * Q
  have hT : T.IsLowerTriangular := by
    intro i j hij
    have hzero := InnerProductSpace.gramSchmidtOrthonormalBasis_inv_triangular
      (by simp : Module.finrank ℝ (EuclideanSpace ℝ (Fin K)) = Fintype.card (Fin K)) f
      (i := i) (j := j) (show i < j from hij)
    change (P * Q) i j = 0
    simpa only [Matrix.mul_apply, hQentry, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial, f, e, PiLp.toLp_apply, mul_comm] using hzero
  have hprod : T * (Qᵀ * P⁻¹) = 1 := by
    calc
      T * (Qᵀ * P⁻¹) = P * (Q * Qᵀ) * P⁻¹ := by simp [T, Matrix.mul_assoc]
      _ = 1 := by rw [hQ.2, Matrix.mul_one, Matrix.mul_nonsing_inv _ hP]
  have hi : T⁻¹ = Qᵀ * P⁻¹ := Matrix.inv_eq_right_inv hprod
  let : Invertible T := (isUnit_iff_exists_inv.mpr ⟨Qᵀ * P⁻¹, hprod⟩).invertible
  have hTi : T⁻¹.IsLowerTriangular := Matrix.blockTriangular_inv_of_blockTriangular hT
  have hAT : (absMat T).IsLowerTriangular := by
    intro i j hij
    change |T i j| = 0
    rw [hT hij, abs_zero]
  have hATi : (absMat T⁻¹).IsLowerTriangular := by
    intro i j hij
    change |T⁻¹ i j| = 0
    rw [hTi hij, abs_zero]
  change rhoC (absMat T * absMat (Qᵀ * P⁻¹)) = 1
  rw [← hi]
  apply rhoC_of_lower hK _ (hAT.mul hATi)
  intro i
  rw [lower_mul_diag _ _ hAT hATi]
  change |T i i| * |T⁻¹ i i| = 1
  rw [← abs_mul, ← lower_mul_diag _ _ hT hTi, Matrix.mul_inv_of_invertible T]
  simp

-- Correct the orientation at the first coordinate, preserving both absolute factors.
private theorem special_attains {K : ℕ} (hK : 0 < K)
    (P Q : Matrix (Fin K) (Fin K) ℝ) (hQ : Orthogonal Q)
    (hvalue : rhoC (MP P Q) = 1) :
    ∃ R ∈ Matrix.specialOrthogonalGroup (Fin K) ℝ, rhoC (MP P R) = 1 := by
  classical
  have hdet_sq : Q.det * Q.det = 1 := by
    simpa only [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] using
      congrArg Matrix.det hQ.2
  have hdet_abs : |Q.det| = 1 := by
    have hfactor : (Q.det - 1) * (Q.det + 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp hfactor with h | h
    · rw [sub_eq_zero.mp h, abs_one]
    · have hneg : Q.det = -1 := by linarith
      simp [hneg]
  let k : Fin K := ⟨0, hK⟩
  let d (i : Fin K) : ℝ := if i = k then Q.det else 1
  let D : Matrix (Fin K) (Fin K) ℝ := Matrix.diagonal d
  have hd_sq (i : Fin K) : d i * d i = 1 := by
    by_cases hi : i = k <;> simp [d, hi, hdet_sq]
  have hd_abs (i : Fin K) : |d i| = 1 := by
    by_cases hi : i = k <;> simp [d, hi, hdet_abs]
  have hDdet : D.det = Q.det := by
    change (Matrix.diagonal d).det = Q.det
    rw [Matrix.det_diagonal]
    calc
      (∏ i, d i) = d k := by
        apply Finset.prod_eq_single k
        · intro i _ hi
          simp [d, hi]
        · simp
      _ = Q.det := by simp [d]
  have hDtrans : Dᵀ = D := by simp [D, Matrix.diagonal_transpose]
  have hmulD (A : Matrix (Fin K) (Fin K) ℝ) (i j : Fin K) :
      (A * D) i j = A i j * d j := by
    rw [Matrix.mul_apply]
    calc
      (∑ l, A i l * D l j) = A i j * D j j := by
        apply Finset.sum_eq_single j
        · intro l _ hlj
          simp [D, hlj]
        · simp
      _ = A i j * d j := by simp [D]
  have hDmul (A : Matrix (Fin K) (Fin K) ℝ) (i j : Fin K) :
      (D * A) i j = d i * A i j := by
    rw [Matrix.mul_apply]
    calc
      (∑ l, D i l * A l j) = D i i * A i j := by
        apply Finset.sum_eq_single i
        · intro l _ hli
          simp [D, Ne.symm hli]
        · simp
      _ = d i * A i j := by simp [D]
  have hDD : D * D = 1 := by
    ext i j
    rw [hmulD]
    by_cases hij : i = j
    · subst j
      simpa [D] using hd_sq i
    · simp [D, hij]
  have htrans : (Q * D)ᵀ = D * Qᵀ := by rw [Matrix.transpose_mul, hDtrans]
  have hR : Orthogonal (Q * D) := by
    constructor
    · rw [htrans, Matrix.mul_assoc, ← Matrix.mul_assoc Qᵀ Q D, hQ.1, Matrix.one_mul, hDD]
    · rw [htrans, Matrix.mul_assoc, ← Matrix.mul_assoc D D Qᵀ, hDD, Matrix.one_mul, hQ.2]
  have hRdet : (Q * D).det = 1 := by rw [Matrix.det_mul, hDdet, hdet_sq]
  refine ⟨Q * D, ?_, ?_⟩
  · have hmem := (orthogonal_iff (Q * D)).mpr hR
    exact ⟨hmem, hRdet⟩
  · have hfirst : absMat (P * (Q * D)) = absMat (P * Q) := by
      ext i j
      change |(P * (Q * D)) i j| = |(P * Q) i j|
      rw [← Matrix.mul_assoc, hmulD, abs_mul, hd_abs, mul_one]
    have hsecond : absMat ((Q * D)ᵀ * P⁻¹) = absMat (Qᵀ * P⁻¹) := by
      ext i j
      change |((Q * D)ᵀ * P⁻¹) i j| = |(Qᵀ * P⁻¹) i j|
      rw [htrans, Matrix.mul_assoc, hDmul, abs_mul, hd_abs, one_mul]
    have hMP : MP P (Q * D) = MP P Q := by
      unfold MP
      rw [hfirst, hsecond]
    rw [hMP, hvalue]

private theorem prove_target : wishpool_target_prop := by
  unfold wishpool_target_prop
  intro K hK P hP
  have hKpos : 0 < K := hK
  have hgs := gsQ_attains hKpos P hP
  refine ⟨?_, hgs, special_attains hKpos P (gsQ P) ((orthogonal_iff _).mp hgs.1) hgs.2⟩
  intro Q hQ
  apply OrthogonalMinimum.trace_bound _ hKpos
  intro i
  have hQ' := (orthogonal_iff Q).mp hQ
  have hprod : (P * Q) * (Qᵀ * P⁻¹) = 1 := by
    rw [Matrix.mul_assoc P Q, ← Matrix.mul_assoc Q Qᵀ, hQ'.2,
        Matrix.one_mul, Matrix.mul_nonsing_inv _ hP]
  have hdiag := congrArg (fun A : Matrix (Fin K) (Fin K) ℝ => A i i) hprod
  change ((P * Q) * (Qᵀ * P⁻¹)) i i = (1 : Matrix (Fin K) (Fin K) ℝ) i i at hdiag
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at hdiag
  change 1 ≤ (absMat (P * Q) * absMat (Qᵀ * P⁻¹)) i i
  rw [Matrix.mul_apply, ← abs_one, ← hdiag]
  simpa only [absMat, Matrix.of_apply, abs_mul] using
    Finset.abs_sum_le_sum_abs (fun j => (P * Q) i j * (Qᵀ * P⁻¹) j i) Finset.univ

theorem wishpool_solution : wishpool_target_prop :=
  prove_target

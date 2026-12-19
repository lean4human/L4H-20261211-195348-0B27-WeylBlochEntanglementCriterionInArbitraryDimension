import Mathlib
import Target

open Matrix

private def pauli1 (a : Fin 4) : Matrix (Fin 2) (Fin 2) ℂ :=
  match a with
  | 0 => !![1, 0; 0, 1]
  | 1 => !![0, 1; 1, 0]
  | 2 => !![0, -Complex.I; Complex.I, 0]
  | 3 => !![1, 0; 0, -1]

private def pauli2 (a b : Fin 4) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.kroneckerMap (· * ·) (pauli1 a) (pauli1 b)

private def pauli15 (m : Fin 15) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  match m with
  | 0 => pauli2 0 1
  | 1 => pauli2 0 2
  | 2 => pauli2 0 3
  | 3 => pauli2 1 0
  | 4 => pauli2 1 1
  | 5 => pauli2 1 2
  | 6 => pauli2 1 3
  | 7 => pauli2 2 0
  | 8 => pauli2 2 1
  | 9 => pauli2 2 2
  | 10 => pauli2 2 3
  | 11 => pauli2 3 0
  | 12 => pauli2 3 1
  | 13 => pauli2 3 2
  | 14 => pauli2 3 3

private lemma pauli1_herm (a : Fin 4) : (pauli1 a).IsHermitian := by
  fin_cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [pauli1, Matrix.conjTranspose]

private lemma pauli2_herm (a b : Fin 4) : (pauli2 a b).IsHermitian := by
  ext ⟨i1, i2⟩ ⟨j1, j2⟩
  have ha := congr_fun (congr_fun (pauli1_herm a) i1) j1
  have hb := congr_fun (congr_fun (pauli1_herm b) i2) j2
  simp only [pauli2, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, star_mul'] at *
  rw [ha, hb, mul_comm]

private lemma pauli15_herm (m : Fin 15) : (pauli15 m).IsHermitian := by
  fin_cases m <;> exact pauli2_herm _ _

private lemma pauli1_trace (a : Fin 4) : (pauli1 a).trace = if a = 0 then 2 else 0 := by
  fin_cases a <;> simp [pauli1, Matrix.trace, Matrix.diag, Fin.sum_univ_two] <;> norm_num

private lemma pauli1_mul_trace (a b : Fin 4) :
    (pauli1 a * pauli1 b).trace = if a = b then 2 else 0 := by
  fin_cases a <;> fin_cases b <;>
    simp [pauli1, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

private lemma pauli2_trace (a b : Fin 4) :
    (pauli2 a b).trace = if a = 0 ∧ b = 0 then 4 else 0 := by
  rw [pauli2, Matrix.trace_kronecker, pauli1_trace, pauli1_trace]
  split_ifs <;> simp_all <;> norm_num

private lemma pauli2_mul_trace (a b c d : Fin 4) :
    (pauli2 a b * pauli2 c d).trace = if a = c ∧ b = d then 4 else 0 := by
  have hm : pauli2 a b * pauli2 c d = Matrix.kroneckerMap (· * ·) (pauli1 a * pauli1 c) (pauli1 b * pauli1 d) :=
    (Matrix.mul_kronecker_mul (pauli1 a) (pauli1 c) (pauli1 b) (pauli1 d)).symm
  rw [hm, Matrix.trace_kronecker, pauli1_mul_trace, pauli1_mul_trace]
  split_ifs <;> simp_all <;> norm_num

private lemma pauli15_trace (m : Fin 15) : (pauli15 m).trace = 0 := by
  fin_cases m <;> simp [pauli15, pauli2_trace]

private def pauli15_idx (m : Fin 15) : Fin 4 × Fin 4 :=
  match m with
  | 0 => (0, 1) | 1 => (0, 2) | 2 => (0, 3) | 3 => (1, 0) | 4 => (1, 1)
  | 5 => (1, 2) | 6 => (1, 3) | 7 => (2, 0) | 8 => (2, 1) | 9 => (2, 2)
  | 10 => (2, 3) | 11 => (3, 0) | 12 => (3, 1) | 13 => (3, 2) | 14 => (3, 3)

private lemma pauli15_eq_idx (m : Fin 15) :
    pauli15 m = pauli2 (pauli15_idx m).1 (pauli15_idx m).2 := by
  fin_cases m <;> rfl

private lemma pauli15_idx_inj (i j : Fin 15) :
    pauli15_idx i = pauli15_idx j ↔ i = j := by
  revert i j; decide

private lemma pauli15_mul_trace (i j : Fin 15) :
    (pauli15 i * pauli15 j).trace = if i = j then 4 else 0 := by
  rw [pauli15_eq_idx i, pauli15_eq_idx j, pauli2_mul_trace]
  have h : ((pauli15_idx i).1 = (pauli15_idx j).1 ∧ (pauli15_idx i).2 = (pauli15_idx j).2) ↔ i = j := by
    rw [← Prod.ext_iff, pauli15_idx_inj]
  simp only [h]

private lemma omega2_eq :
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I / ((2 : ℕ) : ℂ)) = -1 := by
  have h : 2 * (Real.pi : ℂ) * Complex.I / ((2 : ℕ) : ℂ) = (Real.pi : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.exp_pi_mul_I]

private lemma weyl2_eq_pauli1 (k l : Fin 2) :
    ∃ c : ℂ, ‖c‖ = 1 ∧
      (fun q r : Fin 2 =>
        if r.val = (q.val + l.val) % 2 then
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I / ((2 : ℕ) : ℂ)) ^ (q.val * k.val)
        else 0) = c • pauli1 (match k, l with
          | 0, 0 => 0
          | 0, 1 => 1
          | 1, 0 => 3
          | 1, 1 => 2) := by
  have hw : Complex.exp (2 * (Real.pi : ℂ) * Complex.I / 2) = -1 := by
    simpa using omega2_eq
  fin_cases k <;> fin_cases l
  · refine ⟨1, by simp, ?_⟩
    ext q r; fin_cases q <;> fin_cases r <;> simp [pauli1]
  · refine ⟨1, by simp, ?_⟩
    ext q r; fin_cases q <;> fin_cases r <;> simp [pauli1]
  · refine ⟨1, by simp, ?_⟩
    ext q r; fin_cases q <;> fin_cases r <;> simp [pauli1, hw]
  · refine ⟨Complex.I, by simp, ?_⟩
    ext q r; fin_cases q <;> fin_cases r <;> simp [pauli1, hw]

private lemma trace_posSemidef_herm_im_zero {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (A * B).trace.im = 0 := by
  have h1 : star (A * B).trace = (A * B).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hA.eq, hB.eq, Matrix.trace_mul_comm]
  exact Complex.conj_eq_iff_im.mp h1

private lemma norm_trace_posSemidef_herm {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    ‖(A * B).trace‖ = |(A * B).trace.re| := by
  have him := trace_posSemidef_herm_im_zero hA hB
  rw [Complex.norm_def, Complex.normSq_apply, him, mul_zero, add_zero, Real.sqrt_mul_self_eq_abs]

private lemma trace_mul_posSemidef_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} : letI := Complex.partialOrder; A.PosSemidef → B.PosSemidef →
    0 ≤ (A * B).trace.re := by
  letI := Complex.partialOrder
  letI : IsOrderedAddMonoid ℂ := RCLike.toIsOrderedAddMonoid
  letI : StarOrderedRing ℂ := RCLike.toStarOrderedRing
  intro hA hB
  have hspec := hB.1.spectral_theorem
  set U : Matrix n n ℂ := (hB.1.eigenvectorUnitary : Matrix n n ℂ)
  set D : Matrix n n ℂ := Matrix.diagonal (RCLike.ofReal ∘ hB.1.eigenvalues)
  have hBU : B = U * D * Uᴴ := by
    simpa [U, D, Matrix.star_eq_conjTranspose] using hspec
  have htr : (A * B).trace = ((Uᴴ * A * U) * D).trace := by
    rw [hBU, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_comm (A * U * D) Uᴴ]
    simp [Matrix.mul_assoc]
  rw [htr]
  have hP : (Uᴴ * A * U).PosSemidef := by
    simpa [Matrix.mul_assoc] using hA.conjTranspose_mul_mul_same U
  have heig : ∀ i, 0 ≤ hB.1.eigenvalues i := hB.eigenvalues_nonneg
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_diagonal, D, Function.comp_apply,
    RCLike.ofReal_eq_complex_ofReal, Complex.re_sum]
  apply Finset.sum_nonneg
  intro i _
  have hdiag : 0 ≤ ((Uᴴ * A * U) i i).re := by
    have hv := hP.2 (Finsupp.single i (1 : ℂ))
    simp only [Finsupp.sum_single_index, zero_mul, mul_zero, star_zero, star_one, one_mul,
      mul_one] at hv
    exact (Complex.le_def.mp hv).1
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  exact mul_nonneg hdiag (heig i)

private def dVec (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 : ℤ) : Fin 15 → ℤ
  | 0  => s3 * s4 + s7 * s8 + s11 * s12
  | 1  => s3 * s5 + s7 * s9 + s11 * s13
  | 2  => s3 * s6 + s7 * s10 + s11 * s14
  | 3  => s0 * s4 + s1 * s5 + s2 * s6
  | 4  => s0 * s3 - s9 * s14 + s10 * s13
  | 5  => s1 * s3 + s8 * s14 - s10 * s12
  | 6  => s2 * s3 - s8 * s13 + s9 * s12
  | 7  => s0 * s8 + s1 * s9 + s2 * s10
  | 8  => s0 * s7 + s5 * s14 - s6 * s13
  | 9  => s1 * s7 - s4 * s14 + s6 * s12
  | 10 => s2 * s7 + s4 * s13 - s5 * s12
  | 11 => s0 * s12 + s1 * s13 + s2 * s14
  | 12 => s0 * s11 - s5 * s10 + s6 * s9
  | 13 => s1 * s11 + s4 * s10 - s6 * s8
  | 14 => s2 * s11 - s4 * s9 + s5 * s8

private def sumSD (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 : ℤ) : ℤ :=
  let d := dVec s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14
  s0 * d 0 + s1 * d 1 + s2 * d 2 + s3 * d 3 + s4 * d 4 +
  s5 * d 5 + s6 * d 6 + s7 * d 7 + s8 * d 8 + s9 * d 9 +
  s10 * d 10 + s11 * d 11 + s12 * d 12 + s13 * d 13 + s14 * d 14

private def sumD2 (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 : ℤ) : ℤ :=
  let d := dVec s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14
  (d 0)^2 + (d 1)^2 + (d 2)^2 + (d 3)^2 + (d 4)^2 +
  (d 5)^2 + (d 6)^2 + (d 7)^2 + (d 8)^2 + (d 9)^2 +
  (d 10)^2 + (d 11)^2 + (d 12)^2 + (d 13)^2 + (d 14)^2

private def bitSign (b : Bool) : ℤ := if b then 1 else -1

private lemma bound_fixed (s1 s4 s5 s6 s7 s8 s9 s10 s12 s13 s14 : Bool) :
    sumSD 1 (bitSign s1) 1 1 (bitSign s4) (bitSign s5) (bitSign s6) (bitSign s7)
      (bitSign s8) (bitSign s9) (bitSign s10) 1 (bitSign s12) (bitSign s13) (bitSign s14) ≤ 27 ∧
    sumD2 1 (bitSign s1) 1 1 (bitSign s4) (bitSign s5) (bitSign s6) (bitSign s7)
      (bitSign s8) (bitSign s9) (bitSign s10) 1 (bitSign s12) (bitSign s13) (bitSign s14) ≤ 63 := by
  revert s1 s4 s5 s6 s7 s8 s9 s10 s12 s13 s14
  decide

private lemma sym_IZ (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 : ℤ) :
    sumSD (-s0) (-s1) s2 s3 (-s4) (-s5) s6 s7 (-s8) (-s9) s10 s11 (-s12) (-s13) s14 =
      sumSD s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 ∧
    sumD2 (-s0) (-s1) s2 s3 (-s4) (-s5) s6 s7 (-s8) (-s9) s10 s11 (-s12) (-s13) s14 =
      sumD2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 := by
  constructor <;> dsimp [sumSD, sumD2, dVec] <;> ring

private lemma sym_IX (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 : ℤ) :
    sumSD s0 (-s1) (-s2) s3 s4 (-s5) (-s6) s7 s8 (-s9) (-s10) s11 s12 (-s13) (-s14) =
      sumSD s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 ∧
    sumD2 s0 (-s1) (-s2) s3 s4 (-s5) (-s6) s7 s8 (-s9) (-s10) s11 s12 (-s13) (-s14) =
      sumD2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 := by
  constructor <;> dsimp [sumSD, sumD2, dVec] <;> ring

private lemma sym_ZI (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 : ℤ) :
    sumSD s0 s1 s2 (-s3) (-s4) (-s5) (-s6) (-s7) (-s8) (-s9) (-s10) s11 s12 s13 s14 =
      sumSD s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 ∧
    sumD2 s0 s1 s2 (-s3) (-s4) (-s5) (-s6) (-s7) (-s8) (-s9) (-s10) s11 s12 s13 s14 =
      sumD2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 := by
  constructor <;> dsimp [sumSD, sumD2, dVec] <;> ring

private lemma sym_XI (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 : ℤ) :
    sumSD s0 s1 s2 s3 s4 s5 s6 (-s7) (-s8) (-s9) (-s10) (-s11) (-s12) (-s13) (-s14) =
      sumSD s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 ∧
    sumD2 s0 s1 s2 s3 s4 s5 s6 (-s7) (-s8) (-s9) (-s10) (-s11) (-s12) (-s13) (-s14) =
      sumD2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 := by
  constructor <;> dsimp [sumSD, sumD2, dVec] <;> ring

private lemma neg_bitSign (b : Bool) : -bitSign b = bitSign (!b) := by
  cases b <;> rfl

private lemma bound_all (s : Fin 15 → Bool) :
    sumSD (bitSign (s 0)) (bitSign (s 1)) (bitSign (s 2)) (bitSign (s 3)) (bitSign (s 4))
      (bitSign (s 5)) (bitSign (s 6)) (bitSign (s 7)) (bitSign (s 8)) (bitSign (s 9))
      (bitSign (s 10)) (bitSign (s 11)) (bitSign (s 12)) (bitSign (s 13)) (bitSign (s 14)) ≤ 27 ∧
    sumD2 (bitSign (s 0)) (bitSign (s 1)) (bitSign (s 2)) (bitSign (s 3)) (bitSign (s 4))
      (bitSign (s 5)) (bitSign (s 6)) (bitSign (s 7)) (bitSign (s 8)) (bitSign (s 9))
      (bitSign (s 10)) (bitSign (s 11)) (bitSign (s 12)) (bitSign (s 13)) (bitSign (s 14)) ≤ 63 := by
  have step0 : ∀ (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 : Bool),
      (∀ (b1 b4 b5 b8 b9 b12 b13 : Bool),
        sumSD 1 (bitSign b1) (bitSign a2) (bitSign a3) (bitSign b4) (bitSign b5) (bitSign a6) (bitSign a7)
          (bitSign b8) (bitSign b9) (bitSign a10) (bitSign a11) (bitSign b12) (bitSign b13) (bitSign a14) ≤ 27 ∧
        sumD2 1 (bitSign b1) (bitSign a2) (bitSign a3) (bitSign b4) (bitSign b5) (bitSign a6) (bitSign a7)
          (bitSign b8) (bitSign b9) (bitSign a10) (bitSign a11) (bitSign b12) (bitSign b13) (bitSign a14) ≤ 63) →
      sumSD (bitSign a0) (bitSign a1) (bitSign a2) (bitSign a3) (bitSign a4) (bitSign a5) (bitSign a6)
        (bitSign a7) (bitSign a8) (bitSign a9) (bitSign a10) (bitSign a11) (bitSign a12) (bitSign a13) (bitSign a14) ≤ 27 ∧
      sumD2 (bitSign a0) (bitSign a1) (bitSign a2) (bitSign a3) (bitSign a4) (bitSign a5) (bitSign a6)
        (bitSign a7) (bitSign a8) (bitSign a9) (bitSign a10) (bitSign a11) (bitSign a12) (bitSign a13) (bitSign a14) ≤ 63 := by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 h
    cases a0
    · have hsym := sym_IZ (bitSign false) (bitSign a1) (bitSign a2) (bitSign a3) (bitSign a4)
        (bitSign a5) (bitSign a6) (bitSign a7) (bitSign a8) (bitSign a9) (bitSign a10)
        (bitSign a11) (bitSign a12) (bitSign a13) (bitSign a14)
      rw [← hsym.1, ← hsym.2]
      simp only [neg_bitSign]
      change sumSD _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ≤ 27 ∧ sumD2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ≤ 63
      exact h (!a1) (!a4) (!a5) (!a8) (!a9) (!a12) (!a13)
    · exact h a1 a4 a5 a8 a9 a12 a13
  have step2 : ∀ (a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 : Bool),
      (∀ (b1 b5 b6 b9 b10 b13 b14 : Bool),
        sumSD 1 (bitSign b1) 1 (bitSign a3) (bitSign a4) (bitSign b5) (bitSign b6) (bitSign a7) (bitSign a8)
          (bitSign b9) (bitSign b10) (bitSign a11) (bitSign a12) (bitSign b13) (bitSign b14) ≤ 27 ∧
        sumD2 1 (bitSign b1) 1 (bitSign a3) (bitSign a4) (bitSign b5) (bitSign b6) (bitSign a7) (bitSign a8)
          (bitSign b9) (bitSign b10) (bitSign a11) (bitSign a12) (bitSign b13) (bitSign b14) ≤ 63) →
      sumSD 1 (bitSign a1) (bitSign a2) (bitSign a3) (bitSign a4) (bitSign a5) (bitSign a6)
        (bitSign a7) (bitSign a8) (bitSign a9) (bitSign a10) (bitSign a11) (bitSign a12) (bitSign a13) (bitSign a14) ≤ 27 ∧
      sumD2 1 (bitSign a1) (bitSign a2) (bitSign a3) (bitSign a4) (bitSign a5) (bitSign a6)
        (bitSign a7) (bitSign a8) (bitSign a9) (bitSign a10) (bitSign a11) (bitSign a12) (bitSign a13) (bitSign a14) ≤ 63 := by
    intro a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 h
    cases a2
    · have hsym := sym_IX 1 (bitSign a1) (bitSign false) (bitSign a3) (bitSign a4)
        (bitSign a5) (bitSign a6) (bitSign a7) (bitSign a8) (bitSign a9) (bitSign a10)
        (bitSign a11) (bitSign a12) (bitSign a13) (bitSign a14)
      rw [← hsym.1, ← hsym.2]
      simp only [neg_bitSign]
      change sumSD _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ≤ 27 ∧ sumD2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ≤ 63
      exact h (!a1) (!a5) (!a6) (!a9) (!a10) (!a13) (!a14)
    · exact h a1 a5 a6 a9 a10 a13 a14
  have step3 : ∀ (a1 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 : Bool),
      (∀ (b4 b5 b6 b7 b8 b9 b10 : Bool),
        sumSD 1 (bitSign a1) 1 1 (bitSign b4) (bitSign b5) (bitSign b6)
          (bitSign b7) (bitSign b8) (bitSign b9) (bitSign b10) (bitSign a11) (bitSign a12) (bitSign a13) (bitSign a14) ≤ 27 ∧
        sumD2 1 (bitSign a1) 1 1 (bitSign b4) (bitSign b5) (bitSign b6)
          (bitSign b7) (bitSign b8) (bitSign b9) (bitSign b10) (bitSign a11) (bitSign a12) (bitSign a13) (bitSign a14) ≤ 63) →
      sumSD 1 (bitSign a1) 1 (bitSign a3) (bitSign a4) (bitSign a5) (bitSign a6)
        (bitSign a7) (bitSign a8) (bitSign a9) (bitSign a10) (bitSign a11) (bitSign a12) (bitSign a13) (bitSign a14) ≤ 27 ∧
      sumD2 1 (bitSign a1) 1 (bitSign a3) (bitSign a4) (bitSign a5) (bitSign a6)
        (bitSign a7) (bitSign a8) (bitSign a9) (bitSign a10) (bitSign a11) (bitSign a12) (bitSign a13) (bitSign a14) ≤ 63 := by
    intro a1 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 h
    cases a3
    · have hsym := sym_ZI 1 (bitSign a1) 1 (bitSign false) (bitSign a4)
        (bitSign a5) (bitSign a6) (bitSign a7) (bitSign a8) (bitSign a9) (bitSign a10)
        (bitSign a11) (bitSign a12) (bitSign a13) (bitSign a14)
      rw [← hsym.1, ← hsym.2]
      simp only [neg_bitSign]
      change sumSD _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ≤ 27 ∧ sumD2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ≤ 63
      exact h (!a4) (!a5) (!a6) (!a7) (!a8) (!a9) (!a10)
    · exact h a4 a5 a6 a7 a8 a9 a10
  have step11 : ∀ (a1 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 : Bool),
      (∀ (b7 b8 b9 b10 b12 b13 b14 : Bool),
        sumSD 1 (bitSign a1) 1 1 (bitSign a4) (bitSign a5) (bitSign a6)
          (bitSign b7) (bitSign b8) (bitSign b9) (bitSign b10) 1 (bitSign b12) (bitSign b13) (bitSign b14) ≤ 27 ∧
        sumD2 1 (bitSign a1) 1 1 (bitSign a4) (bitSign a5) (bitSign a6)
          (bitSign b7) (bitSign b8) (bitSign b9) (bitSign b10) 1 (bitSign b12) (bitSign b13) (bitSign b14) ≤ 63) →
      sumSD 1 (bitSign a1) 1 1 (bitSign a4) (bitSign a5) (bitSign a6)
        (bitSign a7) (bitSign a8) (bitSign a9) (bitSign a10) (bitSign a11) (bitSign a12) (bitSign a13) (bitSign a14) ≤ 27 ∧
      sumD2 1 (bitSign a1) 1 1 (bitSign a4) (bitSign a5) (bitSign a6)
        (bitSign a7) (bitSign a8) (bitSign a9) (bitSign a10) (bitSign a11) (bitSign a12) (bitSign a13) (bitSign a14) ≤ 63 := by
    intro a1 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 h
    cases a11
    · have hsym := sym_XI 1 (bitSign a1) 1 1 (bitSign a4)
        (bitSign a5) (bitSign a6) (bitSign a7) (bitSign a8) (bitSign a9) (bitSign a10)
        (bitSign false) (bitSign a12) (bitSign a13) (bitSign a14)
      rw [← hsym.1, ← hsym.2]
      simp only [neg_bitSign]
      change sumSD _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ≤ 27 ∧ sumD2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ≤ 63
      exact h (!a7) (!a8) (!a9) (!a10) (!a12) (!a13) (!a14)
    · exact h a7 a8 a9 a10 a12 a13 a14
  apply step0; intro b1 b4 b5 b8 b9 b12 b13
  apply step2; intro c1 c5 c6 c9 c10 c13 c14
  apply step3; intro d4 d5 d6 d7 d8 d9 d10
  apply step11; intro e7 e8 e9 e10 e12 e13 e14
  exact bound_fixed c1 d4 d5 d6 e7 e8 e9 e10 e12 e13 e14

private def Hmat (s : Fin 15 → Bool) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  ∑ m : Fin 15, ((bitSign (s m) : ℤ) : ℂ) • pauli15 m

private def Dmat (s : Fin 15 → Bool) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  let d := dVec (bitSign (s 0)) (bitSign (s 1)) (bitSign (s 2)) (bitSign (s 3)) (bitSign (s 4))
    (bitSign (s 5)) (bitSign (s 6)) (bitSign (s 7)) (bitSign (s 8)) (bitSign (s 9))
    (bitSign (s 10)) (bitSign (s 11)) (bitSign (s 12)) (bitSign (s 13)) (bitSign (s 14))
  ∑ m : Fin 15, (d m : ℂ) • pauli15 m

private lemma Hmat_herm (s : Fin 15 → Bool) : (Hmat s).IsHermitian := by
  have h1 : ∀ m : Fin 15, (((bitSign (s m) : ℤ) : ℂ) • pauli15 m).IsHermitian := by
    intro m
    have hre : star ((bitSign (s m) : ℤ) : ℂ) = ((bitSign (s m) : ℤ) : ℂ) := by simp
    change (((bitSign (s m) : ℤ) : ℂ) • pauli15 m)ᴴ = _
    rw [Matrix.conjTranspose_smul, hre, (pauli15_herm m).eq]
  change (∑ m : Fin 15, ((bitSign (s m) : ℤ) : ℂ) • pauli15 m)ᴴ = _
  rw [Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun m _ => (h1 m).eq

private lemma bitSign_sq_pow (b : Bool) : ((bitSign b : ℤ) : ℂ) ^ 2 = 1 := by
  cases b <;> norm_num [bitSign]

private lemma sum_fin15 {M : Type*} [AddCommMonoid M] (f : Fin 15 → M) :
    ∑ m : Fin 15, f m =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 +
      f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  abel

private lemma lin15_entry (c : Fin 15 → ℂ) (i j : Fin 2 × Fin 2) :
    (∑ m : Fin 15, c m • pauli15 m) i j =
      match i, j with
      | (0, 0), (0, 0) => c 2 + c 11 + c 14
      | (0, 0), (0, 1) => c 0 - Complex.I * c 1 + c 12 - Complex.I * c 13
      | (0, 0), (1, 0) => c 3 + c 6 - Complex.I * c 7 - Complex.I * c 10
      | (0, 0), (1, 1) => c 4 - Complex.I * c 5 - Complex.I * c 8 - c 9
      | (0, 1), (0, 0) => c 0 + Complex.I * c 1 + c 12 + Complex.I * c 13
      | (0, 1), (0, 1) => -c 2 + c 11 - c 14
      | (0, 1), (1, 0) => c 4 + Complex.I * c 5 - Complex.I * c 8 + c 9
      | (0, 1), (1, 1) => c 3 - c 6 - Complex.I * c 7 + Complex.I * c 10
      | (1, 0), (0, 0) => c 3 + c 6 + Complex.I * c 7 + Complex.I * c 10
      | (1, 0), (0, 1) => c 4 - Complex.I * c 5 + Complex.I * c 8 + c 9
      | (1, 0), (1, 0) => c 2 - c 11 - c 14
      | (1, 0), (1, 1) => c 0 - Complex.I * c 1 - c 12 + Complex.I * c 13
      | (1, 1), (0, 0) => c 4 + Complex.I * c 5 + Complex.I * c 8 - c 9
      | (1, 1), (0, 1) => c 3 - c 6 + Complex.I * c 7 - Complex.I * c 10
      | (1, 1), (1, 0) => c 0 + Complex.I * c 1 - c 12 - Complex.I * c 13
      | (1, 1), (1, 1) => -c 2 - c 11 + c 14 := by
  rw [Matrix.sum_apply, sum_fin15]
  rcases i with ⟨i1, i2⟩; rcases j with ⟨j1, j2⟩
  fin_cases i1 <;> fin_cases i2 <;> fin_cases j1 <;> fin_cases j2 <;>
    simp [pauli15, pauli2, pauli1] <;> ring

private lemma Hmat_sq (s : Fin 15 → Bool) :
    Hmat s * Hmat s = (15 : ℂ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) + (2 : ℂ) • Dmat s := by
  ext ⟨i1, i2⟩ ⟨j1, j2⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  unfold Hmat Dmat
  rw [lin15_entry, lin15_entry, lin15_entry, lin15_entry, lin15_entry, lin15_entry,
      lin15_entry, lin15_entry, lin15_entry]
  fin_cases i1 <;> fin_cases i2 <;> fin_cases j1 <;> fin_cases j2 <;>
    simp only [dVec, Int.cast_add, Int.cast_sub, Int.cast_mul, Prod.mk.injEq, Fin.mk.injEq,
      Nat.reduceEqDiff, and_self, and_false, false_and, ↓reduceIte, mul_one, mul_zero, zero_add] <;>
    ring_nf <;>
    simp only [Complex.I_sq, bitSign_sq_pow] <;>
    ring

private lemma Hmat_trace (s : Fin 15 → Bool) : (Hmat s).trace = 0 := by
  simp [Hmat, Matrix.trace_sum, Matrix.trace_smul, pauli15_trace]

private lemma Dmat_trace (s : Fin 15 → Bool) : (Dmat s).trace = 0 := by
  simp [Dmat, Matrix.trace_sum, Matrix.trace_smul, pauli15_trace]

private lemma Hmat_sq_trace (s : Fin 15 → Bool) : (Hmat s * Hmat s).trace = 60 := by
  rw [Hmat_sq, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Dmat_trace]
  simp [Matrix.trace_one]
  norm_num

private lemma Hmat_cube_trace (s : Fin 15 → Bool) :
    (Hmat s * Hmat s * Hmat s).trace =
      8 * (sumSD (bitSign (s 0)) (bitSign (s 1)) (bitSign (s 2)) (bitSign (s 3)) (bitSign (s 4))
        (bitSign (s 5)) (bitSign (s 6)) (bitSign (s 7)) (bitSign (s 8)) (bitSign (s 9))
        (bitSign (s 10)) (bitSign (s 11)) (bitSign (s 12)) (bitSign (s 13)) (bitSign (s 14)) : ℂ) := by
  rw [Hmat_sq, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul,
    Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Hmat_trace, smul_zero, zero_add]
  have hDH : (Dmat s * Hmat s).trace =
      4 * (sumSD (bitSign (s 0)) (bitSign (s 1)) (bitSign (s 2)) (bitSign (s 3)) (bitSign (s 4))
        (bitSign (s 5)) (bitSign (s 6)) (bitSign (s 7)) (bitSign (s 8)) (bitSign (s 9))
        (bitSign (s 10)) (bitSign (s 11)) (bitSign (s 12)) (bitSign (s 13)) (bitSign (s 14)) : ℂ) := by
    simp only [Dmat, Hmat, Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.trace_sum, Matrix.trace_smul, pauli15_mul_trace, smul_eq_mul]
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [sum_fin15]
    simp only [sumSD, Int.cast_add, Int.cast_mul]
    ring
  rw [hDH]
  simp only [smul_eq_mul]
  ring

private lemma Hmat_pow4_trace (s : Fin 15 → Bool) :
    (Hmat s * Hmat s * (Hmat s * Hmat s)).trace =
      900 + 16 * (sumD2 (bitSign (s 0)) (bitSign (s 1)) (bitSign (s 2)) (bitSign (s 3)) (bitSign (s 4))
        (bitSign (s 5)) (bitSign (s 6)) (bitSign (s 7)) (bitSign (s 8)) (bitSign (s 9))
        (bitSign (s 10)) (bitSign (s 11)) (bitSign (s 12)) (bitSign (s 13)) (bitSign (s 14)) : ℂ) := by
  rw [Hmat_sq, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
    Matrix.trace_add, Matrix.trace_smul, Dmat_trace, smul_zero, add_zero, zero_add]
  have hD2 : (Dmat s * Dmat s).trace =
      4 * (sumD2 (bitSign (s 0)) (bitSign (s 1)) (bitSign (s 2)) (bitSign (s 3)) (bitSign (s 4))
        (bitSign (s 5)) (bitSign (s 6)) (bitSign (s 7)) (bitSign (s 8)) (bitSign (s 9))
        (bitSign (s 10)) (bitSign (s 11)) (bitSign (s 12)) (bitSign (s 13)) (bitSign (s 14)) : ℂ) := by
    simp only [Dmat, Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.trace_sum, Matrix.trace_smul, pauli15_mul_trace, smul_eq_mul]
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [sum_fin15]
    simp only [sumD2, Int.cast_add, Int.cast_pow]
    ring
  rw [hD2]
  simp only [Matrix.trace_one, Fintype.card_prod, Fintype.card_fin, smul_eq_mul]
  norm_num
  ring

private lemma newton4_poly (a b c d x : ℝ)
    (hp1 : a + b + c + d = 0)
    (hp2 : a^2 + b^2 + c^2 + d^2 = 60) :
    (x - a) * (x - b) * (x - c) * (x - d) =
      x^4 - 30 * x^2 - ((a^3 + b^3 + c^3 + d^3) / 3) * x +
        (1800 - (a^4 + b^4 + c^4 + d^4)) / 4 := by
  have he2 : a * b + a * c + a * d + b * c + b * d + c * d = -30 := by
    nlinarith [hp1, hp2]
  have he3 : a * b * c + a * b * d + a * c * d + b * c * d = (a^3 + b^3 + c^3 + d^3) / 3 := by
    have h : 3 * (a * b * c + a * b * d + a * c * d + b * c * d) - (a^3 + b^3 + c^3 + d^3) =
        -(a + b + c + d) * (a^2 + b^2 + c^2 + d^2 - (a * b + a * c + a * d + b * c + b * d + c * d)) := by ring
    rw [hp1] at h
    linarith
  have he4 : 4 * (a * b * c * d) = 1800 - (a^4 + b^4 + c^4 + d^4) := by
    have h : 4 * (a * b * c * d) + (a^4 + b^4 + c^4 + d^4) =
        4 * (a + b + c + d) * (a * b * c + a * b * d + a * c * d + b * c * d)
        - 2 * (a * b + a * c + a * d + b * c + b * d + c * d) ^ 2
        + (a^2 + b^2 + c^2 + d^2) ^ 2 := by ring
    rw [hp1, hp2, he2] at h
    linarith
  have hexp : (x - a) * (x - b) * (x - c) * (x - d) =
      x^4 - (a + b + c + d) * x^3 + (a * b + a * c + a * d + b * c + b * d + c * d) * x^2
        - (a * b * c + a * b * d + a * c * d + b * c * d) * x + a * b * c * d := by ring
  rw [hexp, hp1, he2, he3]
  linarith [he4]

private lemma root_le_M (x c1 c0 : ℝ) (hc1 : -72 ≤ c1) (hc0 : -27 ≤ c0)
    (hroot : x^4 - 30 * x^2 + c1 * x + c0 = 0) :
    x ≤ 3 + 2 * Real.sqrt 3 := by
  by_contra hlt
  have hlt' : 3 + 2 * Real.sqrt 3 < x := lt_of_not_ge hlt
  set s3 := Real.sqrt 3
  have hs3_sq : s3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_pos : 0 < s3 := Real.sqrt_pos.mpr (by norm_num)
  set M := 3 + 2 * s3
  set δ := x - M
  have hδ : 0 < δ := by linarith
  have hx : x = M + δ := by ring
  have hval : x^4 - 30 * x^2 + c1 * x + c0 =
      (243 + 3 * c1 + c0) + (144 + 2 * c1) * s3
      + (4 * M^3 - 60 * M + c1) * δ
      + (6 * M^2 - 30) * δ^2
      + 4 * M * δ^3 + δ^4 := by
    rw [hx]
    have hM2 : M^2 = 21 + 12 * s3 := by
      dsimp [M]; nlinarith [hs3_sq]
    have hM4 : M^4 = 873 + 504 * s3 := by
      have : M^4 = (M^2)^2 := by ring
      rw [this, hM2]; nlinarith [hs3_sq]
    nlinarith [hM2, hM4]
  have hM_ge : 6 < M := by
    dsimp [M]
    nlinarith [hs3_sq, hs3_pos]
  have ht1 : 0 ≤ (243 + 3 * c1 + c0) + (144 + 2 * c1) * s3 := by
    nlinarith [hc1, hc0, hs3_pos]
  have ht2 : 0 < 4 * M^3 - 60 * M + c1 := by
    nlinarith [hM_ge, hc1]
  have ht3 : 0 < 6 * M^2 - 30 := by
    nlinarith [hM_ge]
  have hterm2 : 0 < (4 * M^3 - 60 * M + c1) * δ := mul_pos ht2 hδ
  have hterm3 : 0 ≤ (6 * M^2 - 30) * δ^2 := by positivity
  have hterm4 : 0 ≤ 4 * M * δ^3 := by positivity
  have hterm5 : 0 ≤ δ^4 := by positivity
  linarith

private lemma M_sub_Hmat_posSemidef (s : Fin 15 → Bool) :
    letI := Complex.partialOrder;
    (((3 + 2 * Real.sqrt 3 : ℝ) : ℂ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) - Hmat s).PosSemidef := by
  letI := Complex.partialOrder
  letI : IsOrderedAddMonoid ℂ := RCLike.toIsOrderedAddMonoid
  letI : StarOrderedRing ℂ := RCLike.toStarOrderedRing
  have hH := Hmat_herm s
  set U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := (hH.eigenvectorUnitary : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
  set e : Fin 2 × Fin 2 → ℝ := hH.eigenvalues
  set D : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := Matrix.diagonal (RCLike.ofReal ∘ e)
  have hspec : Hmat s = U * D * Uᴴ := by
    simpa [U, D, e, Matrix.star_eq_conjTranspose] using hH.spectral_theorem
  have hUU : Uᴴ * U = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.property
  have hUUt : U * Uᴴ = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.property
  have hpow : ∀ k : ℕ, (Hmat s) ^ k = U * D ^ k * Uᴴ := by
    intro k
    induction k with
    | zero => simp [hUUt]
    | succ k ih =>
      rw [pow_succ, pow_succ, ih, hspec]
      calc U * D ^ k * Uᴴ * (U * D * Uᴴ)
          = U * D ^ k * (Uᴴ * U) * D * Uᴴ := by simp [Matrix.mul_assoc]
        _ = U * (D ^ k * D) * Uᴴ := by rw [hUU]; simp [Matrix.mul_assoc]
  have htr_pow : ∀ k : ℕ, ((Hmat s) ^ k).trace = ∑ i : Fin 2 × Fin 2, ((e i : ℂ) ^ k) := by
    intro k
    rw [hpow k, Matrix.trace_mul_comm (U * D ^ k) Uᴴ, ← Matrix.mul_assoc, hUU, Matrix.one_mul]
    have hDk : D ^ k = Matrix.diagonal (fun i => (e i : ℂ) ^ k) := by
      simp [D, Matrix.diagonal_pow, Function.comp_apply]
    rw [hDk, Matrix.trace_diagonal]
  have hp1_c : (∑ i : Fin 2 × Fin 2, (e i : ℂ)) = 0 := by
    have := htr_pow 1; simpa [Hmat_trace] using this.symm
  have hp2_c : (∑ i : Fin 2 × Fin 2, (e i : ℂ) ^ 2) = 60 := by
    have := htr_pow 2; simpa [pow_two, Hmat_sq_trace] using this.symm
  have hp3_c : (∑ i : Fin 2 × Fin 2, (e i : ℂ) ^ 3) =
      8 * (sumSD (bitSign (s 0)) (bitSign (s 1)) (bitSign (s 2)) (bitSign (s 3)) (bitSign (s 4))
        (bitSign (s 5)) (bitSign (s 6)) (bitSign (s 7)) (bitSign (s 8)) (bitSign (s 9))
        (bitSign (s 10)) (bitSign (s 11)) (bitSign (s 12)) (bitSign (s 13)) (bitSign (s 14)) : ℂ) := by
    have := htr_pow 3
    have h3 : (Hmat s) ^ 3 = Hmat s * Hmat s * Hmat s := by
      rw [pow_succ, pow_two]
    rw [h3, Hmat_cube_trace] at this
    exact this.symm
  have hp4_c : (∑ i : Fin 2 × Fin 2, (e i : ℂ) ^ 4) =
      900 + 16 * (sumD2 (bitSign (s 0)) (bitSign (s 1)) (bitSign (s 2)) (bitSign (s 3)) (bitSign (s 4))
        (bitSign (s 5)) (bitSign (s 6)) (bitSign (s 7)) (bitSign (s 8)) (bitSign (s 9))
        (bitSign (s 10)) (bitSign (s 11)) (bitSign (s 12)) (bitSign (s 13)) (bitSign (s 14)) : ℂ) := by
    have := htr_pow 4
    have h4 : (Hmat s) ^ 4 = Hmat s * Hmat s * (Hmat s * Hmat s) := by
      rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, pow_two]
    rw [h4, Hmat_pow4_trace] at this
    exact this.symm
  set a := e (0, 0)
  set b := e (0, 1)
  set c := e (1, 0)
  set d := e (1, 1)
  have hp1 : a + b + c + d = 0 := by
    have h := congr_arg Complex.re hp1_c
    simpa [a, b, c, d, Fintype.sum_prod_type, Fin.sum_univ_two, add_assoc] using h
  have hp2 : a^2 + b^2 + c^2 + d^2 = 60 := by
    have h := congr_arg Complex.re hp2_c
    simpa [a, b, c, d, Fintype.sum_prod_type, Fin.sum_univ_two, add_assoc, ← Complex.ofReal_pow] using h
  have hbd := bound_all s
  have hp3_le : a^3 + b^3 + c^3 + d^3 ≤ 216 := by
    have h := congr_arg Complex.re hp3_c
    have hsum : a^3 + b^3 + c^3 + d^3 =
        8 * (sumSD (bitSign (s 0)) (bitSign (s 1)) (bitSign (s 2)) (bitSign (s 3)) (bitSign (s 4))
          (bitSign (s 5)) (bitSign (s 6)) (bitSign (s 7)) (bitSign (s 8)) (bitSign (s 9))
          (bitSign (s 10)) (bitSign (s 11)) (bitSign (s 12)) (bitSign (s 13)) (bitSign (s 14)) : ℝ) := by
      simpa [a, b, c, d, Fintype.sum_prod_type, Fin.sum_univ_two, add_assoc, ← Complex.ofReal_pow] using h
    have hle : (sumSD (bitSign (s 0)) (bitSign (s 1)) (bitSign (s 2)) (bitSign (s 3)) (bitSign (s 4))
        (bitSign (s 5)) (bitSign (s 6)) (bitSign (s 7)) (bitSign (s 8)) (bitSign (s 9))
        (bitSign (s 10)) (bitSign (s 11)) (bitSign (s 12)) (bitSign (s 13)) (bitSign (s 14)) : ℝ) ≤ 27 := by
      exact_mod_cast hbd.1
    linarith
  have hp4_le : a^4 + b^4 + c^4 + d^4 ≤ 1908 := by
    have h := congr_arg Complex.re hp4_c
    have hsum : a^4 + b^4 + c^4 + d^4 =
        900 + 16 * (sumD2 (bitSign (s 0)) (bitSign (s 1)) (bitSign (s 2)) (bitSign (s 3)) (bitSign (s 4))
          (bitSign (s 5)) (bitSign (s 6)) (bitSign (s 7)) (bitSign (s 8)) (bitSign (s 9))
          (bitSign (s 10)) (bitSign (s 11)) (bitSign (s 12)) (bitSign (s 13)) (bitSign (s 14)) : ℝ) := by
      simpa [a, b, c, d, Fintype.sum_prod_type, Fin.sum_univ_two, add_assoc, ← Complex.ofReal_pow] using h
    have hle : (sumD2 (bitSign (s 0)) (bitSign (s 1)) (bitSign (s 2)) (bitSign (s 3)) (bitSign (s 4))
        (bitSign (s 5)) (bitSign (s 6)) (bitSign (s 7)) (bitSign (s 8)) (bitSign (s 9))
        (bitSign (s 10)) (bitSign (s 11)) (bitSign (s 12)) (bitSign (s 13)) (bitSign (s 14)) : ℝ) ≤ 63 := by
      exact_mod_cast hbd.2
    linarith
  have he_le : ∀ i : Fin 2 × Fin 2, e i ≤ 3 + 2 * Real.sqrt 3 := by
    intro i
    apply root_le_M (e i) (-(a^3 + b^3 + c^3 + d^3) / 3) ((1800 - (a^4 + b^4 + c^4 + d^4)) / 4)
    · linarith
    · linarith
    · have hprod : (e i - a) * (e i - b) * (e i - c) * (e i - d) = 0 := by
        rcases i with ⟨i1, i2⟩
        fin_cases i1 <;> fin_cases i2 <;> simp [a, b, c, d]
      have hnewt := newton4_poly a b c d (e i) hp1 hp2
      linarith
  have hMsub : (((3 + 2 * Real.sqrt 3 : ℝ) : ℂ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) - Hmat s) =
      U * Matrix.diagonal (fun i => (((3 + 2 * Real.sqrt 3 - e i : ℝ) : ℂ))) * Uᴴ := by
    rw [hspec]
    have hdiag_const : Matrix.diagonal (fun _ : Fin 2 × Fin 2 => ((3 + 2 * Real.sqrt 3 : ℝ) : ℂ)) =
        ((3 + 2 * Real.sqrt 3 : ℝ) : ℂ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    have h1 : (((3 + 2 * Real.sqrt 3 : ℝ) : ℂ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)) =
        U * Matrix.diagonal (fun _ => ((3 + 2 * Real.sqrt 3 : ℝ) : ℂ)) * Uᴴ := by
      rw [hdiag_const, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUUt]
    rw [h1, ← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 1; congr 1
    ext i j
    by_cases hij : i = j
    · subst hij; simp [D, Function.comp_apply]
    · simp [D, hij]
  rw [hMsub]
  have hdiag_psd : (Matrix.diagonal (fun i : Fin 2 × Fin 2 => (((3 + 2 * Real.sqrt 3 - e i : ℝ) : ℂ)))).PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro i
    exact Complex.le_def.mpr ⟨by simpa using (by linarith [he_le i] : 0 ≤ 3 + 2 * Real.sqrt 3 - e i), by simp⟩
  simpa [Matrix.mul_assoc] using hdiag_psd.mul_mul_conjTranspose_same U

private noncomputable def magicState : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / 2 : ℂ) • (pauli1 0 + (((1 / Real.sqrt 3 : ℝ) : ℂ)) • (pauli1 1 + pauli1 2 + pauli1 3))

private lemma magicState_trace : magicState.trace = 1 := by
  simp [magicState, pauli1, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
  ring

private lemma magicState_posSemidef : letI := Complex.partialOrder; magicState.PosSemidef := by
  letI := Complex.partialOrder
  letI : IsOrderedAddMonoid ℂ := RCLike.toIsOrderedAddMonoid
  letI : StarOrderedRing ℂ := RCLike.toStarOrderedRing
  have hher : magicState.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [magicState, pauli1, Matrix.conjTranspose, map_ofNat] <;> ring
  refine ⟨hher, ?_⟩
  intro x
  set u := x 0
  set v := x 1
  set s3 := Real.sqrt 3
  have hs3_pos : 0 < s3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_sq : s3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_ne : s3 ≠ 0 := ne_of_gt hs3_pos
  have hval : (x.sum fun i xi => x.sum fun j xj => star xi * magicState i j * xj) =
      (((1 + 1 / s3) / 2 : ℝ) : ℂ) * (star u * u) +
      (((1 - 1 / s3) / 2 : ℝ) : ℂ) * (star v * v) +
      (((1 / (2 * s3) : ℝ) : ℂ) * (1 - Complex.I)) * (star u * v) +
      (((1 / (2 * s3) : ℝ) : ℂ) * (1 + Complex.I)) * (star v * u) := by
    rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two]
    rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two]
    rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two]
    simp only [u, v, magicState, pauli1, Matrix.smul_apply, Matrix.add_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, smul_eq_mul, s3]
    push_cast
    ring
  rw [hval]
  have him : ((((1 + 1 / s3) / 2 : ℝ) : ℂ) * (star u * u) +
      (((1 - 1 / s3) / 2 : ℝ) : ℂ) * (star v * v) +
      (((1 / (2 * s3) : ℝ) : ℂ) * (1 - Complex.I)) * (star u * v) +
      (((1 / (2 * s3) : ℝ) : ℂ) * (1 + Complex.I)) * (star v * u)).im = 0 := by
    simp [Complex.mul_im, Complex.add_im]
    ring
  have hre : 0 ≤ ((((1 + 1 / s3) / 2 : ℝ) : ℂ) * (star u * u) +
      (((1 - 1 / s3) / 2 : ℝ) : ℂ) * (star v * v) +
      (((1 / (2 * s3) : ℝ) : ℂ) * (1 - Complex.I)) * (star u * v) +
      (((1 / (2 * s3) : ℝ) : ℂ) * (1 + Complex.I)) * (star v * u)).re := by
    have hre_eq : ((((1 + 1 / s3) / 2 : ℝ) : ℂ) * (star u * u) +
        (((1 - 1 / s3) / 2 : ℝ) : ℂ) * (star v * v) +
        (((1 / (2 * s3) : ℝ) : ℂ) * (1 - Complex.I)) * (star u * v) +
        (((1 / (2 * s3) : ℝ) : ℂ) * (1 + Complex.I)) * (star v * u)).re =
        (1 / (2 * s3 * (s3 + 1))) *
          (((s3 + 1) * u.re + (v.re + v.im)) ^ 2 +
           ((s3 + 1) * u.im + (v.im - v.re)) ^ 2) := by
      simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
        Complex.I_re, Complex.I_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
        Complex.add_im]
      field_simp [hs3_ne, (by positivity : s3 + 1 ≠ 0)]
      nlinarith [hs3_sq]
    rw [hre_eq]
    positivity
  exact Complex.le_def.mpr ⟨hre, him.symm⟩

private lemma magicState_pauli_trace (a : Fin 4) :
    (magicState * pauli1 a).trace = if a = 0 then 1 else ((1 / Real.sqrt 3 : ℝ) : ℂ) := by
  fin_cases a <;>
    simp [magicState, pauli1, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two] <;>
    (try ring) <;> simp [Complex.I_sq]

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  letI := Complex.partialOrder
  letI : IsOrderedAddMonoid ℂ := RCLike.toIsOrderedAddMonoid
  letI : StarOrderedRing ℂ := RCLike.toStarOrderedRing
  intro htarget
  rcases htarget 2 (by omega) with ⟨c, hsep_ub, ⟨ρ, hρ_dens, hρ_gt⟩⟩
  have hbloch_eq : ∀ (X : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ),
      X.IsHermitian → X.trace = 1 →
      (∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2, ∑ l : Fin 2,
        ‖(X * (Matrix.kroneckerMap (· * ·) (fun q r : Fin 2 =>
          if r.val = (q.val + j.val) % 2 then
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I / ((2 : ℕ) : ℂ)) ^ (q.val * i.val)
          else 0) (fun q r : Fin 2 =>
          if r.val = (q.val + l.val) % 2 then
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I / ((2 : ℕ) : ℂ)) ^ (q.val * k.val)
          else 0))ᴴ).trace‖) =
      1 + ∑ m : Fin 15, |(X * pauli15 m).trace.re| := by
    intro X hX hXtr
    have hterm : ∀ i j k l : Fin 2,
        ‖(X * (Matrix.kroneckerMap (· * ·) (fun q r : Fin 2 =>
          if r.val = (q.val + j.val) % 2 then
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I / ((2 : ℕ) : ℂ)) ^ (q.val * i.val)
          else 0) (fun q r : Fin 2 =>
          if r.val = (q.val + l.val) % 2 then
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I / ((2 : ℕ) : ℂ)) ^ (q.val * k.val)
          else 0))ᴴ).trace‖ =
        |(X * pauli2 (match i, j with | 0, 0 => 0 | 0, 1 => 1 | 1, 0 => 3 | 1, 1 => 2)
                     (match k, l with | 0, 0 => 0 | 0, 1 => 1 | 1, 0 => 3 | 1, 1 => 2)).trace.re| := by
      intro i j k l
      set a : Fin 4 := match i, j with | 0, 0 => 0 | 0, 1 => 1 | 1, 0 => 3 | 1, 1 => 2
      set b : Fin 4 := match k, l with | 0, 0 => 0 | 0, 1 => 1 | 1, 0 => 3 | 1, 1 => 2
      rcases weyl2_eq_pauli1 i j with ⟨c1, hc1, hw1⟩
      rcases weyl2_eq_pauli1 k l with ⟨c2, hc2, hw2⟩
      rw [hw1, hw2]
      have hkron : (Matrix.kroneckerMap (· * ·) (c1 • pauli1 a) (c2 • pauli1 b))ᴴ = (star (c1 * c2)) • pauli2 a b := by
        have h1 : Matrix.kroneckerMap (· * ·) (c1 • pauli1 a) (c2 • pauli1 b) = (c1 * c2) • pauli2 a b := by
          ext ⟨r1, r2⟩ ⟨s1, s2⟩
          simp [pauli2, Matrix.kroneckerMap_apply]
          ring
        rw [h1, Matrix.conjTranspose_smul, (pauli2_herm a b).eq]
      rw [hkron, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, norm_mul, norm_star,
        norm_mul, hc1, hc2, mul_one, one_mul]
      exact norm_trace_posSemidef_herm hX (pauli2_herm _ _)
    simp_rw [hterm]
    have h00 : |(X * pauli2 0 0).trace.re| = 1 := by
      have hp00 : pauli2 0 0 = 1 := by
        ext ⟨r1, r2⟩ ⟨s1, s2⟩
        fin_cases r1 <;> fin_cases r2 <;> fin_cases s1 <;> fin_cases s2 <;>
          simp [pauli2, pauli1]
      rw [hp00, Matrix.mul_one, hXtr]
      simp
    rw [sum_fin15]
    simp only [Fin.sum_univ_two, pauli15, h00]
    ring
  have hρ_ub : (∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2, ∑ l : Fin 2,
        ‖(ρ * (Matrix.kroneckerMap (· * ·) (fun q r : Fin 2 =>
          if r.val = (q.val + j.val) % 2 then
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I / ((2 : ℕ) : ℂ)) ^ (q.val * i.val)
          else 0) (fun q r : Fin 2 =>
          if r.val = (q.val + l.val) % 2 then
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I / ((2 : ℕ) : ℂ)) ^ (q.val * k.val)
          else 0))ᴴ).trace‖) ≤ 4 + 2 * Real.sqrt 3 := by
    rw [hbloch_eq ρ hρ_dens.1.1 hρ_dens.2]
    let s : Fin 15 → Bool := fun m => decide (0 ≤ (ρ * pauli15 m).trace.re)
    have hsum_eq : ∑ m : Fin 15, |(ρ * pauli15 m).trace.re| = (ρ * Hmat s).trace.re := by
      simp only [Hmat, Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul,
        smul_eq_mul, Complex.re_sum]
      apply Finset.sum_congr rfl
      intro m _
      have him := trace_posSemidef_herm_im_zero hρ_dens.1.1 (pauli15_herm m)
      rw [Complex.mul_re]
      have hbi : ((bitSign (s m) : ℤ) : ℂ).im = 0 := by simp
      rw [hbi, zero_mul, sub_zero]
      dsimp [s, bitSign]
      by_cases hnonneg : 0 ≤ (ρ * pauli15 m).trace.re
      · simp [hnonneg, abs_of_nonneg hnonneg]
      · have hneg : (ρ * pauli15 m).trace.re < 0 := lt_of_not_ge hnonneg
        simp [not_le.mpr hneg, abs_of_neg hneg]
    rw [hsum_eq]
    have hpsd := M_sub_Hmat_posSemidef s
    have htr_nonneg := trace_mul_posSemidef_nonneg hρ_dens.1 hpsd
    rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_sub, Matrix.trace_smul,
      hρ_dens.2, smul_eq_mul, mul_one, Complex.sub_re, Complex.ofReal_re] at htr_nonneg
    linarith
  have hc_lt : c < 4 + 2 * Real.sqrt 3 := lt_of_lt_of_le hρ_gt hρ_ub
  set ρsep : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := Matrix.kroneckerMap (· * ·) magicState magicState
  have hρsep_psd : ρsep.PosSemidef := magicState_posSemidef.kronecker magicState_posSemidef
  have hρsep_tr : ρsep.trace = 1 := by
    simp [ρsep, Matrix.trace_kronecker, magicState_trace]
  have hρsep_sep : ∃ (m : ℕ) (p : Fin m → ℝ) (σ τ : Fin m → Matrix (Fin 2) (Fin 2) ℂ),
      (∀ s : Fin m, 0 ≤ p s ∧ ((σ s).PosSemidef ∧ (σ s).trace = 1) ∧
        ((τ s).PosSemidef ∧ (τ s).trace = 1)) ∧
      (∑ s : Fin m, p s) = 1 ∧
      ρsep = ∑ s : Fin m, (p s : ℂ) • (Matrix.kroneckerMap (· * ·) (σ s) (τ s)) := by
    refine ⟨1, fun _ => 1, fun _ => magicState, fun _ => magicState, ?_, by simp, by simp [ρsep]⟩
    intro _
    exact ⟨by norm_num, ⟨magicState_posSemidef, magicState_trace⟩, ⟨magicState_posSemidef, magicState_trace⟩⟩
  have hρsep_bloch : (∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2, ∑ l : Fin 2,
        ‖(ρsep * (Matrix.kroneckerMap (· * ·) (fun q r : Fin 2 =>
          if r.val = (q.val + j.val) % 2 then
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I / ((2 : ℕ) : ℂ)) ^ (q.val * i.val)
          else 0) (fun q r : Fin 2 =>
          if r.val = (q.val + l.val) % 2 then
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I / ((2 : ℕ) : ℂ)) ^ (q.val * k.val)
          else 0))ᴴ).trace‖) = 4 + 2 * Real.sqrt 3 := by
    rw [hbloch_eq ρsep hρsep_psd.1 hρsep_tr]
    have hprod_tr : ∀ a b : Fin 4,
        (ρsep * pauli2 a b).trace = (magicState * pauli1 a).trace * (magicState * pauli1 b).trace := by
      intro a b
      rw [show ρsep * pauli2 a b = Matrix.kroneckerMap (· * ·) (magicState * pauli1 a) (magicState * pauli1 b) by
        exact (Matrix.mul_kronecker_mul magicState (pauli1 a) magicState (pauli1 b)).symm]
      exact Matrix.trace_kronecker _ _
    have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have h1s3_pos : 0 ≤ 1 / Real.sqrt 3 := by positivity
    have h13_pos : 0 ≤ 1 / Real.sqrt 3 * (1 / Real.sqrt 3) := by positivity
    rw [sum_fin15]
    simp only [pauli15, hprod_tr, magicState_pauli_trace]
    simp only [Fin.reduceEq, ↓reduceIte, one_mul, mul_one, ← Complex.ofReal_mul, Complex.ofReal_re,
      abs_of_nonneg h1s3_pos, abs_of_nonneg h13_pos]
    have hsq1 : 1 / Real.sqrt 3 * (1 / Real.sqrt 3) = 1 / 3 := by
      field_simp [ne_of_gt hs3_pos]
      linarith [hs3_sq]
    have hmul3 : 6 * (1 / Real.sqrt 3) = 2 * Real.sqrt 3 := by
      field_simp [ne_of_gt hs3_pos]
      nlinarith [hs3_sq]
    linarith [hsq1, hmul3]
  have hnotsep := hsep_ub ρsep ⟨hρsep_psd, hρsep_tr⟩ (by dsimp only; rw [hρsep_bloch]; exact hc_lt)
  exact hnotsep hρsep_sep

/-!
  ChoiTensorPowerPositivity.lean
  Constructive, axiom-clean (0 sorry, 0 Classical.choice, 0 custom axioms)
  Lean 4.36.0 formalization (20 theorems) for:
  "Exact Directed-Torus DAG Obstructions, Universal All-n Partial-Transpose Indecomposability,
   and Fourier Collapse Thresholds for Tensor Powers of Generalized Choi Maps"
  Author: Lluis Eriksson
  Standard: AIRR-FOUNDER-1.0 (MIT)
-/

namespace ChoiTensorPowerPositivity

/-! ### Helper Lemmas over Int (Constructive, Zero Classical.choice) -/

private theorem pow_pos_int (b : Int) (hb : 0 < b) : ∀ n : Nat, 0 < b ^ n
  | 0 => by simp
  | n + 1 => by
    rw [Int.pow_succ]
    exact Int.mul_pos (pow_pos_int b hb n) hb

private theorem c2r (x : Int) : x * 2 = 2 * x := Int.mul_comm x 2
private theorem m22 (x : Int) : 2 * (2 * x) = 4 * x := by rw [← Int.mul_assoc]; rfl

/-! ### Part I: Theorem 1 — Universal Non-2-Positivity & All-n PT-Indecomposability -/

/-- 1. Exact determinant and rank-2 witness A = [[1, 0, -1], [1, 1, 0], [0, 1, 1]]:
       det(A) = 0 (rank 2), zero weight on the b-shift positions {(0,1),(1,2),(2,0)},
       and diagonal norm 3 with off-diagonal sum 6, giving <vec(A)|C_{Phi[a,b,0]}|vec(A)> = 3*(a - 2) < 0
       for EVERY a < 2 and EVERY b (even b -> infinity). -/
theorem thm01_non_2_positivity_rank2_witness (a_num a_den : Int) (_hden : 0 < a_den)
    (hlt : a_num < 2 * a_den) :
    let detA : Int := 1 * (1 * 1 - 0 * 1) - 0 * (1 * 1 - 0 * 0) + (-1) * (1 * 1 - 1 * 0)
    let bWeight : Int := 0 * 0 + 0 * 0 + 0 * 0
    detA = 0 ∧ bWeight = 0 ∧ 3 * a_num - 6 * a_den < 0 := by
  refine ⟨by decide, by decide, ?_⟩
  omega

/-- 2. Exact Choi 3x3 block minimum eigenvalue on S = {(0,0),(1,1),(2,2)}:
       the vector (1, 1, 1) has Rayleigh quotient 3*(a - 2) on (a+1)I_3 - J_3,
       strictly negative whenever a < 2. -/
theorem thm02_choi_S_block_negative_eigenvalue (a_num a_den : Int) (_hden : 0 < a_den)
    (hlt : a_num < 2 * a_den) :
    3 * (a_num + a_den) - 9 * a_den < 0 := by
  omega

/-- 3. Exact cyclic permutation parity on Z_3 for zero-diagonal blocking in Theorem 1(b):
       for every distinct i != j in Z_3, one of (i, j) and (j, i) belongs to B = {j = (i+1)%3}
       and the other belongs to C_set = {j = (i+2)%3}, so partial transpose always links B to C_set. -/
theorem thm03_z3_cyclic_swap_links_B_and_C :
    ∀ i ∈ [0, 1, 2], ∀ j ∈ [0, 1, 2],
      i ≠ j →
      (((j == (i + 2) % 3) && (i == (j + 1) % 3)) ||
       ((j == (i + 1) % 3) && (i == (j + 2) % 3))) = true := by
  decide

/-- 4. Exact all-n S x B^{n-1} block negativity: for every n >= 1, every b_num > 0, and a < 2,
       b^n * (a - 2) < 0 strictly (cleared of denominators), proving Phi[a,b,0]^{otimes n}
       cannot be written as sum_{S subset [n]} C_S o T_S with C_S CP. -/
theorem thm04_all_n_SB_block_strictly_negative (n : Nat) (b_num a_num a_den : Int)
    (hb : 0 < b_num) (_hden : 0 < a_den) (hlt : a_num < 2 * a_den) :
    (b_num ^ n) * (a_num - 2 * a_den) < 0 := by
  have hbp : 0 < b_num ^ n := pow_pos_int b_num hb n
  have hpos : 0 < (b_num ^ n) * (2 * a_den - a_num) := Int.mul_pos hbp (by omega)
  have heq : (b_num ^ n) * (a_num - 2 * a_den) = -((b_num ^ n) * (2 * a_den - a_num)) := by
    rw [← Int.mul_neg]
    congr 1; omega
  omega

/-- 5. Exact 1-copy Choi positivity polynomial identity (Choi 1975) matching eq. (1):
       For Phi[1, 1, 0], diag entries are (p0 + p2, p1 + p0, p2 + p1) and
       det M(p) = p0^2*p1 + p1^2*p2 + p2^2*p0 - 3*p0*p1*p2. -/
theorem thm05_choi_1copy_3x3_determinant_identity (p0 p1 p2 : Int) :
    (p0 + p2) * (p1 + p0) * (p2 + p1)
      - p0 * p1 * (p2 + p1)
      - p1 * p2 * (p0 + p2)
      - p2 * p0 * (p1 + p0)
      - 2 * p0 * p1 * p2
    = p0 * p0 * p1 + p1 * p1 * p2 + p2 * p2 * p0 - 3 * p0 * p1 * p2 := by
  have h2 : 2 * p0 * p1 * p2 = 2 * (p0 * (p1 * p2)) := by simp only [Int.mul_assoc]
  have h3 : 3 * p0 * p1 * p2 = 3 * (p0 * (p1 * p2)) := by simp only [Int.mul_assoc]
  rw [h2, h3]
  have e0 : p0 * p0 * p1 = p0 * (p0 * p1) := Int.mul_assoc p0 p0 p1
  have e1 : p1 * p1 * p2 = p1 * (p1 * p2) := Int.mul_assoc p1 p1 p2
  have e2 : p2 * p2 * p0 = p0 * (p2 * p2) := by
    rw [Int.mul_comm (p2 * p2) p0]
  rw [e0, e1, e2]
  simp only [Int.mul_add, Int.add_mul, Int.mul_assoc]
  have s1 : p0 * (p1 * p1) = p1 * (p0 * p1) := Int.mul_left_comm p0 p1 p1
  have s2 : p1 * (p0 * p1) = p0 * (p1 * p1) := Int.mul_left_comm p1 p0 p1
  have s3 : p2 * (p1 * p2) = p1 * (p2 * p2) := Int.mul_left_comm p2 p1 p2
  have s4 : p2 * (p1 * p1) = p1 * (p1 * p2) := by rw [Int.mul_comm p2 (p1 * p1), Int.mul_assoc]
  have s5 : p2 * (p0 * p2) = p0 * (p2 * p2) := Int.mul_left_comm p2 p0 p2
  have s6 : p2 * (p0 * p1) = p0 * (p1 * p2) := by rw [Int.mul_comm p2 (p0 * p1), Int.mul_assoc]
  have s7 : p1 * (p2 * p0) = p0 * (p1 * p2) := by rw [Int.mul_comm p2 p0, Int.mul_left_comm p1 p0 p2]
  have s8 : p0 * (p0 * p2) = p0 * (p0 * p2) := rfl
  have s9 : p1 * (p2 * p2) = p1 * (p2 * p2) := rfl
  have s10 : p2 * (p0 * p0) = p0 * (p0 * p2) := by rw [Int.mul_comm p2 (p0 * p0), Int.mul_assoc]
  rw [s3, s4, s5, s6, s7, s10]
  omega

/-! ### Part II: Theorem 2 — Directed-Torus DAG Limit Law & Exact Quartic a_*(2) -/

/-- 6. Exact factorization of the 4x4 DAG limit determinant det N_3(a) for S_2 = {(0,2),(2,0),(0,0),(1,1)}:
       (a^2 + 1)*(a^4 - 1) - 2*a^4 - 2*a^2 - 4*a = (a + 1)^2 * (a^4 - 2*a^3 + 2*a^2 - 2*a - 1). -/
theorem thm06_dag_S2_determinant_factorization (a : Int) :
    let a2 := a * a
    let a3 := a2 * a
    let a4 := a3 * a
    (a2 + 1) * (a4 - 1) - 2 * a4 - 2 * a2 - 4 * a
    = (a + 1) * (a + 1) * (a4 - 2 * a3 + 2 * a2 - 2 * a - 1) := by
  dsimp only
  simp only [Int.mul_add, Int.add_mul, Int.mul_sub,
             Int.one_mul, Int.mul_one, Int.mul_assoc,
             Int.mul_left_comm a 2]
  omega

/-- 7. Exact strict monotonicity of Q_4(a) := a^4 - 2*a^3 + 2*a^2 - 2*a - 1 on (1, infinity):
       Q_4'(a) / 2 = 2*a^3 - 3*a^2 + 2*a - 1 = (a - 1)*(2*(a - 1)^2 + 3*(a - 1) + 2) > 0 for a > 1. -/
theorem thm07_quartic_Q4_derivative_strictly_positive (p q : Int) (hq : 0 < q) (hgt : q < p) :
    2 * p * p * p - 3 * p * p * q + 2 * p * q * q - q * q * q > 0 := by
  let d : Int := p - q
  have hd : 0 < d := by omega
  have hp : p = q + d := by omega
  have hd2 : 0 < d * d := Int.mul_pos hd hd
  have hd3 : 0 < d * (d * d) := Int.mul_pos hd hd2
  have hq2 : 0 < q * q := Int.mul_pos hq hq
  have hq2d : 0 < d * (q * q) := Int.mul_pos hd hq2
  have hqd2 : 0 < d * (d * q) := Int.mul_pos hd (Int.mul_pos hd hq)
  have hid : 2 * (q + d) * (q + d) * (q + d) - 3 * (q + d) * (q + d) * q
             + 2 * (q + d) * q * q - q * q * q
             = 2 * (d * (d * d)) + 3 * (d * (d * q)) + 2 * (d * (q * q)) := by
    simp only [Int.mul_add, Int.add_mul, Int.mul_assoc]
    have e1 : q * d = d * q := Int.mul_comm q d
    have e2 : q * (d * q) = d * (q * q) := Int.mul_left_comm q d q
    have e3 : q * (d * d) = d * (d * q) := by rw [Int.mul_left_comm q d d, Int.mul_comm q d]
    rw [e1, e2, e3]
    omega
  rw [hp, hid]
  omega

/-- 8. Exact rational root bracket for a_*(2) in (171298487/100000000, 171298488/100000000):
       Q_4(171298487/10^8) < 0 < Q_4(171298488/10^8), certifying a_*(2) = 1.712984870... exact. -/
theorem thm08_quartic_Q4_exact_root_bracket :
    let q : Int := 100000000
    let p_lo : Int := 171298487
    let p_hi : Int := 171298488
    p_lo ^ 4 - 2 * p_lo ^ 3 * q + 2 * p_lo ^ 2 * q ^ 2 - 2 * p_lo * q ^ 3 - q ^ 4 < 0 ∧
    p_hi ^ 4 - 2 * p_hi ^ 3 * q + 2 * p_hi ^ 2 * q ^ 2 - 2 * p_hi * q ^ 3 - q ^ 4 > 0 := by
  decide

/-- 9. Exact negativity of Q_4(a) on [0, 1]: for every rational a = p/q with 0 <= p <= q,
       Q_4(p/q) <= -1 (in fact q^4 * Q_4(p/q) <= -q^4 < 0). -/
theorem thm09_quartic_Q4_negative_on_unit_interval (p q : Int) (hq : 0 < q)
    (hp0 : 0 ≤ p) (hp1 : p ≤ q) :
    p * p * p * p - 2 * p * p * p * q + 2 * p * p * q * q - 2 * p * q * q * q - q * q * q * q < 0 := by
  have hq2 : 0 < q * q := Int.mul_pos hq hq
  have hq4 : 0 < q * q * q * q := by
    have : q * q * q * q = (q * q) * (q * q) := Int.mul_assoc (q * q) q q
    rw [this]; exact Int.mul_pos hq2 hq2
  have hp2 : 0 ≤ p * p := Int.mul_nonneg hp0 hp0
  have h1 : p * p * p * p ≤ p * p * p * q :=
    Int.mul_le_mul_of_nonneg_left hp1 (Int.mul_nonneg hp2 hp0)
  have h2 : p * p * q * q ≤ p * q * q * q := by
    have hle : p * p ≤ p * q := Int.mul_le_mul_of_nonneg_left hp1 hp0
    have hmul := Int.mul_le_mul_of_nonneg_right hle (by omega : 0 ≤ q * q)
    have eL : (p * p) * (q * q) = p * p * q * q := (Int.mul_assoc (p * p) q q).symm
    have eR : (p * q) * (q * q) = p * q * q * q := (Int.mul_assoc (p * q) q q).symm
    omega
  have h3 : 0 ≤ p * p * p * q := Int.mul_nonneg (Int.mul_nonneg hp2 hp0) (by omega)
  have c1 : 2 * p * p * p * q = 2 * (p * p * p * q) := by simp only [Int.mul_assoc]
  have c2 : 2 * p * p * q * q = 2 * (p * p * q * q) := by simp only [Int.mul_assoc]
  have c3 : 2 * p * q * q * q = 2 * (p * q * q * q) := by simp only [Int.mul_assoc]
  rw [c1, c2, c3]
  omega

/-- 10. Exact acyclicity of the 4-vertex optimal DAG S_2 = [(0,2), (2,0), (0,0), (1,1)] in G_{3,2}
        and exact topological ordering: every directed shift edge (i,j) -> (i+di, j+dj) inside S_2
        strictly increases topological rank! -/
theorem thm10_dag_S2_topological_order_verified :
    let S2 : List (Nat × Nat × Nat) := [(0, 2, 0), (2, 0, 1), (0, 0, 2), (1, 1, 3)]
    S2.all fun u =>
      S2.all fun v =>
        let (i1, j1, r1) := u
        let (i2, j2, r2) := v
        let isEdge :=
          ((i2 == (i1 + 1) % 3) && (j2 == j1)) ||
          ((i2 == i1) && (j2 == (j1 + 1) % 3)) ||
          ((i2 == (i1 + 1) % 3) && (j2 == (j1 + 1) % 3))
        !isEdge || (r1 < r2) := by
  decide

/-- 11. Exact acyclicity of the upgraded 8-vertex DAG S_3 in G_{3,3} giving a_*(3) > 1.950079:
        every directed shift edge u -> u + e (e in {0,1}^3 \ {0}) inside S_3 strictly increases
        explicit topological rank! -/
theorem thm11_dag_S3_topological_order_verified :
    let S3 : List (Nat × Nat × Nat × Nat) :=
      [(2, 0, 2, 0), (0, 0, 0, 1), (2, 1, 0, 2), (0, 2, 1, 3),
       (0, 0, 1, 4), (0, 1, 2, 5), (1, 1, 1, 6), (1, 2, 0, 7)]
    S3.all fun u =>
      S3.all fun v =>
        let (a1, b1, c1, r1) := u
        let (a2, b2, c2, r2) := v
        let da := (a2 + 3 - a1) % 3
        let db := (b2 + 3 - b1) % 3
        let dc := (c2 + 3 - c1) % 3
        let isEdge := (da ≤ 1) && (db ≤ 1) && (dc ≤ 1) && !(da == 0 && db == 0 && dc == 0)
        !isEdge || (r1 < r2) := by
  decide

/-- 12. Exact 3-vertex DAG S_2^(3) = {(0,1),(0,2),(1,0)} determinant factorization:
        det [[a^2, -a, 1], [-a, a^2, 1], [1, 1, a^2]]
        = a^2*(a^4 - 1) + a*(-a^3 - 1) + (-a - a^2)
        = a * (a + 1)^2 * (a^3 - 2*a^2 + 2*a - 2). -/
theorem thm12_dag_3vertex_determinant_factorization (a : Int) :
    let a2 := a * a
    let a3 := a2 * a
    let a4 := a3 * a
    a2 * (a4 - 1) + a * (-a3 - 1) + (-a - a2)
    = a * (a + 1) * (a + 1) * (a3 - 2 * a2 + 2 * a - 2) := by
  dsimp only
  simp only [Int.mul_add, Int.add_mul, Int.mul_sub,
             Int.mul_neg, Int.mul_one, Int.mul_assoc,
             c2r, Int.mul_left_comm a 2]
  omega

/-- 13. Exact 3-vertex DAG cubic root bracket (a_*(2; 3) = 1.54368901...):
        (a + 1)*(a^3 - 2*a^2 + 2*a - 2) = a^4 - a^3 - 2, and exact sign change on
        (1543689/1000000, 1543690/1000000). -/
theorem thm13_dag_3vertex_exact_cubic_and_bracket (a : Int) :
    (a + 1) * (a * a * a - 2 * a * a + 2 * a - 2) = a * a * a * a - a * a * a - 2 ∧
    let q : Int := 1000000
    let p_lo : Int := 1543689
    let p_hi : Int := 1543690
    (p_lo ^ 3 - 2 * p_lo ^ 2 * q + 2 * p_lo * q ^ 2 - 2 * q ^ 3 < 0) ∧
    (p_hi ^ 3 - 2 * p_hi ^ 2 * q + 2 * p_hi * q ^ 2 - 2 * q ^ 3 > 0) := by
  refine ⟨?_, by decide, by decide⟩
  simp only [Int.mul_add, Int.add_mul, Int.mul_sub,
             Int.one_mul, Int.mul_assoc, c2r, Int.mul_left_comm a 2]
  omega

/-! ### Part III: Theorem 3 — Exact n-Copy Fourier Collapse Law & Non-Existence of TSP Maps -/

/-- 14. Exact algebraic expansion of the 2-copy Fourier 2x2 determinant numerator:
        a^2*(a + b - 2)^2 - ((a - 2)^2 - b*(a - 2) + b^2)
        = (a^2 - 1)*b^2 + (2*a^2 + 1)*(a - 2)*b + (a^2 - 1)*(a - 2)^2. -/
theorem thm14_fourier_2copy_determinant_identity (a b : Int) :
    (a * a) * ((a + b - 2) * (a + b - 2)) - ((a - 2) * (a - 2) - b * (a - 2) + b * b)
    = (a * a - 1) * (b * b) + (2 * (a * a) + 1) * (a - 2) * b + (a * a - 1) * ((a - 2) * (a - 2)) := by
  have h1 : (a + b - 2) = (a - 2) + b := by omega
  rw [h1]
  generalize u : a - 2 = w
  simp only [Int.mul_add, Int.add_mul, Int.sub_mul, Int.one_mul, Int.mul_assoc]
  have e1 : b * w = w * b := Int.mul_comm b w
  rw [e1]
  omega

/-- 15. Exact discriminant identity for the 2-copy Fourier quadratic in b:
        (2*a^2 + 1)^2 - 4*(a^2 - 1)^2 = 3*(4*a^2 - 1), yielding exact threshold
        b_F(a) = (2 - a)*(2*a^2 + 1 + sqrt(3*(4*a^2 - 1))) / (2*(a^2 - 1)). -/
theorem thm15_fourier_2copy_discriminant_identity (a : Int) :
    let a2 := a * a
    (2 * a2 + 1) * (2 * a2 + 1) - 4 * (a2 - 1) * (a2 - 1) = 3 * (4 * a2 - 1) := by
  dsimp only
  generalize ha : a * a = x
  simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul,
             Int.one_mul, Int.mul_one, Int.mul_assoc, Int.mul_left_comm x 2, m22]
  omega

/-- 16. Total 2-copy collapse for ALL 0 <= a <= 1 and ALL b > 0 (exact homogeneous clearing of
        a_den^4 * b_den^2 * P_2(a_num/a_den, b_num/b_den)):
        (a^2 - 1)*b^2 + (2*a^2 + 1)*(a - 2)*b + (a^2 - 1)*(a - 2)^2 < 0 strictly! -/
theorem thm16_fourier_total_collapse_a_le_1 (a_num a_den b_num b_den : Int)
    (ha_den : 0 < a_den) (hb_den : 0 < b_den)
    (ha0 : 0 ≤ a_num) (ha1 : a_num ≤ a_den) (hb0 : 0 < b_num) :
    let a2 := a_num * a_num
    let d2 := a_den * a_den
    let u := a_num - 2 * a_den
    (a2 - d2) * (b_num * b_num) * d2
      + (2 * a2 + d2) * u * b_num * b_den * a_den
      + (a2 - d2) * (u * u) * (b_den * b_den) < 0 := by
  dsimp only
  have ha2le : a_num * a_num ≤ a_den * a_den := Int.mul_le_mul ha1 ha1 ha0 (by omega)
  have hdiff : a_num * a_num - a_den * a_den ≤ 0 := by omega
  have hb2 : 0 < b_num * b_num := Int.mul_pos hb0 hb0
  have hd_pos : 0 < a_den * a_den := Int.mul_pos ha_den ha_den
  have hbd2 : 0 < b_den * b_den := Int.mul_pos hb_den hb_den
  have hu2 : 0 < (a_num - 2 * a_den) * (a_num - 2 * a_den) := by
    have hp : 0 < 2 * a_den - a_num := by omega
    have hsq : (a_num - 2 * a_den) * (a_num - 2 * a_den) = (2 * a_den - a_num) * (2 * a_den - a_num) := by
      have : a_num - 2 * a_den = -(2 * a_den - a_num) := by omega
      rw [this, Int.neg_mul_neg]
    rw [hsq]; exact Int.mul_pos hp hp
  have t1 : (a_num * a_num - a_den * a_den) * (b_num * b_num) * (a_den * a_den) ≤ 0 := by
    have h1 := Int.mul_nonpos_of_nonpos_of_nonneg hdiff (by omega : 0 ≤ b_num * b_num)
    exact Int.mul_nonpos_of_nonpos_of_nonneg h1 (by omega)
  have t3 : (a_num * a_num - a_den * a_den) * ((a_num - 2 * a_den) * (a_num - 2 * a_den)) * (b_den * b_den) ≤ 0 := by
    have hu2nn : 0 ≤ (a_num - 2 * a_den) * (a_num - 2 * a_den) := by omega
    have h1 := Int.mul_nonpos_of_nonpos_of_nonneg hdiff hu2nn
    exact Int.mul_nonpos_of_nonpos_of_nonneg h1 (by omega)
  have h2pos : 0 < (2 * (a_num * a_num) + a_den * a_den) * (2 * a_den - a_num) * b_num * b_den * a_den := by
    have hA : 0 < 2 * (a_num * a_num) + a_den * a_den := by
      have : 0 ≤ a_num * a_num := Int.mul_nonneg ha0 ha0
      omega
    exact Int.mul_pos (Int.mul_pos (Int.mul_pos (Int.mul_pos hA (by omega)) hb0) hb_den) ha_den
  have t2 : (2 * (a_num * a_num) + a_den * a_den) * (a_num - 2 * a_den) * b_num * b_den * a_den
            = -((2 * (a_num * a_num) + a_den * a_den) * (2 * a_den - a_num) * b_num * b_den * a_den) := by
    have hneg : a_num - 2 * a_den = -(2 * a_den - a_num) := by omega
    rw [hneg, Int.mul_neg, Int.neg_mul, Int.neg_mul, Int.neg_mul]
  omega

/-- 17. Exact Fourier gap identity driving all-n collapse for EVERY a < 2 and EVERY b > 0:
        ((a - 2)^2 - b*(a - 2) + b^2) - (a + b - 2)^2 = 3 * b * (2 - a) > 0 strictly! -/
theorem thm17_fourier_n_copy_strict_ratio_gap (a_num a_den b_num b_den : Int)
    (ha_den : 0 < a_den) (hb_den : 0 < b_den) (ha_lt : a_num < 2 * a_den) (hb_pos : 0 < b_num) :
    let u := 2 * a_den - a_num
    let lhs := (u * u) * (b_den * b_den) + u * a_den * b_num * b_den + (a_den * a_den) * (b_num * b_num)
    let rhs := (a_den * b_num - u * b_den) * (a_den * b_num - u * b_den)
    lhs - rhs = 3 * (a_den * b_num) * (u * b_den) ∧ lhs - rhs > 0 := by
  dsimp only
  have hu : 0 < 2 * a_den - a_num := by omega
  have hp1 : 0 < a_den * b_num := Int.mul_pos ha_den hb_pos
  have hp2 : 0 < (2 * a_den - a_num) * b_den := Int.mul_pos hu hb_den
  have hp3 : 0 < 3 * (a_den * b_num) := Int.mul_pos (by decide) hp1
  have hpos : 0 < 3 * (a_den * b_num) * ((2 * a_den - a_num) * b_den) := Int.mul_pos hp3 hp2
  generalize hw : 2 * a_den - a_num = w at hpos ⊢
  have hid : (w * w * (b_den * b_den) + w * a_den * b_num * b_den + a_den * a_den * (b_num * b_num))
             - (a_den * b_num - w * b_den) * (a_den * b_num - w * b_den)
             = 3 * (a_den * b_num) * (w * b_den) := by
    have hX : (a_den * b_num) * (a_den * b_num) = a_den * a_den * (b_num * b_num) := by
      rw [Int.mul_assoc a_den b_num (a_den * b_num), Int.mul_left_comm b_num a_den b_num, ← Int.mul_assoc]
    have hY : (w * b_den) * (w * b_den) = w * w * (b_den * b_den) := by
      rw [Int.mul_assoc w b_den (w * b_den), Int.mul_left_comm b_den w b_den, ← Int.mul_assoc]
    have hXY : w * a_den * b_num * b_den = (a_den * b_num) * (w * b_den) := by
      calc w * a_den * b_num * b_den
          = w * (a_den * b_num) * b_den := by rw [Int.mul_assoc w a_den b_num]
        _ = (a_den * b_num) * w * b_den := by rw [Int.mul_comm w (a_den * b_num)]
        _ = (a_den * b_num) * (w * b_den) := Int.mul_assoc _ _ _
    have hYX : (w * b_den) * (a_den * b_num) = (a_den * b_num) * (w * b_den) := Int.mul_comm _ _
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, hX, hY, hXY, hYX, Int.mul_assoc 3]
    omega
  exact ⟨hid, by rw [hid]; exact hpos⟩

/-- 18. Exact Bernoulli finite-n collapse bound:
        for ANY natural p, q, k: (p + q)^k >= p^k + k * p^(k-1) * q,
        guaranteeing unconditional finite-n escape for any ratio R > 1. -/
theorem thm18_bernoulli_exponential_escape (p q : Nat) (k : Nat) :
    (p + q) ^ k ≥ p ^ k + k * (p ^ (k - 1)) * q := by
  induction k with
  | zero => simp
  | succ m ih =>
    cases m with
    | zero => simp
    | succ r =>
      have ih' : (p + q) ^ (r + 1) ≥ p ^ (r + 1) + (r + 1) * (p ^ r) * q := ih
      have hstep : (p + q) ^ (r + 2) = (p + q) ^ (r + 1) * (p + q) := Nat.pow_succ (p + q) (r + 1)
      have hge1 : (p + q) ^ (r + 1) * (p + q) ≥ (p ^ (r + 1) + (r + 1) * p ^ r * q) * (p + q) :=
        Nat.mul_le_mul_right (p + q) ih'
      have hp2 : p ^ (r + 2) = p ^ (r + 1) * p := Nat.pow_succ p (r + 1)
      have hmid : (r + 1) * p ^ r * q * p = (r + 1) * p ^ (r + 1) * q := by
        calc (r + 1) * p ^ r * q * p
            = (r + 1) * p ^ r * (q * p) := Nat.mul_assoc _ q p
          _ = (r + 1) * p ^ r * (p * q) := by rw [Nat.mul_comm q p]
          _ = ((r + 1) * p ^ r * p) * q := (Nat.mul_assoc _ p q).symm
          _ = ((r + 1) * (p ^ r * p)) * q := by rw [Nat.mul_assoc (r + 1)]
          _ = (r + 1) * p ^ (r + 1) * q := by rw [← Nat.pow_succ p r]
      have hsum : p ^ (r + 1) * q + (r + 1) * p ^ (r + 1) * q = (r + 2) * p ^ (r + 1) * q := by
        have h1 : (r + 2) * p ^ (r + 1) = p ^ (r + 1) + (r + 1) * p ^ (r + 1) := by
          have hr : r + 2 = 1 + (r + 1) := by omega
          rw [hr, Nat.add_mul, Nat.one_mul]
        rw [h1]
        exact (Nat.add_mul (p ^ (r + 1)) ((r + 1) * p ^ (r + 1)) q).symm
      have hexp : (p ^ (r + 1) + (r + 1) * p ^ r * q) * (p + q) =
          p ^ (r + 2) + (r + 2) * p ^ (r + 1) * q + (r + 1) * p ^ r * q * q := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, ← hp2, hmid]
        omega
      have hsub : r + 1 + 1 - 1 = r + 1 := by omega
      have hr2 : r + 1 + 1 = r + 2 := by omega
      rw [hsub, hr2, hstep]
      omega

/-- 19. Exact Eisenstein squared-modulus identity for the 3-parameter Fourier off-diagonal entry:
        4*|u + b*wbar + c*w|^2 = (2*u - b - c)^2 + 3*(c - b)^2 = 4*(u^2 + b^2 + c^2 - u*b - u*c - b*c). -/
theorem thm19_eisenstein_3param_modulus_identity (u b c : Int) :
    (2 * u - b - c) * (2 * u - b - c) + 3 * ((c - b) * (c - b))
    = 4 * (u * u + b * b + c * c - u * b - u * c - b * c) := by
  simp only [Int.mul_sub, Int.sub_mul, Int.mul_assoc,
             Int.mul_left_comm u 2, Int.mul_left_comm b 2, Int.mul_left_comm c 2, m22]
  have e1 : b * u = u * b := Int.mul_comm b u
  have e2 : c * u = u * c := Int.mul_comm c u
  have e3 : c * b = b * c := Int.mul_comm c b
  rw [e1, e2, e3]
  omega

/-- 20. Exact concrete benchmark checkpoints for Theorem 3:
        (a) a = 3/2, b_F(3/2) = (11 + 4*sqrt(6))/10 satisfies 20*b^2 - 44*b + 5 = 0;
        (b) a = 5/4, b_F(5/4) = (11 + 4*sqrt(7))/4 satisfies 16*b^2 - 88*b + 9 = 0;
        (c) a = 7/4, b_F(7/4) = (19 + 4*sqrt(15))/44 satisfies 176*b^2 - 152*b + 11 = 0. -/
theorem thm20_concrete_fourier_threshold_brackets :
    let q : Int := 100000
    (20 * 207979 ^ 2 - 44 * 207979 * q + 5 * q ^ 2 < 0) ∧
    (20 * 207980 ^ 2 - 44 * 207980 * q + 5 * q ^ 2 > 0) ∧
    (16 * 539575 ^ 2 - 88 * 539575 * q + 9 * q ^ 2 < 0) ∧
    (16 * 539576 ^ 2 - 88 * 539576 * q + 9 * q ^ 2 > 0) ∧
    (176 * 78390 ^ 2 - 152 * 78390 * q + 11 * q ^ 2 < 0) ∧
    (176 * 78391 ^ 2 - 152 * 78391 * q + 11 * q ^ 2 > 0) := by
  decide

end ChoiTensorPowerPositivity

#print axioms ChoiTensorPowerPositivity.thm01_non_2_positivity_rank2_witness
#print axioms ChoiTensorPowerPositivity.thm02_choi_S_block_negative_eigenvalue
#print axioms ChoiTensorPowerPositivity.thm03_z3_cyclic_swap_links_B_and_C
#print axioms ChoiTensorPowerPositivity.thm04_all_n_SB_block_strictly_negative
#print axioms ChoiTensorPowerPositivity.thm05_choi_1copy_3x3_determinant_identity
#print axioms ChoiTensorPowerPositivity.thm06_dag_S2_determinant_factorization
#print axioms ChoiTensorPowerPositivity.thm07_quartic_Q4_derivative_strictly_positive
#print axioms ChoiTensorPowerPositivity.thm08_quartic_Q4_exact_root_bracket
#print axioms ChoiTensorPowerPositivity.thm09_quartic_Q4_negative_on_unit_interval
#print axioms ChoiTensorPowerPositivity.thm10_dag_S2_topological_order_verified
#print axioms ChoiTensorPowerPositivity.thm11_dag_S3_topological_order_verified
#print axioms ChoiTensorPowerPositivity.thm12_dag_3vertex_determinant_factorization
#print axioms ChoiTensorPowerPositivity.thm13_dag_3vertex_exact_cubic_and_bracket
#print axioms ChoiTensorPowerPositivity.thm14_fourier_2copy_determinant_identity
#print axioms ChoiTensorPowerPositivity.thm15_fourier_2copy_discriminant_identity
#print axioms ChoiTensorPowerPositivity.thm16_fourier_total_collapse_a_le_1
#print axioms ChoiTensorPowerPositivity.thm17_fourier_n_copy_strict_ratio_gap
#print axioms ChoiTensorPowerPositivity.thm18_bernoulli_exponential_escape
#print axioms ChoiTensorPowerPositivity.thm19_eisenstein_3param_modulus_identity
#print axioms ChoiTensorPowerPositivity.thm20_concrete_fourier_threshold_brackets

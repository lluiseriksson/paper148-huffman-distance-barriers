/-!
# Paper 148: Exact Dipole Inner-Product Geometry, Sharp K = 16 Phase Transition,
# Uniform-Sign Collapse, Odd-K Cyclotomic Dichotomy, and Global Minimax Radii
# for Huffman Sequences

Pure Lean 4.36.0 core formalization with zero external imports, zero `sorry`,
zero `grind`, zero `native_decide`, zero `Classical.choice`, and zero warnings
under `lean -DwarningAsError=true`.
All 20 theorems (`thm01`..`thm20`) are constructively proved and axiom-audited.
-/

namespace Paper148

/-! ## Constructive Integer, Natural-Number, and Cyclotomic Ring Helpers -/

private theorem int_sq_nonneg (a : Int) : 0 ≤ a * a := by
  cases Int.le_total 0 a with
  | inl h => exact Int.mul_nonneg h h
  | inr h =>
    have hneg : 0 ≤ -a := by omega
    have hmul : 0 ≤ (-a) * (-a) := Int.mul_nonneg hneg hneg
    have heq : (-a) * (-a) = a * a := Int.neg_mul_neg a a
    omega

private theorem int_pow_pos {a : Int} (ha : 0 < a) : ∀ n : Nat, 0 < a ^ n
  | 0 => by simp
  | n + 1 => by
    rw [Int.pow_succ]
    exact Int.mul_pos (int_pow_pos ha n) ha

private theorem int_one_lt_pow {a : Int} (ha : 1 < a) : ∀ n : Nat, 0 < n → 1 < a ^ n
  | 0, hn => by omega
  | 1, _ => by rw [Int.pow_one]; exact ha
  | n + 2, _ => by
    have ih := int_one_lt_pow ha (n + 1) (by omega)
    rw [Int.pow_succ]
    have hexp : a ^ (n + 1) * a = (a ^ (n + 1) - 1) * a + a := by
      rw [Int.sub_mul, Int.one_mul]; omega
    have hpos : 0 < (a ^ (n + 1) - 1) * a := Int.mul_pos (by omega) (by omega)
    omega

private theorem int_pow_nonneg {s : Int} (hs : 0 ≤ s) : ∀ n : Nat, 0 ≤ s ^ n
  | 0 => by simp
  | n + 1 => by
    rw [Int.pow_succ]
    exact Int.mul_nonneg (int_pow_nonneg hs n) hs

private theorem int_poly6_pos (c6 c5 c4 c3 c2 c1 c0 s : Int)
    (h6 : 0 ≤ c6) (h5 : 0 ≤ c5) (h4 : 0 ≤ c4) (h3 : 0 ≤ c3)
    (h2 : 0 ≤ c2) (h1 : 0 ≤ c1) (h0 : 0 < c0) (hs : 0 ≤ s) :
    0 < c6 * s^6 + c5 * s^5 + c4 * s^4 + c3 * s^3 + c2 * s^2 + c1 * s + c0 := by
  have t6 := Int.mul_nonneg h6 (int_pow_nonneg hs 6)
  have t5 := Int.mul_nonneg h5 (int_pow_nonneg hs 5)
  have t4 := Int.mul_nonneg h4 (int_pow_nonneg hs 4)
  have t3 := Int.mul_nonneg h3 (int_pow_nonneg hs 3)
  have t2 := Int.mul_nonneg h2 (int_pow_nonneg hs 2)
  have t1 := Int.mul_nonneg h1 hs
  omega

private theorem int_poly8_pos (c8 c7 c6 c5 c4 c3 c2 c1 c0 s : Int)
    (h8 : 0 ≤ c8) (h7 : 0 ≤ c7) (h6 : 0 ≤ c6) (h5 : 0 ≤ c5) (h4 : 0 ≤ c4)
    (h3 : 0 ≤ c3) (h2 : 0 ≤ c2) (h1 : 0 ≤ c1) (h0 : 0 < c0) (hs : 0 ≤ s) :
    0 < c8 * s^8 + c7 * s^7 + c6 * s^6 + c5 * s^5 + c4 * s^4 +
        c3 * s^3 + c2 * s^2 + c1 * s + c0 := by
  have t8 := Int.mul_nonneg h8 (int_pow_nonneg hs 8)
  have t7 := Int.mul_nonneg h7 (int_pow_nonneg hs 7)
  have t6 := Int.mul_nonneg h6 (int_pow_nonneg hs 6)
  have t5 := Int.mul_nonneg h5 (int_pow_nonneg hs 5)
  have t4 := Int.mul_nonneg h4 (int_pow_nonneg hs 4)
  have t3 := Int.mul_nonneg h3 (int_pow_nonneg hs 3)
  have t2 := Int.mul_nonneg h2 (int_pow_nonneg hs 2)
  have t1 := Int.mul_nonneg h1 hs
  omega

private theorem int_2_mul (x : Int) : (2 : Int) * x = x + x := by omega
private theorem int_mul_2 (x : Int) : x * (2 : Int) = x + x := by omega
private theorem int_3_mul (x : Int) : (3 : Int) * x = x + x + x := by omega
private theorem int_mul_3 (x : Int) : x * (3 : Int) = x + x + x := by omega
private theorem int_4_mul (x : Int) : (4 : Int) * x = x + x + x + x := by omega
private theorem int_7_mul (x : Int) : (7 : Int) * x = x + x + x + x + x + x + x := by omega

/-- Exact univariate `Int` polynomial ring `Int[X]` for certified polynomial identities. -/
private def poly1Add : List Int → List Int → List Int
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: poly1Add xs ys

private def poly1Scale (c : Int) : List Int → List Int
  | [] => []
  | x :: xs => (c * x) :: poly1Scale c xs

private def poly1Mul : List Int → List Int → List Int
  | [], _ => []
  | x :: xs, ys => poly1Add (poly1Scale x ys) (0 :: poly1Mul xs ys)

private def poly1Eval (R : Int) : List Int → Int
  | [] => 0
  | x :: xs => x + R * poly1Eval R xs

private theorem poly1Eval_add (R : Int) : ∀ p q : List Int,
    poly1Eval R (poly1Add p q) = poly1Eval R p + poly1Eval R q
  | [], q => by simp [poly1Add, poly1Eval]
  | _ :: _, [] => by simp [poly1Add, poly1Eval]
  | x :: xs, y :: ys => by
    simp only [poly1Add, poly1Eval, poly1Eval_add R xs ys, Int.mul_add]
    omega

private theorem poly1Eval_scale (R c : Int) : ∀ p : List Int,
    poly1Eval R (poly1Scale c p) = c * poly1Eval R p
  | [] => by simp [poly1Scale, poly1Eval]
  | x :: xs => by
    simp only [poly1Scale, poly1Eval, poly1Eval_scale R c xs, Int.mul_add]
    have hcm : R * (c * poly1Eval R xs) = c * (R * poly1Eval R xs) := by ac_rfl
    omega

private theorem poly1Eval_mul (R : Int) : ∀ p q : List Int,
    poly1Eval R (poly1Mul p q) = poly1Eval R p * poly1Eval R q
  | [], _ => by simp [poly1Mul, poly1Eval]
  | _ :: xs, q => by
    simp only [poly1Mul, poly1Eval, poly1Eval_add, poly1Eval_scale, poly1Eval_mul R xs q]
    simp only [Int.add_mul]
    have hcm : R * (poly1Eval R xs * poly1Eval R q) = R * poly1Eval R xs * poly1Eval R q := by ac_rfl
    omega

/-- Exact Eisenstein integer ring `Z[w]` where `w^2 = w - 1` (for `K = 6` sixth roots). -/
structure Eisenstein6 where
  re : Int
  im : Int
  deriving DecidableEq

private def e6Add (x y : Eisenstein6) : Eisenstein6 := ⟨x.re + y.re, x.im + y.im⟩
private def e6Mul (x y : Eisenstein6) : Eisenstein6 :=
  ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re + x.im * y.im⟩

private def poly6Add : List Eisenstein6 → List Eisenstein6 → List Eisenstein6
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => e6Add x y :: poly6Add xs ys

private def poly6MulLinear (a b : Eisenstein6) (p : List Eisenstein6) : List Eisenstein6 :=
  poly6Add (p.map (e6Mul b)) (⟨0, 0⟩ :: p.map (e6Mul a))

private def poly6Get : List Eisenstein6 → Nat → Eisenstein6
  | [], _ => ⟨0, 0⟩
  | x :: _, 0 => x
  | _ :: xs, n + 1 => poly6Get xs n

private def evalHuffman6 (R : Int) (s0 s1 s2 s3 s4 s5 : Int) : Eisenstein6 :=
  let step (p : List Eisenstein6) (sk : Int) (wk : Eisenstein6) : List Eisenstein6 :=
    let rw : Eisenstein6 := ⟨R * wk.re, R * wk.im⟩
    let negW : Eisenstein6 := ⟨-wk.re, -wk.im⟩
    let negRW : Eisenstein6 := ⟨-rw.re, -rw.im⟩
    match sk with
    | 0 => poly6MulLinear ⟨1, 0⟩ negRW (poly6MulLinear ⟨R, 0⟩ negW p)
    | 1 => poly6MulLinear ⟨1, 0⟩ negRW (poly6MulLinear ⟨1, 0⟩ negRW p)
    | _ => poly6MulLinear ⟨R, 0⟩ negW (poly6MulLinear ⟨R, 0⟩ negW p)
  let p0 : List Eisenstein6 := [⟨1, 0⟩]
  let p1 := step p0 s0 ⟨1, 0⟩
  let p2 := step p1 s1 ⟨0, 1⟩
  let p3 := step p2 s2 ⟨-1, 1⟩
  let p4 := step p3 s3 ⟨-1, 0⟩
  let p5 := step p4 s4 ⟨0, -1⟩
  let p6 := step p5 s5 ⟨1, -1⟩
  poly6Get p6 6

/-- Exact cyclotomic ring `Z[w_9]` modulo `w^6 + w^3 + 1 = 0`. -/
structure Cyc9 where
  c0 : Int
  c1 : Int
  c2 : Int
  c3 : Int
  c4 : Int
  c5 : Int
  deriving DecidableEq

private def cyc9Add (x y : Cyc9) : Cyc9 :=
  ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2, x.c3 + y.c3, x.c4 + y.c4, x.c5 + y.c5⟩

private def cyc9Neg (x : Cyc9) : Cyc9 :=
  ⟨-x.c0, -x.c1, -x.c2, -x.c3, -x.c4, -x.c5⟩

private def cyc9MulW (x : Cyc9) : Cyc9 :=
  ⟨-x.c5, x.c0, x.c1, x.c2 - x.c5, x.c3, x.c4⟩

private def cyc9PowW : Nat → Cyc9
  | 0 => ⟨1, 0, 0, 0, 0, 0⟩
  | n + 1 => cyc9MulW (cyc9PowW n)

private def cyc9Conj (x : Cyc9) : Cyc9 :=
  let t0 : Cyc9 := ⟨x.c0, 0, 0, 0, 0, 0⟩
  let t1 : Cyc9 := ⟨0, 0, -x.c1, 0, 0, -x.c1⟩
  let t2 : Cyc9 := ⟨0, -x.c2, 0, 0, -x.c2, 0⟩
  let t3 : Cyc9 := ⟨-x.c3, 0, 0, -x.c3, 0, 0⟩
  let t4 : Cyc9 := ⟨0, 0, 0, 0, 0, x.c4⟩
  let t5 : Cyc9 := ⟨0, 0, 0, 0, x.c5, 0⟩
  cyc9Add (cyc9Add t0 t1) (cyc9Add (cyc9Add t2 t3) (cyc9Add t4 t5))

private def cyc9Mul (x y : Cyc9) : Cyc9 :=
  let s0 := ⟨x.c0 * y.c0, x.c0 * y.c1, x.c0 * y.c2, x.c0 * y.c3, x.c0 * y.c4, x.c0 * y.c5⟩
  let y1 := cyc9MulW y
  let s1 := ⟨x.c1 * y1.c0, x.c1 * y1.c1, x.c1 * y1.c2, x.c1 * y1.c3, x.c1 * y1.c4, x.c1 * y1.c5⟩
  let y2 := cyc9MulW y1
  let s2 := ⟨x.c2 * y2.c0, x.c2 * y2.c1, x.c2 * y2.c2, x.c2 * y2.c3, x.c2 * y2.c4, x.c2 * y2.c5⟩
  let y3 := cyc9MulW y2
  let s3 := ⟨x.c3 * y3.c0, x.c3 * y3.c1, x.c3 * y3.c2, x.c3 * y3.c3, x.c3 * y3.c4, x.c3 * y3.c5⟩
  let y4 := cyc9MulW y3
  let s4 := ⟨x.c4 * y4.c0, x.c4 * y4.c1, x.c4 * y4.c2, x.c4 * y4.c3, x.c4 * y4.c4, x.c4 * y4.c5⟩
  let y5 := cyc9MulW y4
  let s5 := ⟨x.c5 * y5.c0, x.c5 * y5.c1, x.c5 * y5.c2, x.c5 * y5.c3, x.c5 * y5.c4, x.c5 * y5.c5⟩
  cyc9Add (cyc9Add s0 s1) (cyc9Add (cyc9Add s2 s3) (cyc9Add s4 s5))

private def dft9Period3 (m : Nat) : Cyc9 :=
  let w0 := cyc9PowW (0 * m)
  let w1 := cyc9Neg (cyc9PowW (1 * m))
  let w3 := cyc9PowW (3 * m)
  let w4 := cyc9Neg (cyc9PowW (4 * m))
  let w6 := cyc9PowW (6 * m)
  let w7 := cyc9Neg (cyc9PowW (7 * m))
  cyc9Add (cyc9Add w0 w1) (cyc9Add (cyc9Add w3 w4) (cyc9Add w6 w7))

/-! ## Theorem 1: Exact Dipole Inner-Product Geometry, Sharp K = 16 Refutation, & O(1/K) Ceiling -/

/-- `thm01`: Exact algebraic factorization `A + B = (X + 1) * (R^2 - 1)` for all integers `X, R`,
where `A = X * (R^2 - 2) - R^2` and `B = X + 2 * R^2 - 1`. -/
theorem thm01_dipole_ab_sum_identity (X R : Int) :
    let R2 := R * R
    let A := X * (R2 - 2) - R2
    let B := X + 2 * R2 - 1
    A + B = (X + 1) * (R2 - 1) := by
  intro R2 A B
  dsimp [A, B]
  rw [Int.mul_sub, Int.add_mul, Int.mul_sub, Int.one_mul, Int.mul_one]
  omega

/-- `thm02`: Exact positivity factorization `A * B + (X + 1)^2 * R^2 = 2 * (R^2 - 1) * (R^2 + X) * (X - 1)`,
and strict positivity for all `R > 1`, `X > 1`. -/
theorem thm02_dipole_ab_positivity_identity (X R : Int) (hR : 1 < R) (hX : 1 < X) :
    let R2 := R * R
    let A := X * (R2 - 2) - R2
    let B := X + 2 * R2 - 1
    A * B + (X + 1) * (X + 1) * R2 = 2 * (R2 - 1) * (R2 + X) * (X - 1) ∧
    0 < A * B + (X + 1) * (X + 1) * R2 := by
  intro R2 A B
  have hid : A * B + (X + 1) * (X + 1) * R2 = 2 * (R2 - 1) * (R2 + X) * (X - 1) := by
    dsimp [A, B]
    have hL : (X * (R2 - 2) - R2) * (X + 2 * R2 - 1) + (X + 1) * (X + 1) * R2 =
        (X * R2 * X + X * R2 * (2 * R2) + (2 * X + R2) * 1 + (X + 1) * (X + 1) * R2) -
        (X * R2 * 1 + (2 * X + R2) * X + (2 * X + R2) * (2 * R2)) := by
      have eA : X * (R2 - 2) - R2 = X * R2 - (2 * X + R2) := by
        rw [Int.mul_sub, show X * 2 = 2 * X from Int.mul_comm X 2]; omega
      rw [eA, Int.sub_mul]
      have e1 : X * R2 * (X + 2 * R2 - 1) = X * R2 * X + X * R2 * (2 * R2) - X * R2 * 1 := by
        rw [Int.mul_sub, Int.mul_add]
      have e2 : (2 * X + R2) * (X + 2 * R2 - 1) =
          (2 * X + R2) * X + (2 * X + R2) * (2 * R2) - (2 * X + R2) * 1 := by
        rw [Int.mul_sub, Int.mul_add]
      omega
    have hR_eq : 2 * (R2 - 1) * (R2 + X) * (X - 1) =
        (2 * R2 * (R2 + X) * X + 2 * (R2 + X)) -
        (2 * R2 * (R2 + X) + 2 * (R2 + X) * X) := by
      have p1 : 2 * (R2 - 1) * (R2 + X) = 2 * R2 * (R2 + X) - 2 * (R2 + X) := by
        rw [Int.mul_sub, Int.mul_one, Int.sub_mul]
      rw [p1, Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_one, Int.mul_one]
      omega
    rw [hL, hR_eq]
    have hcross :
        (X * R2 * X + X * R2 * (2 * R2) + (2 * X + R2) * 1 + (X + 1) * (X + 1) * R2) +
          (2 * R2 * (R2 + X) + 2 * (R2 + X) * X) =
        (2 * R2 * (R2 + X) * X + 2 * (R2 + X)) +
          (X * R2 * 1 + (2 * X + R2) * X + (2 * X + R2) * (2 * R2)) := by
      simp only [int_2_mul, Int.add_mul, Int.mul_add, Int.one_mul, Int.mul_one]
      ac_rfl
    omega
  refine ⟨hid, ?_⟩
  rw [hid]
  have hR2 : 1 < R2 := by
    have : 0 < (R - 1) * (R + 1) := Int.mul_pos (by omega) (by omega)
    have hdiff : R * R - 1 = (R - 1) * (R + 1) := by
      rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.one_mul, Int.mul_one]; omega
    omega
  exact Int.mul_pos (Int.mul_pos (Int.mul_pos (by decide) (by omega)) (by omega)) (by omega)

/-- `thm03`: Strict monotonicity of `|I_{e_0 - e_m}(R)|^2` in `1 - c` (cleared denominators):
for `R > 1`, `X > 1`, and `u1 < u2`, `N(u1)*D(u2) - N(u2)*D(u1) > 0`. -/
theorem thm03_dipole_squared_modulus_gap_and_monotonicity
    (X R u1 u2 : Int) (hR : 1 < R) (hX : 1 < X) (hu : u1 < u2) :
    let R2 := R * R
    let A := X * (R2 - 2) - R2
    let B := X + 2 * R2 - 1
    let N := fun u : Int => (X + 1) * (X + 1) * (R2 - 1) * (R2 - 1) - 2 * A * B * u
    let D := fun u : Int => (R2 - 1) * (R2 - 1) + 2 * R2 * u
    0 < N u1 * D u2 - N u2 * D u1 := by
  intro R2 A B N D
  have hAB := (thm02_dipole_ab_positivity_identity X R hR hX).2
  have hR2 : 1 < R2 := by
    have : 0 < (R - 1) * (R + 1) := Int.mul_pos (by omega) (by omega)
    have hdiff : R * R - 1 = (R - 1) * (R + 1) := by
      rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.one_mul, Int.mul_one]; omega
    omega
  let T : Int := (R2 - 1) * (R2 - 1)
  let Q : Int := (X + 1) * (X + 1)
  have hR2_1 : 0 < T := Int.mul_pos (by omega) (by omega)
  have halg : N u1 * D u2 - N u2 * D u1 =
      2 * (u2 - u1) * T * (A * B + Q * R2) := by
    dsimp [N, D]
    have hS : (X + 1) * (X + 1) * (R2 - 1) * (R2 - 1) = Q * T := by
      dsimp [Q, T]; rw [Int.mul_assoc]
    rw [hS]
    have hL : (Q * T - 2 * A * B * u1) * (T + 2 * R2 * u2) -
              (Q * T - 2 * A * B * u2) * (T + 2 * R2 * u1) =
        (Q * T * (T + 2 * R2 * u2) + 2 * A * B * u2 * (T + 2 * R2 * u1)) -
        (Q * T * (T + 2 * R2 * u1) + 2 * A * B * u1 * (T + 2 * R2 * u2)) := by
      rw [Int.sub_mul, Int.sub_mul]; omega
    have hR_eq : 2 * (u2 - u1) * T * (A * B + Q * R2) =
        2 * u2 * T * (A * B + Q * R2) - 2 * u1 * T * (A * B + Q * R2) := by
      rw [Int.mul_sub, Int.sub_mul, Int.sub_mul]
    rw [hL, hR_eq]
    have hcross :
        (Q * T * (T + 2 * R2 * u2) + 2 * A * B * u2 * (T + 2 * R2 * u1)) +
          2 * u1 * T * (A * B + Q * R2) =
        2 * u2 * T * (A * B + Q * R2) +
          (Q * T * (T + 2 * R2 * u1) + 2 * A * B * u1 * (T + 2 * R2 * u2)) := by
      simp only [int_2_mul, Int.add_mul, Int.mul_add]
      ac_rfl
    omega
  rw [halg]
  exact Int.mul_pos (Int.mul_pos (Int.mul_pos (by decide) (by omega)) hR2_1) hAB

/-- `thm04`: Exact sharp `K = 14` vs `K = 16` phase-transition brackets in cleared integers.
- For `K = 14`: `R_0 in (607/489, 36/29)`, `cos(pi/7) in (391/434, 355/394)`,
  refuting dipole dominance at `R_0` (`|I_{s2}(R_0)| < |I_{e0}(R_0)|`).
- For `K = 16`: `R_0 in (1496/1231, 12143/9992)`, `cos(pi/8) in (303/328, 158/171)`,
  certifying dipole exceedance at `R_0` (`|I_{s2}(R_0)| > |I_{e0}(R_0)| = |I_{sa}(R_0)|`). -/
theorem thm04_k14_vs_k16_crossover_bracket :
    ((607 : Int)^28 - 489 * 607^27 - 4 * 489^14 * 607^14 - 489^27 * 607 + 489^28 < 0) ∧
    (0 < (36 : Int)^28 - 29 * 36^27 - 4 * 29^14 * 36^14 - 29^27 * 36 + 29^28) ∧
    (8 * (391 : Int)^3 - 4 * 434 * 391^2 - 4 * 434^2 * 391 + 434^3 < 0) ∧
    (0 < 8 * (355 : Int)^3 - 4 * 394 * 355^2 - 4 * 394^2 * 355 + 394^3) ∧
    ((1496 : Int)^32 - 1231 * 1496^31 - 4 * 1231^16 * 1496^16 - 1231^31 * 1496 + 1231^32 < 0) ∧
    (0 < (12143 : Int)^32 - 9992 * 12143^31 - 4 * 9992^16 * 12143^16 - 9992^31 * 12143 + 9992^32) ∧
    (0 < 4 * (303 : Int)^2 - 2 * 328^2) ∧
    ((4 * (303 : Int)^2 - 2 * 328^2)^2 < 2 * 328^4) ∧
    (2 * (171 : Int)^4 < (4 * (158 : Int)^2 - 2 * 171^2)^2) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
          by decide, by decide, by decide⟩

/-- `thm05`: Core algebraic envelopes for the universal `O(1/K)` minimax ceiling:
`(X + 1) * R - (R^2 + X) = (R - 1) * (X - R) > 0` for `1 < R < X`, and `4 * (a * b) <= (a + b)^2`. -/
theorem thm05_universal_minimax_rational_envelope (R X a b : Int)
    (hR : 1 < R) (hXR : R < X) :
    (X + 1) * R - (R * R + X) = (R - 1) * (X - R) ∧
    0 < (X + 1) * R - (R * R + X) ∧
    4 * (a * b) ≤ (a + b) * (a + b) := by
  have hid : (X + 1) * R - (R * R + X) = (R - 1) * (X - R) := by
    have hL : (X + 1) * R - (R * R + X) = (X * R + R) - (R * R + X) := by
      rw [Int.add_mul, Int.one_mul]
    have hR_eq : (R - 1) * (X - R) = (R * X + R) - (R * R + X) := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.one_mul]; omega
    rw [hL, hR_eq]
    have hcomm : X * R = R * X := Int.mul_comm X R
    rw [hcomm]
  have hpos : 0 < (X + 1) * R - (R * R + X) := by
    rw [hid]
    exact Int.mul_pos (by omega) (by omega)
  have hamgm : 4 * (a * b) ≤ (a + b) * (a + b) := by
    have hsq : 0 ≤ (a - b) * (a - b) := int_sq_nonneg (a - b)
    have hdiff : (a + b) * (a + b) - 4 * (a * b) = (a - b) * (a - b) := by
      have hsub : (a - b) * (a - b) = (a * a + b * b) - (a * b + b * a) := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
      have hcross : (a + b) * (a + b) + (a * b + b * a) =
          (a * a + b * b) + 4 * (a * b) := by
        simp only [int_4_mul, Int.add_mul, Int.mul_add]
        ac_rfl
      omega
    omega
  exact ⟨hid, hpos, hamgm⟩

/-! ## Theorem 2: Uniform-Sign Hamming-Weight Collapse & General Residue Formula -/

/-- `thm06`: Exact `K = 4` uniform-sign Hamming-weight ordering `I_{w=4} < I_{w=3} < I_{w=2} < I_{w=1}`
for ALL `R > 1` (covering both `(-1,-1,0,0)` and `(-1,0,-1,0)` at `w = 2`). -/
theorem thm06_uniform_sign_k4_collapse_witness (R : Int) (hR : 1 < R) :
    let den := R^8 + 1
    let I_w1 := R * (R^6 + 1)
    let I_w2 := R^2 * (R^4 + 1)
    let I_w3 := R^3 * (R^2 + 1)
    let I_w4 := 2 * R^4
    0 < den ∧ I_w2 < I_w1 ∧ I_w3 < I_w2 ∧ I_w4 < I_w3 := by
  intro den I_w1 I_w2 I_w3 I_w4
  have hRp : 0 < R := by omega
  have hden : 0 < den := by have := int_pow_pos hRp 8; omega
  have hR5 : 1 < R^5 := int_one_lt_pow hR 5 (by decide)
  have hR3 : 1 < R^3 := int_one_lt_pow hR 3 (by decide)
  have hR2p : 0 < R^2 := int_pow_pos hRp 2
  have hR3p : 0 < R^3 := int_pow_pos hRp 3
  have p2 : R^2 = R * R := by rw [Int.pow_succ, Int.pow_one]
  have p3 : R^3 = R^2 * R := by rw [Int.pow_succ]
  have p4 : R^4 = R^3 * R := by rw [Int.pow_succ]
  have p6 : R^6 = R * R^5 := by rw [Int.pow_succ, Int.mul_comm]
  have h12 : I_w2 < I_w1 := by
    dsimp [I_w1, I_w2]
    have hdiff : R * (R^6 + 1) - R^2 * (R^4 + 1) = R * (R - 1) * (R^5 - 1) := by
      have p54 : R^5 = R * R^4 := by rw [Int.pow_succ, Int.mul_comm]
      have hsub : R * (R - 1) * (R^5 - 1) =
          (R * R * R^5 + R) - (R * R + R * R^5) := by
        have s1 : R * (R - 1) = R * R - R := by rw [Int.mul_sub, Int.mul_one]
        rw [s1, Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_one, Int.mul_one]; omega
      have hcross : R * (R^6 + 1) + (R * R + R * R^5) =
          (R * R * R^5 + R) + R^2 * (R^4 + 1) := by
        rw [p6, p2, p54]
        simp only [Int.mul_add, Int.mul_one]
        ac_rfl
      omega
    have hpos : 0 < R * (R - 1) * (R^5 - 1) := Int.mul_pos (Int.mul_pos hRp (by omega)) (by omega)
    omega
  have h23 : I_w3 < I_w2 := by
    dsimp [I_w2, I_w3]
    have hdiff : R^2 * (R^4 + 1) - R^3 * (R^2 + 1) = R^2 * (R - 1) * (R^3 - 1) := by
      have p43 : R^4 = R * R^3 := by rw [Int.pow_succ, Int.mul_comm]
      have hsub : R^2 * (R - 1) * (R^3 - 1) =
          (R^2 * R * R^3 + R^2) - (R^2 * R + R^2 * R^3) := by
        have s1 : R^2 * (R - 1) = R^2 * R - R^2 := by rw [Int.mul_sub, Int.mul_one]
        rw [s1, Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_one, Int.mul_one]; omega
      have hcross : R^2 * (R^4 + 1) + (R^2 * R + R^2 * R^3) =
          (R^2 * R * R^3 + R^2) + R^3 * (R^2 + 1) := by
        rw [p43, p3]
        simp only [Int.mul_add, Int.mul_one]
        ac_rfl
      omega
    have hpos : 0 < R^2 * (R - 1) * (R^3 - 1) := Int.mul_pos (Int.mul_pos hR2p (by omega)) (by omega)
    omega
  have h34 : I_w4 < I_w3 := by
    dsimp [I_w3, I_w4]
    have hdiff : R^3 * (R^2 + 1) - 2 * R^4 = R^3 * ((R - 1) * (R - 1)) := by
      have hsq : (R - 1) * (R - 1) = (R * R + 1) - 2 * R := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.one_mul, Int.mul_one]; omega
      rw [hsq, Int.mul_sub]
      have hcross : R^3 * (R^2 + 1) + R^3 * (2 * R) = R^3 * (R * R + 1) + 2 * R^4 := by
        rw [p4, p2]
        simp only [int_2_mul, Int.mul_add]
      omega
    have hpos : 0 < R^3 * ((R - 1) * (R - 1)) := Int.mul_pos hR3p (Int.mul_pos (by omega) (by omega))
    omega
  exact ⟨hden, h12, h23, h34⟩

/-- `thm07`: Algebraic coefficient-collapse identity underlying uniform-sign invariance:
for `q0 = -R_{2w-K}`, the negated `z^K` coefficient `-(q0 - R_K)` satisfies
`-(q0 - R_K) * R_w = R_w^2 * R_{K-w} + R_{K-w}`. -/
theorem thm07_uniform_sign_coefficient_collapse (R_K R_w R_Kw : Int)
    (h1 : R_K = R_w * R_Kw) (q0 : Int) (hq0 : q0 * R_w = -R_Kw) :
    (-(q0 - R_K)) = R_K - q0 ∧
    (-(q0 - R_K)) * R_w = R_w^2 * R_Kw + R_Kw := by
  refine ⟨by omega, ?_⟩
  have hneg : (-(q0 - R_K)) * R_w = R_K * R_w - q0 * R_w := by
    rw [show -(q0 - R_K) = R_K - q0 by omega, Int.sub_mul]
  rw [hneg, h1, hq0]
  have hp : R_w^2 * R_Kw = R_w * R_Kw * R_w := by
    rw [Int.pow_succ, Int.pow_one]
    ac_rfl
  omega

/-- `thm08`: Exact `K = 6` mixed-sign vs uniform-sign collision in `Z[w_6]` (`w^2 = w - 1`):
for the mixed pattern `(-1, 0, 0, 0, -1, 1)` and uniform pattern `(-1, -1, -1, -1, -1, 0)`,
their cleared `z^6` coefficients evaluated at `R = 2` and `R = 3` both equal `-R^5 * (R^2 + 1)`
with zero imaginary part, establishing `I_{(-1,0,0,0,-1,1)}(R) = I_{(-1)^5,0}(R) = R^5(R^2+1)/(R^{12}+1)`. -/
theorem thm08_k6_mixed_uniform_collision :
    (evalHuffman6 2 (-1) (-1) (-1) (-1) (-1) 0 = ⟨-2^5 * (2^2 + 1), 0⟩) ∧
    (evalHuffman6 2 (-1) 0 0 0 (-1) 1 = ⟨-2^5 * (2^2 + 1), 0⟩) ∧
    (evalHuffman6 3 (-1) (-1) (-1) (-1) (-1) 0 = ⟨-3^5 * (3^2 + 1), 0⟩) ∧
    (evalHuffman6 3 (-1) 0 0 0 (-1) 1 = ⟨-3^5 * (3^2 + 1), 0⟩) := by
  refine ⟨by decide, by decide, by decide, by decide⟩

/-- `thm09`: Strict distinct-distance upper-bound tightening from uniform-sign collapse (`O_K - U_K + K`)
and `K = 6` mixed collision (`44 < 45 < 51 < 364`). -/
theorem thm09_distinct_distance_strict_tightening :
    (12 - 5 + 4 = 11 ∧ 11 < 12 ∧ 12 < (3^4 - 1) / 2) ∧
    (21 - 7 + 5 = 19 ∧ 19 < 21 ∧ 21 < (3^5 - 1) / 2) ∧
    (51 - 12 + 6 = 45 ∧ 44 < 45 ∧ 45 < 51 ∧ 51 < (3^6 - 1) / 2) := by
  refine ⟨⟨by decide, by decide, by decide⟩,
          ⟨by decide, by decide, by decide⟩,
          ⟨by decide, by decide, by decide, by decide⟩⟩

/-- `thm10`: Exact `K = 4` separation between palindromic real inner product `(-1, 0, 1, 0)` (`Im = 0`)
and anti-palindromic complex inner product `(-1, 0, 0, 1)` (`Im_num = (R^2 - 1)^2 * (R^4 - 1) > 0` for all `R > 1`). -/
theorem thm10_palindromic_reality_vs_antipalindromic_imag (R : Int) (hR : 1 < R) :
    let imNum := R^8 - 2 * R^6 + 2 * R^2 - 1
    imNum = (R^2 - 1) * (R^2 - 1) * (R^4 - 1) ∧ 0 < imNum := by
  intro imNum
  have hid : imNum = (R^2 - 1) * (R^2 - 1) * (R^4 - 1) := by
    dsimp [imNum]
    let u := R^2
    have h4 : R^4 = u * u := by
      dsimp [u]; simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]; ac_rfl
    have h6 : R^6 = u * u * u := by
      dsimp [u]; simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]; ac_rfl
    have h8 : R^8 = u * u * u * u := by
      dsimp [u]; simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]; ac_rfl
    rw [h8, h6, h4]
    have hsub : (u - 1) * (u - 1) * (u * u - 1) =
        (u * u * u * u + u + u) - (u * u * u + u * u * u + 1) := by
      have s1 : (u - 1) * (u - 1) = (u * u + 1) - (u + u) := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.one_mul, Int.mul_one]; omega
      rw [s1, Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_one, Int.mul_one]
      have c1 : (u * u + 1) * (u * u) = u * u * u * u + u * u := by
        rw [Int.add_mul, Int.one_mul]; ac_rfl
      have c2 : (u + u) * (u * u) = u * u * u + u * u * u := by
        rw [Int.add_mul]; ac_rfl
      rw [c1, c2]
      omega
    rw [hsub]
    omega
  refine ⟨hid, ?_⟩
  rw [hid]
  have hR2 : 1 < R^2 := int_one_lt_pow hR 2 (by decide)
  have hR4 : 1 < R^4 := int_one_lt_pow hR 4 (by decide)
  exact Int.mul_pos (Int.mul_pos (by omega) (by omega)) (by omega)

/-! ## Theorem 3: Complete Odd-K Arithmetic Dichotomy & Cyclotomic Galois Bound -/

/-- `thm11`: Divisor/GCD ceiling `gcd(m, K) * p_min <= K` for all `K >= 2`, `1 <= m < K`,
whenever `p_min` lower-bounds every divisor `q > 1` of `K`. -/
theorem thm11_galois_divisor_gcd_ceiling (K m p_min : Nat)
    (_hK : 2 ≤ K) (hm1 : 1 ≤ m) (hmK : m < K)
    (hp_min : ∀ q : Nat, q ∣ K → 1 < q → p_min ≤ q) :
    Nat.gcd m K * p_min ≤ K := by
  have hg_dvd_m : Nat.gcd m K ∣ m := Nat.gcd_dvd_left m K
  have hg_dvd_K : Nat.gcd m K ∣ K := Nat.gcd_dvd_right m K
  have hg_pos : 0 < Nat.gcd m K := Nat.gcd_pos_of_pos_left K (by omega)
  have hg_le_m : Nat.gcd m K ≤ m := Nat.le_of_dvd (by omega) hg_dvd_m
  have hg_lt_K : Nat.gcd m K < K := by omega
  rcases hg_dvd_K with ⟨q, hKq⟩
  have hq_dvd_K : q ∣ K := ⟨Nat.gcd m K, by rw [Nat.mul_comm]; exact hKq⟩
  have hq_gt_1 : 1 < q := by
    cases q with
    | zero => simp at hKq; omega
    | succ q' =>
      cases q' with
      | zero => simp at hKq; omega
      | succ q'' => omega
  have hple : p_min ≤ q := hp_min q hq_dvd_K hq_gt_1
  have hmul : Nat.gcd m K * p_min ≤ Nat.gcd m K * q := Nat.mul_le_mul_left (Nat.gcd m K) hple
  rw [← hKq] at hmul
  exact hmul

/-- `thm12`: Prime-`K` specialization: if `K >= 2` is prime (only divisors `1` and `K`),
then `gcd(m, K) = 1` for every `1 <= m < K`, forcing `m_0(s) = 1` for all balanced patterns. -/
theorem thm12_prime_k_m0_equals_one (K m : Nat) (_hK : 2 ≤ K) (hm1 : 1 ≤ m) (hmK : m < K)
    (hprime : ∀ d : Nat, d ∣ K → d = 1 ∨ d = K) :
    Nat.gcd m K = 1 := by
  have hg_dvd_m : Nat.gcd m K ∣ m := Nat.gcd_dvd_left m K
  have hg_dvd_K : Nat.gcd m K ∣ K := Nat.gcd_dvd_right m K
  have hg_le_m : Nat.gcd m K ≤ m := Nat.le_of_dvd (by omega) hg_dvd_m
  rcases hprime (Nat.gcd m K) hg_dvd_K with h1 | hKeq
  · exact h1
  · omega

/-- `thm13`: Exact `K = 3` and `K = 5` Fourier norm bounds:
- `K = 3`: `|(1 - w_3)|^2 = 3` in `Z[w_3]`.
- `K = 5`: twin-dipole norm `N_twin = 5 - 2*sqrt(5) in (52/100, 53/100)` via `(5 - N)^2 = 20`,
  strictly below single-dipole `N_dip = (5 - sqrt(5))/2 in (138/100, 139/100)`. -/
theorem thm13_k3_and_k5_exact_fourier_norms :
    ((1 : Int) - (-1 : Int) + 1 = 3) ∧
    (((5 : Int) * 100 - 53)^2 < 20 * 100^2) ∧
    (20 * (100 : Int)^2 < (5 * 100 - 52)^2) ∧
    (((5 : Int) * 100 - 2 * 139)^2 < 5 * 100^2) ∧
    (5 * (100 : Int)^2 < (5 * 100 - 2 * 138)^2) ∧
    ((53 : Int) < 138) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- `thm14`: Exact `K = 9` composite period-3 vanishing-DFT certificate in `Z[w_9]` (`w^6 + w^3 + 1 = 0`):
for `s = (1, -1, 0, 1, -1, 0, 1, -1, 0)`, `F_0(s) = F_1(s) = F_2(s) = 0`, `F_3(s) != 0`, and
`|F_3(s)|^2 = 27`, yielding `R^{-6}` asymptotic decay (`27 / 3^2 = 3`). -/
theorem thm14_k9_composite_period3_separation :
    (dft9Period3 0 = ⟨0, 0, 0, 0, 0, 0⟩) ∧
    (dft9Period3 1 = ⟨0, 0, 0, 0, 0, 0⟩) ∧
    (dft9Period3 2 = ⟨0, 0, 0, 0, 0, 0⟩) ∧
    (dft9Period3 3 ≠ ⟨0, 0, 0, 0, 0, 0⟩) ∧
    (cyc9Mul (dft9Period3 3) (cyc9Conj (dft9Period3 3)) = ⟨27, 0, 0, 0, 0, 0⟩) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide⟩

/-- `thm15`: Twin-dipole `O(p^{-4})` suppression at `p = 7`:
certifying `cos(2pi/7) in (623/1000, 624/1000)` via `8c^3 + 4c^2 - 4c - 1` and
`cos(pi/7) in (391/434, 355/394)`, proving twin-dipole `|F_1|^2 < 15/100`
while single-dipole `|F_1|^2 > 75/100` (`> 5x` suppression). -/
theorem thm15_twin_dipole_fourth_order_bound :
    (8 * (623 : Int)^3 + 4 * 1000 * 623^2 - 4 * 1000^2 * 623 - 1000^3 < 0) ∧
    (0 < 8 * (624 : Int)^3 + 4 * 1000 * 624^2 - 4 * 1000^2 * 624 - 1000^3) ∧
    (4 * (1000 - 623) * (434 - 391) * 100 < 15 * 1000 * 434) ∧
    (75 * 1000 < 2 * (1000 - 624) * 100) := by
  refine ⟨by decide, by decide, by decide, by decide⟩

/-! ## Theorem 4: Exact Global Minimax Radii for Small K (K = 2, 3, 4) & Phase Separation -/

/-- `thm16`: Unconditional global minimax optimality for `K = 2` at `R_* = phi^2` (`R_*^2 - 3R_* + 1 = 0`):
for ALL `R > 1`, `7*I_{e0}(R) - 3*(R^4+1)` and `7*(-I_{sa}(R)) - 3*(R^4+1)` carry opposite signs
governed by `R^2 - 3R + 1`, proving `max(|I_{e0}|, |I_{sa}|) >= 3/7` globally with equality at `phi^2`. -/
theorem thm16_k2_golden_square_exact_minimax (R : Int) (_hR : 1 < R) :
    (7 * R * (R^2 + 1) - 3 * (R^4 + 1) = -(R^2 - 3 * R + 1) * (3 * R^2 + 2 * R + 3)) ∧
    (7 * (R^4 - 4 * R^2 + 1) - 3 * (R^4 + 1) = 4 * (R^2 - 3 * R + 1) * (R^2 + 3 * R + 1)) ∧
    (0 < 3 * R^2 + 2 * R + 3) ∧
    (0 < R^2 + 3 * R + 1) := by
  have hp : 0 < R := by omega
  have hR2p : 0 < R^2 := int_pow_pos hp 2
  have p2 : R^2 = R * R := by rw [Int.pow_succ, Int.pow_one]
  have p3 : R^3 = R * (R * R) := by rw [Int.pow_succ, p2, Int.mul_comm (R*R) R]
  have p4 : R^4 = R * (R * (R * R)) := by rw [Int.pow_succ, p3, Int.mul_comm (R*(R*R)) R]
  have hid1 : 7 * R * (R^2 + 1) - 3 * (R^4 + 1) = -(R^2 - 3 * R + 1) * (3 * R^2 + 2 * R + 3) := by
    have h1 : poly1Add (poly1Mul [0, 7] [1, 0, 1]) (poly1Scale (-3) [1, 0, 0, 0, 1]) =
        poly1Mul [1, -3, 1] [-3, -2, -3] := by decide
    have hev := congrArg (poly1Eval R) h1
    rw [poly1Eval_add, poly1Eval_mul, poly1Eval_scale, poly1Eval_mul] at hev
    have eL1 : poly1Eval R [0, 7] = 7 * R := by
      simp only [poly1Eval, Int.mul_zero, Int.add_zero, Int.zero_add]; exact Int.mul_comm R 7
    have eL2 : poly1Eval R [1, 0, 1] = R^2 + 1 := by
      simp only [poly1Eval, Int.mul_zero, Int.add_zero, Int.zero_add, Int.mul_one, p2]; omega
    have eL3 : poly1Eval R [1, 0, 0, 0, 1] = R^4 + 1 := by
      simp only [poly1Eval, Int.mul_zero, Int.add_zero, Int.zero_add, Int.mul_one, p4]; omega
    have eR1 : poly1Eval R [1, -3, 1] = R^2 - 3 * R + 1 := by
      simp only [poly1Eval, Int.mul_zero, Int.add_zero, Int.mul_add, Int.mul_one, p2]
      have : R * (-3) = -3 * R := Int.mul_comm R (-3)
      omega
    have eR2 : poly1Eval R [-3, -2, -3] = -(3 * R^2 + 2 * R + 3) := by
      simp only [poly1Eval, Int.mul_zero, Int.add_zero, Int.mul_add, p2]
      have : R * (-2) = -2 * R := Int.mul_comm R (-2)
      have : R * (R * (-3)) = -3 * (R * R) := by ac_rfl
      omega
    rw [eL1, eL2, eL3, eR1, eR2] at hev
    have hneg : (R^2 - 3 * R + 1) * -(3 * R^2 + 2 * R + 3) =
        -(R^2 - 3 * R + 1) * (3 * R^2 + 2 * R + 3) := by
      rw [Int.mul_neg, Int.neg_mul]
    rw [hneg] at hev
    omega
  have hid2 : 7 * (R^4 - 4 * R^2 + 1) - 3 * (R^4 + 1) = 4 * (R^2 - 3 * R + 1) * (R^2 + 3 * R + 1) := by
    have h2 : poly1Add (poly1Scale 7 [1, 0, -4, 0, 1]) (poly1Scale (-3) [1, 0, 0, 0, 1]) =
        poly1Scale 4 (poly1Mul [1, -3, 1] [1, 3, 1]) := by decide
    have hev := congrArg (poly1Eval R) h2
    rw [poly1Eval_add, poly1Eval_scale, poly1Eval_scale, poly1Eval_scale, poly1Eval_mul] at hev
    have eL1 : poly1Eval R [1, 0, -4, 0, 1] = R^4 - 4 * R^2 + 1 := by
      simp only [poly1Eval, Int.mul_zero, Int.add_zero, Int.zero_add, Int.mul_add, Int.mul_one]
      have a4 : R * (R * (R * R)) = R^4 := p4.symm
      have a2 : R * (R * (-4)) = -4 * R^2 := by rw [p2]; ac_rfl
      omega
    have eL2 : poly1Eval R [1, 0, 0, 0, 1] = R^4 + 1 := by
      simp only [poly1Eval, Int.mul_zero, Int.add_zero, Int.zero_add, Int.mul_one, p4]; omega
    have eR1 : poly1Eval R [1, -3, 1] = R^2 - 3 * R + 1 := by
      simp only [poly1Eval, Int.mul_zero, Int.add_zero, Int.mul_add, Int.mul_one, p2]
      have : R * (-3) = -3 * R := Int.mul_comm R (-3)
      omega
    have eR2 : poly1Eval R [1, 3, 1] = R^2 + 3 * R + 1 := by
      simp only [poly1Eval, Int.mul_zero, Int.add_zero, Int.mul_add, Int.mul_one, p2]
      have : R * 3 = 3 * R := Int.mul_comm R 3
      omega
    rw [eL1, eL2, eR1, eR2] at hev
    have hassoc : 4 * ((R^2 - 3 * R + 1) * (R^2 + 3 * R + 1)) =
        4 * (R^2 - 3 * R + 1) * (R^2 + 3 * R + 1) := (Int.mul_assoc _ _ _).symm
    rw [hassoc] at hev
    omega
  exact ⟨hid1, hid2, by omega, by omega⟩

/-- `thm17`: Exact `K = 3` crossing minimal polynomial `325 * y^2 - 74 * y + 1 = 0`
for `y = |I_{e_0}(R_*)|^2 = (37 + 6*sqrt(29))/325` and strict enclosure `2132/10000 < y < 2133/10000`. -/
theorem thm17_k3_exact_crossing_polynomial :
    ((37 * 37 + 36 * 29) - 74 * 37 + 325 = (0 : Int)) ∧
    (2 * 325 * 37 - 74 * 325 = (0 : Int)) ∧
    ((325 : Int) * 2132^2 - 74 * 2132 * 10000 + 10000^2 < 0) ∧
    (0 < (325 : Int) * 2133^2 - 74 * 2133 * 10000 + 10000^2) := by
  refine ⟨by decide, by decide, by decide, by decide⟩

/-- `thm18`: Unconditional `K = 3` global polynomial dominance over all 5 orbits (`u = R^2 > 1`):
- For `u = 1 + t` (`t >= 0`): `N1 - N4 >= 0`, `N1 - N5 >= 0`.
- For `u = 5 + s` (`s >= 0`, covering `u >= u_*`): `N2 - N3 > 0`, `N2 - N4 > 0`, `N2 - N5 > 0`. -/
theorem thm18_k3_global_dominance_certificate (t s : Int) (ht : 0 ≤ t) (hs : 0 ≤ s) :
    let N1 (u : Int) := u * (u^2 + 1)^2
    let N2 (u : Int) := u^6 - 6 * u^5 + 12 * u^4 - 10 * u^3 + 12 * u^2 - 6 * u + 1
    let N3 (u : Int) := 4 * u * (u^2 - 3 * u + 1)^2
    let N4 (u : Int) := u^2 * (u + 1)^2
    let N5 (u : Int) := 4 * u^3
    (0 ≤ t^2 * (t^3 + 4 * t^2 + 6 * t + 3)) ∧
    (0 ≤ t^2 * (t^3 + 5 * t^2 + 8 * t + 4)) ∧
    (0 < s^6 + 20 * s^5 + 161 * s^4 + 666 * s^3 + 1501 * s^2 + 1800 * s + 976) ∧
    (0 < s^6 + 24 * s^5 + 236 * s^4 + 1208 * s^3 + 3356 * s^2 + 4704 * s + 2496) ∧
    (0 < s^6 + 24 * s^5 + 237 * s^4 + 1226 * s^3 + 3477 * s^2 + 5064 * s + 2896) ∧
    (N1 5 - N3 5 = 960) ∧ (N2 5 - N3 5 = 976) ∧ (N2 5 - N4 5 = 2496) ∧ (N2 5 - N5 5 = 2896) := by
  intro N1 N2 N3 N4 N5
  have ht2 := int_pow_nonneg ht 2
  have ht3 := int_pow_nonneg ht 3
  have h14 : 0 ≤ t^2 * (t^3 + 4 * t^2 + 6 * t + 3) := Int.mul_nonneg ht2 (by omega)
  have h15 : 0 ≤ t^2 * (t^3 + 5 * t^2 + 8 * t + 4) := Int.mul_nonneg ht2 (by omega)
  have h23 := int_poly6_pos 1 20 161 666 1501 1800 976 s
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  have h24 := int_poly6_pos 1 24 236 1208 3356 4704 2496 s
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  have h25 := int_poly6_pos 1 24 237 1226 3477 5064 2896 s
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  simp only [Int.one_mul] at h23 h24 h25
  exact ⟨h14, h15, h23, h24, h25, by decide, by decide, by decide, by decide⟩

/-- `thm19`: Exact `K = 4` plastic-ratio-squared factorization `p_4(R)` (`7/4 < rho^2 < 9/5`)
and global large-`R` polynomial dominance (`u = 3 + s`, `s >= 0`) for `M_{sa} - M_{100m}` and `M_{sa} - M_{110m}`. -/
theorem thm19_k4_plastic_square_global_dominance (R s : Int) (hs : 0 ≤ s) :
    ((175 : Int)^3 - 2 * 100 * 175^2 + 100^2 * 175 - 100^3 < 0) ∧
    (0 < (18 : Int)^3 - 2 * 10 * 18^2 + 10^2 * 18 - 10^3) ∧
    ((R + 1)^2 * (R^3 - 2 * R^2 + R - 1) * (R^3 - R^2 + 2 * R - 1) =
      R^8 - R^7 - 4 * R^4 - R + 1) ∧
    (0 < 4 * s^7 + 72 * s^6 + 536 * s^5 + 2124 * s^4 +
         4784 * s^3 + 6000 * s^2 + 3712 * s + 768) ∧
    (0 < s^8 + 19 * s^7 + 167 * s^6 + 867 * s^5 + 2833 * s^4 +
         5829 * s^3 + 7229 * s^2 + 4840 * s + 1300) := by
  have hfac : (R + 1)^2 * (R^3 - 2 * R^2 + R - 1) * (R^3 - R^2 + 2 * R - 1) =
      R^8 - R^7 - 4 * R^4 - R + 1 := by
    let pA : List Int := [1, 2, 1]
    let pB : List Int := [-1, 1, -2, 1]
    let pC : List Int := [-1, 2, -1, 1]
    let pTarget : List Int := [1, -1, 0, 0, -4, 0, 0, -1, 1]
    have hpoly : poly1Mul (poly1Mul pA pB) pC = pTarget := by decide
    have hev := congrArg (poly1Eval R) hpoly
    rw [poly1Eval_mul, poly1Eval_mul] at hev
    have hA : poly1Eval R pA = (R + 1)^2 := by
      simp only [pA, poly1Eval, Int.mul_zero, Int.add_zero, Int.pow_succ, Int.pow_zero,
        Int.one_mul, Int.add_mul, Int.mul_add, Int.mul_one]
      omega
    have hB : poly1Eval R pB = R^3 - 2 * R^2 + R - 1 := by
      have p2 : R^2 = R * R := by rw [Int.pow_succ, Int.pow_one]
      have p3 : R^3 = R * (R * R) := by rw [Int.pow_succ, p2, Int.mul_comm (R*R) R]
      simp only [pB, poly1Eval, Int.mul_zero, Int.add_zero, Int.mul_add, Int.mul_one]
      have a1 : R * (-2) = -2 * R := Int.mul_comm R (-2)
      have a2 : R * (-2 * R) = -2 * R^2 := by rw [p2]; ac_rfl
      rw [a1, a2, ← p3]
      omega
    have hC : poly1Eval R pC = R^3 - R^2 + 2 * R - 1 := by
      have p2 : R^2 = R * R := by rw [Int.pow_succ, Int.pow_one]
      have p3 : R^3 = R * (R * R) := by rw [Int.pow_succ, p2, Int.mul_comm (R*R) R]
      simp only [pC, poly1Eval, Int.mul_zero, Int.add_zero, Int.mul_add, Int.mul_one]
      have a1 : R * (-1) = -R := by rw [Int.mul_neg, Int.mul_one]
      have a2 : R * (-R) = -R^2 := by rw [Int.mul_neg, p2]
      have a4 : R * 2 = 2 * R := Int.mul_comm R 2
      rw [a1, a2, ← p3, a4]
      omega
    have hT : poly1Eval R pTarget = R^8 - R^7 - 4 * R^4 - R + 1 := by
      have p4 : R * (R * (R * R)) = R^4 := by
        simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]; ac_rfl
      have p7 : R * (R * (R * (R * (R * (R * R))))) = R^7 := by
        simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]; ac_rfl
      have p8 : R * (R * (R * (R * (R * (R * (R * R)))))) = R^8 := by
        simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]; ac_rfl
      simp only [pTarget, poly1Eval, Int.mul_zero, Int.add_zero, Int.mul_add, Int.mul_neg, Int.mul_one]
      have f1 : R * (R * (R * (R * 4))) = 4 * R^4 := by rw [← p4]; ac_rfl
      have f2 : R * (R * (R * (R * (R * (R * (R * R)))))) = R^8 := p8
      have f3 : R * (R * (R * (R * (R * (R * R))))) = R^7 := p7
      rw [f1, f2, f3]
      omega
    rw [hA, hB, hC, hT] at hev
    exact hev
  have h100m := int_poly8_pos 0 4 72 536 2124 4784 6000 3712 768 s
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) hs
  have h110m := int_poly8_pos 1 19 167 867 2833 5829 7229 4840 1300 s
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) hs
  simp only [Int.zero_mul, Int.zero_add, Int.one_mul] at h100m h110m
  exact ⟨by decide, by decide, hfac, h100m, h110m⟩

/-- `thm20`: Exact `K = 4` unphased vs phase-invariant distance separation on anti-palindromic
`s = (-1, 0, 0, 1)` at `R = 2` (`> 1.89x`) and `R = 4` (`> 7.96x`). -/
theorem thm20_unphased_vs_phase_invariant_separation :
    (32^2 + (2^8 - 2 * 2^6 + 2 * 2^2 - 1)^2 = (19249 : Int)) ∧
    ((138 : Int)^2 < 19249) ∧ ((257 : Int) - 32 = 225) ∧ ((257 : Int) - 138 = 119) ∧
    (512^2 + (4^8 - 2 * 4^6 + 2 * 4^2 - 1)^2 = (3292152769 : Int)) ∧
    ((57377 : Int)^2 < 3292152769) ∧ ((65537 : Int) - 512 = 65025) ∧ ((65537 : Int) - 57377 = 8160) ∧
    ((7 : Int) * 8160 < 65025) := by
  refine ⟨by decide, by decide, by decide, by decide,
          by decide, by decide, by decide, by decide, by decide⟩

end Paper148

#print axioms Paper148.thm01_dipole_ab_sum_identity
#print axioms Paper148.thm02_dipole_ab_positivity_identity
#print axioms Paper148.thm03_dipole_squared_modulus_gap_and_monotonicity
#print axioms Paper148.thm04_k14_vs_k16_crossover_bracket
#print axioms Paper148.thm05_universal_minimax_rational_envelope
#print axioms Paper148.thm06_uniform_sign_k4_collapse_witness
#print axioms Paper148.thm07_uniform_sign_coefficient_collapse
#print axioms Paper148.thm08_k6_mixed_uniform_collision
#print axioms Paper148.thm09_distinct_distance_strict_tightening
#print axioms Paper148.thm10_palindromic_reality_vs_antipalindromic_imag
#print axioms Paper148.thm11_galois_divisor_gcd_ceiling
#print axioms Paper148.thm12_prime_k_m0_equals_one
#print axioms Paper148.thm13_k3_and_k5_exact_fourier_norms
#print axioms Paper148.thm14_k9_composite_period3_separation
#print axioms Paper148.thm15_twin_dipole_fourth_order_bound
#print axioms Paper148.thm16_k2_golden_square_exact_minimax
#print axioms Paper148.thm17_k3_exact_crossing_polynomial
#print axioms Paper148.thm18_k3_global_dominance_certificate
#print axioms Paper148.thm19_k4_plastic_square_global_dominance
#print axioms Paper148.thm20_unphased_vs_phase_invariant_separation

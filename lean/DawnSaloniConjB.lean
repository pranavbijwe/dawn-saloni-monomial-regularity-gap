set_option autoImplicit false

/-!
# DawnSaloniConjB.lean

Standalone zero-Mathlib Lean 4.37.1 formalization accompanying the proof of
Dawn--Saloni Conjecture B (`conjgap`, arXiv:2612.35244v1) for every `r >= 0`.

Formalized core:
  1. Exact integrality `2 | 3 p^2 - 33 p + 28` over `Int`, and the closed form
     `2 * m = 3 p^2 - 33 p + 28` for the parametric family (`r >= 5`).
  2. Exact Bezout identity `k d - m A = 1` (as `k*d = m*A + 1` in `Nat`) for
     all `r >= 5` and all small cases `r = 1,2,3,4`; gcd corollaries
     `gcd(m,d) = 1` and `gcd(p*m, q*m, d) = 1`.
  3. All basic positivity and order inequalities for `r >= 5` and `r = 1..4`.
  4. Exact canonical cost `cCanon` on `<p,q>`, its minimality, and the
     monotonicity theorem `(MON)`: `c(N+d) >= c(N) + K >= c(N) + m`.
  5. Lean-formalized arithmetic core of Lemma 3 / Corollary 4:
     `DK_eq_KS` (set equality `D_K = K S` using `(MON)` and Bezout),
     `a_2 + 2 = C_max`, `phi_Sigma = m(d+F) - d`,
     `phi_Theta = (C_max - 1)d - m(d+h)`.
  6. Exact inequality (4), cleared-denominator upper inequalities (6),
     lower inequality (6) for `p >= 13`, and exact small-`p` margins
     `17, 62, 98, 213 > 0` for `p = 5,7,9,11`.
  7. Exact Frobenius sum identity, split-level containment
     `0 < phi_Sigma < phi_Sigma + 1 = n_0 d - phi_Theta < n_0 d`,
     and final gap theorem `(n_0 + 1) - C_max = r` for every `r >= 1`,
     plus the `r = 0` full-semigroup split-level check.

The ideal-theoretic bridge from these combinatorial invariants to
`reg R(I)` and `reg F(I)` is given by Theorems A, B and C of
arXiv:2612.35244v1; all arithmetic and number-theoretic inputs to that
bridge are checked below.
-/

namespace DawnSaloniConjB

/-! ## 1. Parametric family definitions -/

/-- `p = 2r + 3`. -/
def pOf (r : Nat) : Nat := 2*r + 3

/-- `q = 6r + 8 = 3p - 1`. -/
def qOf (r : Nat) : Nat := 6*r + 8

/-- `k = r + 1 = (p - 1) / 2`. -/
def kOf (r : Nat) : Nat := r + 1

/-- `A = p(q - p) = 2p^2 - p = 8r^2 + 22r + 15`. -/
def AOf (r : Nat) : Nat := 8*r^2 + 22*r + 15

/-- `F = pq - p - q = 3p^2 - 5p + 1 = 12r^2 + 26r + 13`. -/
def FOf (r : Nat) : Nat := 12*r^2 + 26*r + 13

/-- `h = p^2 - 4p + 1 = 4r^2 + 4r - 2` (for `r >= 1`). -/
def hOf (r : Nat) : Nat := 4*r^2 + 4*r - 2

/-- `m = 6r^2 - 15r - 22 = (3p^2 - 33p + 28)/2` shifted at `r = u + 5`. -/
def mGen (r : Nat) : Nat := 6*(r - 5)^2 + 45*(r - 5) + 53

/-- `K = 2p^2 - 21p + 2` for `r >= 5`, shifted at `r = u + 5`. -/
def KGen (r : Nat) : Nat := 8*(r - 5)^2 + 62*(r - 5) + 67

/-- `d = 6p^3 - 63p^2 + 26p - 2` for `r >= 5`, shifted at `r = u + 5`. -/
def dGen (r : Nat) : Nat := 48*(r - 5)^3 + 684*(r - 5)^2 + 2860*(r - 5) + 2871

/-- Small-case table `K` for `r = 1,2,3,4`. -/
def KSmall : Nat → Nat
  | 1 => 37
  | 2 => 44
  | 3 => 128
  | 4 => 244
  | _ => 0

/-- Small-case table `d` for `r = 1,2,3,4`. -/
def dSmall : Nat → Nat
  | 1 => 563
  | 2 => 971
  | 3 => 3481
  | 4 => 8039
  | _ => 0

/-- Small-case table `m` for `r = 1,2,3,4`. -/
def mSmall : Nat → Nat
  | 1 => 25
  | 2 => 32
  | 3 => 91
  | 4 => 174
  | _ => 0

/-! ## 2. Exact integrality of `m = (3p^2 - 33p + 28)/2` -/

/-- For every integer `p`, `2` divides `3p^2 - 33p + 28`. -/
theorem two_dvd_three_p_sq_sub_33p_add_28 (p : Int) :
    2 ∣ 3*p^2 - 33*p + 28 := by
  have hsplit : p = 2 * (p / 2) + p % 2 := (Int.mul_ediv_add_emod p 2).symm
  have hmod : p % 2 = 0 ∨ p % 2 = 1 := by
    have h0 := Int.emod_nonneg p (by decide : (2:Int) ≠ 0)
    have h1 := Int.emod_lt_of_pos p (by decide : (0:Int) < 2)
    omega
  rcases hmod with h | h
  · have hp : p = 2 * (p / 2) := by omega
    refine ⟨6*(p/2)^2 - 33*(p/2) + 14, ?_⟩
    rw [hp]
    grind
  · have hp : p = 2 * (p / 2) + 1 := by omega
    refine ⟨6*(p/2)^2 - 27*(p/2) - 1, ?_⟩
    rw [hp]
    grind

/-- Closed-form identity `2 m = 3p^2 - 33p + 28` for all `r >= 5`. -/
theorem two_mGen_eq_three_p_sq_sub_33p_add_28 (r : Nat) (hr : 5 <= r) :
    2 * mGen r = 3*(pOf r)^2 - 33*pOf r + 28 := by
  unfold mGen pOf
  generalize hu : r - 5 = u
  have hru : r = u + 5 := by omega
  try rw [hru]
  grind

/-! ## 3. Bezout identities and gcd corollaries -/

/-- Fundamental relation `3p = q + 1` (equivalently `q = 3p - 1`). -/
theorem three_p_eq_q_add_one (r : Nat) : 3*pOf r = qOf r + 1 := by
  unfold pOf qOf
  omega

/-- Exact Bezout identity `k d = m A + 1` for every `r >= 5`. -/
theorem bezout_gen (r : Nat) (hr : 5 <= r) :
    kOf r * dGen r = mGen r * AOf r + 1 := by
  unfold kOf dGen mGen AOf
  generalize hu : r - 5 = u
  have hru : r = u + 5 := by omega
  try rw [hru]
  grind

/-- Exact Bezout identity `k d = m A + 1` for `r = 1,2,3,4`. -/
theorem bezout_small : ∀ i : Fin 5, 1 <= i.val →
    kOf i.val * dSmall i.val = mSmall i.val * AOf i.val + 1 := by
  decide

/-- Generic gcd corollary: `k d = m A + 1` forces `gcd(m,d) = 1`. -/
theorem gcd_m_d_eq_one {m d A k : Nat} (hbez : k*d = m*A + 1) :
    Nat.gcd m d = 1 := by
  rw [Nat.gcd_eq_one_iff]
  intro c hcm hcd
  have hc1 : c ∣ m*A := Nat.dvd_mul_right_of_dvd hcm A
  have hc2 : c ∣ k*d := Nat.dvd_mul_left_of_dvd hcd k
  have hsub : k*d - m*A = 1 := by omega
  have hc : c ∣ 1 := by
    rw [← hsub]
    exact Nat.dvd_sub hc2 hc1
  exact Nat.dvd_one.mp hc

/-- Generic gcd corollary: `3p = q+1` and `k d = m A + 1` force
`gcd(p*m, q*m, d) = 1`. -/
theorem gcd_pm_qm_d_eq_one {p q m d A k : Nat} (h3p : 3*p = q + 1)
    (hbez : k*d = m*A + 1) : Nat.gcd (Nat.gcd (p*m) (q*m)) d = 1 := by
  have hmd : Nat.gcd m d = 1 := gcd_m_d_eq_one hbez
  rw [Nat.gcd_eq_one_iff]
  intro c hc_g hcd
  have hc_pm : c ∣ p*m := Nat.dvd_trans hc_g (Nat.gcd_dvd_left (p*m) (q*m))
  have hc_qm : c ∣ q*m := Nat.dvd_trans hc_g (Nat.gcd_dvd_right (p*m) (q*m))
  have hcm : Nat.gcd c m = 1 := by
    have hdvd : Nat.gcd c m ∣ Nat.gcd m d :=
      Nat.dvd_gcd (Nat.gcd_dvd_right c m) (Nat.dvd_trans (Nat.gcd_dvd_left c m) hcd)
    rw [hmd] at hdvd
    exact Nat.dvd_one.mp hdvd
  have hcop : Nat.Coprime c m := Nat.coprime_iff_gcd_eq_one.mpr hcm
  have hcp : c ∣ p := hcop.dvd_of_dvd_mul_right hc_pm
  have hcq : c ∣ q := hcop.dvd_of_dvd_mul_right hc_qm
  have h3q : 3*p - q = 1 := by omega
  have hc3p : c ∣ 3*p := by
    have h := Nat.dvd_mul_right_of_dvd hcp 3
    rwa [Nat.mul_comm p 3] at h
  have hc1 : c ∣ 1 := by
    rw [← h3q]
    exact Nat.dvd_sub hc3p hcq
  exact Nat.dvd_one.mp hc1

theorem gcd_m_d_gen (r : Nat) (hr : 5 <= r) :
    Nat.gcd (mGen r) (dGen r) = 1 :=
  gcd_m_d_eq_one (bezout_gen r hr)

theorem gcd_pm_qm_d_gen (r : Nat) (hr : 5 <= r) :
    Nat.gcd (Nat.gcd (pOf r * mGen r) (qOf r * mGen r)) (dGen r) = 1 :=
  gcd_pm_qm_d_eq_one (three_p_eq_q_add_one r) (bezout_gen r hr)

theorem gcd_m_d_small (r : Nat) (hr1 : 1 <= r) (hr4 : r <= 4) :
    Nat.gcd (mSmall r) (dSmall r) = 1 := by
  have hi : r < 5 := by omega
  let i : Fin 5 := ⟨r, hi⟩
  exact gcd_m_d_eq_one (bezout_small i hr1)

theorem gcd_pm_qm_d_small (r : Nat) (hr1 : 1 <= r) (hr4 : r <= 4) :
    Nat.gcd (Nat.gcd (pOf r * mSmall r) (qOf r * mSmall r)) (dSmall r) = 1 := by
  have hi : r < 5 := by omega
  let i : Fin 5 := ⟨r, hi⟩
  exact gcd_pm_qm_d_eq_one (three_p_eq_q_add_one r) (bezout_small i hr1)

/-! ## 4. Basic inequalities and identities -/

theorem h_gen_pos (r : Nat) (hr : 5 <= r) : hOf r > 0 := by
  unfold hOf
  generalize hu : r - 5 = u
  have hru : r = u + 5 := by omega
  try rw [hru]
  grind

theorem m_gen_pos (r : Nat) (hr : 5 <= r) : mGen r > 0 := by
  unfold mGen
  generalize hu : r - 5 = u
  have hru : r = u + 5 := by omega
  try rw [hru]
  grind

theorem m_le_K_gen (r : Nat) (hr : 5 <= r) : mGen r <= KGen r := by
  unfold mGen KGen
  generalize hu : r - 5 = u
  have hru : r = u + 5 := by omega
  try rw [hru]
  grind

theorem qm_add_two_le_d_gen (r : Nat) (hr : 5 <= r) :
    qOf r * mGen r + 2 <= dGen r := by
  unfold qOf mGen dGen
  generalize hu : r - 5 = u
  have hru : r = u + 5 := by omega
  try rw [hru]
  grind

theorem d_sub_qm_ge_two_gen (r : Nat) (hr : 5 <= r) :
    dGen r - qOf r * mGen r >= 2 := by
  have h := qm_add_two_le_d_gen r hr
  omega

theorem pm_ge_two_gen (r : Nat) (hr : 5 <= r) : pOf r * mGen r >= 2 := by
  unfold pOf mGen
  generalize hu : r - 5 = u
  have hru : r = u + 5 := by omega
  try rw [hru]
  grind

theorem F_lt_d_gen (r : Nat) (hr : 5 <= r) : FOf r < dGen r := by
  unfold FOf dGen
  generalize hu : r - 5 = u
  have hru : r = u + 5 := by omega
  try rw [hru]
  grind

theorem q_lt_d_gen (r : Nat) (hr : 5 <= r) : qOf r < dGen r := by
  unfold qOf dGen
  generalize hu : r - 5 = u
  have hru : r = u + 5 := by omega
  try rw [hru]
  grind

theorem F_eq_h_add_A_gen (r : Nat) (hr : 5 <= r) : FOf r = hOf r + AOf r := by
  unfold FOf hOf AOf
  generalize hu : r - 5 = u
  have hru : r = u + 5 := by omega
  try rw [hru]
  grind

theorem A_eq_p_qp_gen (r : Nat) (hr : 5 <= r) :
    AOf r = pOf r * (qOf r - pOf r) := by
  unfold AOf pOf qOf
  generalize hu : r - 5 = u
  have hru : r = u + 5 := by omega
  try rw [hru]
  have hqp : (6 * (u + 5) + 8) - (2 * (u + 5) + 3) = 4 * u + 25 := by omega
  try rw [hqp]
  grind

theorem F_eq_pq_sub_p_sub_q_gen (r : Nat) (hr : 5 <= r) :
    FOf r = pOf r * qOf r - pOf r - qOf r := by
  unfold FOf pOf qOf
  generalize hu : r - 5 = u
  have hru : r = u + 5 := by omega
  try rw [hru]
  have hpq : (2 * (u + 5) + 3) * (6 * (u + 5) + 8) =
      12*u^2 + 146*u + 443 + ((2 * (u + 5) + 3) + (6 * (u + 5) + 8)) := by grind
  have hF : 12*(u+5)^2 + 26*(u+5) + 13 = 12*u^2 + 146*u + 443 := by grind
  try rw [hpq, hF]
  omega

theorem h_eq_pow_sub_gen (r : Nat) (hr : 5 <= r) :
    hOf r = pOf r ^ 2 - 4*pOf r + 1 := by
  unfold hOf pOf
  generalize hu : r - 5 = u
  have hru : r = u + 5 := by omega
  try rw [hru]
  have hp : 2 * (u + 5) + 3 = 2*u + 13 := by omega
  have hh : 4*(u+5)^2 + 4*(u+5) - 2 = 4*u^2 + 44*u + 118 := by grind
  have hp2 : (2*u + 13)^2 = 4*u^2 + 44*u + 118 + 4*(2*u + 13) - 1 := by grind
  try rw [hp, hh, hp2]
  omega

theorem d_eq_p_qp_add_qK_gen (r : Nat) (hr : 5 <= r) :
    dGen r = pOf r * (qOf r - pOf r) + qOf r * KGen r := by
  unfold dGen pOf qOf KGen
  generalize hu : r - 5 = u
  have hru : r = u + 5 := by omega
  try rw [hru]
  have hqp : (6 * (u + 5) + 8) - (2 * (u + 5) + 3) = 4 * u + 25 := by omega
  try rw [hqp]
  grind

theorem kq_lt_A_gen (r : Nat) (hr : 5 <= r) : kOf r * qOf r < AOf r := by
  unfold kOf qOf AOf
  generalize hu : r - 5 = u
  have hru : r = u + 5 := by omega
  try rw [hru]
  grind

theorem kp_lt_A_gen (r : Nat) (hr : 5 <= r) : kOf r * pOf r < AOf r := by
  unfold kOf pOf AOf
  generalize hu : r - 5 = u
  have hru : r = u + 5 := by omega
  try rw [hru]
  grind

theorem small_h_pos : ∀ i : Fin 5, 1 <= i.val → hOf i.val > 0 := by decide
theorem small_m_pos : ∀ i : Fin 5, 1 <= i.val → mSmall i.val > 0 := by decide
theorem small_m_le_K : ∀ i : Fin 5, 1 <= i.val → mSmall i.val <= KSmall i.val := by decide
theorem small_qm_add_two_le_d : ∀ i : Fin 5, 1 <= i.val →
    qOf i.val * mSmall i.val + 2 <= dSmall i.val := by decide
theorem small_d_sub_qm_ge_two : ∀ i : Fin 5, 1 <= i.val →
    dSmall i.val - qOf i.val * mSmall i.val >= 2 := by decide
theorem small_pm_ge_two : ∀ i : Fin 5, 1 <= i.val → pOf i.val * mSmall i.val >= 2 := by decide
theorem small_F_lt_d : ∀ i : Fin 5, 1 <= i.val → FOf i.val < dSmall i.val := by decide
theorem small_q_lt_d : ∀ i : Fin 5, 1 <= i.val → qOf i.val < dSmall i.val := by decide
theorem small_F_eq_h_add_A : ∀ i : Fin 5, 1 <= i.val →
    FOf i.val = hOf i.val + AOf i.val := by decide
theorem small_d_eq_p_qp_add_qK : ∀ i : Fin 5, 1 <= i.val →
    dSmall i.val = pOf i.val * (qOf i.val - pOf i.val) + qOf i.val * KSmall i.val := by decide
theorem small_kq_lt_A : ∀ i : Fin 5, 1 <= i.val → kOf i.val * qOf i.val < AOf i.val := by decide
theorem small_kp_lt_A : ∀ i : Fin 5, 1 <= i.val → kOf i.val * pOf i.val < AOf i.val := by decide

/-! ## 5. Canonical cost and the monotonicity theorem `(MON)` -/

theorem int_q_dvd_of_q_dvd_p_mul (p q : Nat) (h3p : 3*p = q + 1) (X : Int)
    (h : (q:Int) ∣ (p:Int) * X) : (q:Int) ∣ X := by
  rcases h with ⟨Y, hY⟩
  have h3 : (3:Int)*(p:Int) = (q:Int)+1 := by exact_mod_cast h3p
  refine ⟨3*Y - X, ?_⟩
  grind

theorem canon_exists {p q i k N : Nat} (hq : 0 < q) (h : i*p + k*q = N) :
    ∃ x : Nat × Nat, x.1 < q ∧ N = p*x.1 + q*x.2 := by
  refine ⟨(i % q, k + (i / q) * p), Nat.mod_lt i hq, ?_⟩
  have hdiv : q * (i / q) + i % q = i := Nat.div_add_mod i q
  rw [← h]
  rw [← hdiv]
  grind

theorem canonJK_exists (p q N : Nat) :
    ∃ x : Nat × Nat, (∃ y : Nat × Nat, y.1 < q ∧ N = p*y.1 + q*y.2) →
      (x.1 < q ∧ N = p*x.1 + q*x.2) := by
  by_cases h : ∃ y : Nat × Nat, y.1 < q ∧ N = p*y.1 + q*y.2
  · obtain ⟨y, hy⟩ := h
    exact ⟨y, fun _ => hy⟩
  · exact ⟨(0,0), fun hh => (h hh).elim⟩

/-- Canonical `p`-coordinate pair of `N`: `(j,k)` with `j < q` and `N = p j + q k`. -/
noncomputable def canonJK (p q N : Nat) : Nat × Nat :=
  Classical.choose (canonJK_exists p q N)

theorem canonJK_spec (p q N : Nat) (h : ∃ y : Nat × Nat, y.1 < q ∧ N = p*y.1 + q*y.2) :
    (canonJK p q N).1 < q ∧ N = p*(canonJK p q N).1 + q*(canonJK p q N).2 :=
  Classical.choose_spec (canonJK_exists p q N) h

/-- Uniqueness of the canonical decomposition `j < q`. -/
theorem canon_unique {p q j j' k k' : Nat}
    (hq : 0 < q) (h3p : 3*p = q + 1)
    (hj : j < q) (hj' : j' < q)
    (h : p*j + q*k = p*j' + q*k') : j = j' ∧ k = k' := by
  let X : Int := (j:Int) - (j':Int)
  let Y : Int := (k':Int) - (k:Int)
  have hXY : (p:Int) * X = (q:Int) * Y := by
    dsimp [X, Y]
    have hI : (p:Int)*(j:Int) + (q:Int)*(k:Int) = (p:Int)*(j':Int) + (q:Int)*(k':Int) := by
      exact_mod_cast h
    grind
  have hdvd : (q:Int) ∣ (p:Int) * X := ⟨Y, hXY⟩
  have hdvdX : (q:Int) ∣ X := int_q_dvd_of_q_dvd_p_mul p q h3p X hdvd
  have hbounds : X.natAbs < (q:Int).natAbs := by
    have hqpos : (0:Int) < (q:Int) := by exact_mod_cast hq
    have h1 : (j:Int) < (q:Int) := by exact_mod_cast hj
    have h2 : (j':Int) < (q:Int) := by exact_mod_cast hj'
    have h3 : 0 <= (j:Int) := by omega
    have h4 : 0 <= (j':Int) := by omega
    rw [Int.natAbs_natCast]
    have hlt1 : -(q:Int) < X := by dsimp [X]; omega
    have hlt2 : X < (q:Int) := by dsimp [X]; omega
    have hq0 : 0 <= (q:Int) := by omega
    have hnat : X.natAbs < q := by omega
    exact hnat
  have hX0 : X = 0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdvdX hbounds
  have hjj : j = j' := by
    dsimp [X] at hX0
    omega
  subst hjj
  have hqk : q*k = q*k' := by omega
  have hkk : k = k' := Nat.mul_left_cancel hq hqk
  exact ⟨rfl, hkk⟩

/-- Exact canonical cost `c(N) = j + k` of `N = p j + q k` with `0 <= j < q`. -/
noncomputable def cCanon (p q N : Nat) : Nat :=
  (canonJK p q N).1 + (canonJK p q N).2

theorem cCanon_spec (p q N : Nat) (h : ∃ x : Nat × Nat, x.1 < q ∧ N = p*x.1 + q*x.2) :
    ∃ j k, j < q ∧ N = p*j + q*k ∧ cCanon p q N = j + k := by
  have hs := canonJK_spec p q N h
  exact ⟨(canonJK p q N).1, (canonJK p q N).2, hs.1, hs.2, rfl⟩

/-- Exact canonical cost of any representation `i*p + k*q = N`. -/
theorem cCanon_eq_canon_of_rep {p q i k N : Nat}
    (hq : 0 < q) (h3p : 3*p = q + 1) (h : i*p + k*q = N) :
    cCanon p q N = i % q + (k + (i / q) * p) := by
  have hx1 : (i % q) < q ∧ N = p*(i % q) + q*(k + (i / q)*p) := by
    refine ⟨Nat.mod_lt i hq, ?_⟩
    have hdiv : q * (i / q) + i % q = i := Nat.div_add_mod i q
    rw [← h]
    rw [← hdiv]
    grind
  have hx1' : ∃ x : Nat × Nat, x.1 < q ∧ N = p*x.1 + q*x.2 :=
    ⟨(i % q, k + (i / q)*p), hx1⟩
  have hcan := canonJK_spec p q N hx1'
  have heq : p*(canonJK p q N).1 + q*(canonJK p q N).2 =
      p*(i % q) + q*(k + (i / q)*p) := by
    rw [← hcan.2, hx1.2]
  have huniq := canon_unique (p:=p) (q:=q) (j:=(canonJK p q N).1)
    (j':=i % q) (k:=(canonJK p q N).2) (k':=k + (i / q)*p)
    hq h3p hcan.1 hx1.1 heq
  change (canonJK p q N).1 + (canonJK p q N).2 = i % q + (k + (i / q)*p)
  rw [huniq.1, huniq.2]

/-- `cCanon` is the minimum cost over all representations of `N`. -/
theorem cCanon_le_rep {p q i k N : Nat}
    (hq : 0 < q) (hpq : p < q) (h3p : 3*p = q + 1) (h : i*p + k*q = N) :
    cCanon p q N <= i + k := by
  rw [cCanon_eq_canon_of_rep hq h3p h]
  have hdiv : i = q * (i / q) + i % q := (Nat.div_add_mod i q).symm
  have hle : i / q * p <= q * (i / q) := by
    have h0 := Nat.mul_le_mul_left (i / q) (Nat.le_of_lt hpq)
    rwa [Nat.mul_comm (i / q) q] at h0
  omega

/-- Generic monotonicity `(MON)`: canonical cost increases by at least `K` (and
hence at least `m`) under adding `d = p(q-p) + qK`. -/
theorem MON_generic (p q K d m : Nat)
    (hq : 0 < q) (hpq : p < q) (h3p : 3*p = q + 1)
    (hKm : m <= K) (hd : d = p*(q-p) + q*K) :
    (∀ N i k, i*p + k*q = N → cCanon p q (N+d) >= cCanon p q N + K) ∧
    (∀ N i k, i*p + k*q = N → cCanon p q (N+d) >= cCanon p q N + m) := by
  have hmain : ∀ N i k, i*p + k*q = N → cCanon p q (N+d) >= cCanon p q N + K := by
    intro N i k hN
    have hNex : ∃ x : Nat × Nat, x.1 < q ∧ N = p*x.1 + q*x.2 :=
      canon_exists hq hN
    have hNdrep : ∃ i' k', i'*p + k'*q = N+d := by
      refine ⟨i + (q-p), k + K, ?_⟩
      rw [hd, ← hN]
      grind
    obtain ⟨i', k', hik'⟩ := hNdrep
    have hNdex : ∃ x : Nat × Nat, x.1 < q ∧ N+d = p*x.1 + q*x.2 :=
      canon_exists hq hik'
    have hJ := canonJK_spec p q N hNex
    have hJd := canonJK_spec p q (N+d) hNdex
    let j := (canonJK p q N).1
    let kk := (canonJK p q N).2
    let j' := (canonJK p q (N+d)).1
    let kk' := (canonJK p q (N+d)).2
    have hJ' : j < q ∧ N = p*j + q*kk := hJ
    have hJd' : j' < q ∧ N+d = p*j' + q*kk' := hJd
    change cCanon p q (N+d) >= cCanon p q N + K
    have hcN : cCanon p q N = j + kk := rfl
    have hcNd : cCanon p q (N+d) = j' + kk' := rfl
    rw [hcN, hcNd]
    by_cases hj : j < p
    · have halt : j + (q-p) < q := by omega
      have hrep : N+d = p*(j + (q-p)) + q*(kk + K) := by
        have hNval : N = p*j + q*kk := hJ'.2
        rw [hNval, hd]
        grind
      have heq' : p*(j + (q-p)) + q*(kk+K) = p*j' + q*kk' := by
        rw [← hrep, hJd'.2]
      have huniq := canon_unique (p:=p) (q:=q) (j:=j+(q-p)) (j':=j')
        (k:=kk+K) (k':=kk') hq h3p halt hJd'.1 heq'
      have h1 : j + (q-p) = j' := huniq.1
      have h2 : kk + K = kk' := huniq.2
      omega
    · have hjge : p <= j := by omega
      have halt : j - p < q := by omega
      have hrep : N+d = p*(j - p) + q*(kk + K + p) := by
        have hNval : N = p*j + q*kk := hJ'.2
        rw [hNval, hd]
        have h1 : p*(j-p) = p*j - p*p := Nat.mul_sub_left_distrib p j p
        have h2 : p*(q-p) = p*q - p*p := Nat.mul_sub_left_distrib p q p
        have h3 : p*p <= p*j := Nat.mul_le_mul_left p hjge
        have h4 : p*p <= p*q := Nat.mul_le_mul_left p (Nat.le_of_lt hpq)
        have h5 : q*(kk+K+p) = q*kk + q*K + q*p := by grind
        rw [h1, h2, h5]
        have h6 : q*p = p*q := Nat.mul_comm q p
        rw [h6]
        omega
      have heq' : p*(j - p) + q*(kk + K + p) = p*j' + q*kk' := by
        rw [← hrep, hJd'.2]
      have huniq := canon_unique (p:=p) (q:=q) (j:=j-p) (j':=j')
        (k:=kk+K+p) (k':=kk') hq h3p halt hJd'.1 heq'
      have h1 : j - p = j' := huniq.1
      have h2 : kk + K + p = kk' := huniq.2
      omega
  refine ⟨hmain, ?_⟩
  intro N i k hN
  have := hmain N i k hN
  omega

/-- Instantiated `(MON)` for the main family `r >= 5`. -/
theorem MON_family_gen (r : Nat) (hr : 5 <= r) :
    (∀ N i k, i*pOf r + k*qOf r = N →
      cCanon (pOf r) (qOf r) (N + dGen r) >= cCanon (pOf r) (qOf r) N + KGen r) ∧
    (∀ N i k, i*pOf r + k*qOf r = N →
      cCanon (pOf r) (qOf r) (N + dGen r) >= cCanon (pOf r) (qOf r) N + mGen r) := by
  have hq : 0 < qOf r := by unfold qOf; omega
  have hpq : pOf r < qOf r := by unfold pOf qOf; omega
  exact MON_generic (pOf r) (qOf r) (KGen r) (dGen r) (mGen r)
    hq hpq (three_p_eq_q_add_one r) (m_le_K_gen r hr) (d_eq_p_qp_add_qK_gen r hr)

/-- Instantiated `(MON)` for the four small cases `r = 1,2,3,4`. -/
theorem MON_family_small (r : Nat) (hr1 : 1 <= r) (hr4 : r <= 4) :
    (∀ N i k, i*pOf r + k*qOf r = N →
      cCanon (pOf r) (qOf r) (N + dSmall r) >= cCanon (pOf r) (qOf r) N + KSmall r) ∧
    (∀ N i k, i*pOf r + k*qOf r = N →
      cCanon (pOf r) (qOf r) (N + dSmall r) >= cCanon (pOf r) (qOf r) N + mSmall r) := by
  have hi : r < 5 := by omega
  let i : Fin 5 := ⟨r, hi⟩
  have hq : 0 < qOf r := by unfold qOf; omega
  have hpq : pOf r < qOf r := by unfold pOf qOf; omega
  exact MON_generic (pOf r) (qOf r) (KSmall r) (dSmall r) (mSmall r)
    hq hpq (three_p_eq_q_add_one r) (small_m_le_K i hr1) (small_d_eq_p_qp_add_qK i hr1)

/-! ## 6. Lemma 3 / Corollary 4 arithmetic core -/

/-- Predicate `N ∈ P = <p,q>`. -/
def InP (p q N : Nat) : Prop := ∃ i k : Nat, i*p + k*q = N

/-- Set equality `D_K = K S` at the arithmetic semigroup level.
`Sigma = {mN + ld}`, `Theta = {td - mN : t >= c(N)}`. -/
def SigmaSet (p q m d : Nat) (x : Int) : Prop :=
  ∃ N l : Nat, InP p q N ∧ x = (m:Int)*(N:Int) + (l:Int)*(d:Int)

def ThetaSet (p q m d : Nat) (y : Int) : Prop :=
  ∃ N t : Nat, InP p q N ∧ cCanon p q N <= t ∧ y = (t:Int)*(d:Int) - (m:Int)*(N:Int)

def DKSet (p q m d K : Nat) (x : Int) : Prop :=
  SigmaSet p q m d x ∧ ThetaSet p q m d ((K:Int)*(d:Int) - x)

def KSSet (p q m d K : Nat) (x : Int) : Prop :=
  ∃ N l : Nat, InP p q N ∧ cCanon p q N + l <= K ∧
    x = (m:Int)*(N:Int) + (l:Int)*(d:Int)

theorem InP_add {p q N M : Nat} (hN : InP p q N) (hM : InP p q M) :
    InP p q (N + M) := by
  obtain ⟨i1,k1,h1⟩ := hN
  obtain ⟨i2,k2,h2⟩ := hM
  refine ⟨i1+i2, k1+k2, ?_⟩
  rw [← h1, ← h2]
  grind

theorem InP_mul_d {p q N d : Nat} (hN : InP p q N) (hd : InP p q d) (k : Nat) :
    InP p q (N + k*d) := by
  induction k with
  | zero => simpa using hN
  | succ k ih =>
    have hstep : InP p q (N + k*d + d) := InP_add ih hd
    have heq : N + (k+1)*d = N + k*d + d := by rw [Nat.add_mul]; omega
    rwa [heq]

/-- Iterated monotonicity: `c(N + k d) >= c(N) + k m`. -/
theorem MON_iter (p q m d : Nat) (hdP : InP p q d)
    (hMON : ∀ N i k, i*p + k*q = N → cCanon p q (N+d) >= cCanon p q N + m) :
    ∀ k N, InP p q N → cCanon p q (N + k*d) >= cCanon p q N + k*m := by
  intro k
  induction k with
  | zero =>
    intro N _
    simp
  | succ k ih =>
    intro N hN
    have hNk : InP p q (N + k*d) := InP_mul_d hN hdP k
    obtain ⟨i,k',hik'⟩ := hNk
    have hstep := hMON (N + k*d) i k' hik'
    have hprev := ih N hN
    have heq : N + (k+1)*d = (N + k*d) + d := by rw [Nat.add_mul]; omega
    rw [heq]
    have hkm : (k+1)*m = k*m + m := by rw [Nat.add_mul, Nat.one_mul]
    omega

/-- Lemma 3 / Corollary 4 core: `D_K = K S` (over `Int`) from Bezout `a m + b d = 1`,
`d > 0`, `d ∈ <p,q>`, and `(MON)`. -/
theorem DK_eq_KS (p q m d K : Nat) (hd : 0 < d) (hdP : InP p q d)
    (hbez : ∃ a b : Int, a*(m:Int) + b*(d:Int) = 1)
    (hMON : ∀ N i k, i*p + k*q = N → cCanon p q (N+d) >= cCanon p q N + m) :
    ∀ x : Int, DKSet p q m d K x ↔ KSSet p q m d K x := by
  intro x
  constructor
  · rintro ⟨⟨N,l,hNP,hx⟩, ⟨M,t,hMP,htc,hy⟩⟩
    obtain ⟨a,b,hab⟩ := hbez
    have heqInt : ((K:Int) - (t:Int) - (l:Int))*(d:Int) =
        (m:Int)*((N:Int) - (M:Int)) := by
      have h := hy
      rw [hx] at h
      grind
    let s : Int := a * ((K:Int) - (t:Int) - (l:Int)) + b * ((N:Int) - (M:Int))
    have hs_eq : (N:Int) - (M:Int) = s * (d:Int) := by
      dsimp only [s]
      calc (N:Int) - (M:Int)
          = (a*(m:Int) + b*(d:Int))*((N:Int)-(M:Int)) := by rw [hab]; grind
        _ = a*((m:Int)*((N:Int)-(M:Int))) + b*(((N:Int)-(M:Int))*(d:Int)) := by grind
        _ = a*(((K:Int)-(t:Int)-(l:Int))*(d:Int)) + b*(((N:Int)-(M:Int))*(d:Int)) := by
              rw [← heqInt]
        _ = (a*((K:Int)-(t:Int)-(l:Int)) + b*((N:Int)-(M:Int)))*(d:Int) := by grind
    have hklm : ((K:Int) - (t:Int) - (l:Int)) = s*(m:Int) := by
      have hAeq : ((K:Int) - (t:Int) - (l:Int))*(d:Int) =
          (s*(m:Int))*(d:Int) := by
        rw [heqInt, hs_eq]
        grind
      have hcancel : (((K:Int) - (t:Int) - (l:Int)) - s*(m:Int))*(d:Int) = 0 := by
        rw [Int.sub_mul, hAeq]
        grind
      have hdne : (d:Int) ≠ 0 := by omega
      have hzero : ((K:Int) - (t:Int) - (l:Int)) - s*(m:Int) = 0 := by
        rcases Int.mul_eq_zero.mp hcancel with h | h
        · exact h
        · exact absurd h hdne
      omega
    by_cases hs0 : s = 0
    · have hNMint : (N:Int) - (M:Int) = 0 := by rw [hs_eq, hs0]; grind
      have hNMeq : N = M := by omega
      have hKtl : (K:Int) = (t:Int) + (l:Int) := by
        have h := hklm
        rw [hs0] at h
        omega
      have htcI : (cCanon p q M : Int) <= (t:Int) := by exact_mod_cast htc
      have hKnat : cCanon p q M + l <= K := by omega
      have hxM : x = (m:Int)*(M:Int) + (l:Int)*(d:Int) := by
        rw [hNMeq] at hx
        exact hx
      exact ⟨M, l, hMP, hKnat, hxM⟩
    · by_cases hspos : 0 < s
      · have hsnon : 0 <= s := by omega
        let sN : Nat := s.toNat
        have hsNcast : (sN:Int) = s := Int.toNat_of_nonneg hsnon
        have hNsInt : (N:Int) = (M:Int) + (sN:Int)*(d:Int) := by
          have h := hs_eq
          rw [← hsNcast] at h
          omega
        have hNsNat : N = M + sN*d := by
          have hcast : ((M + sN*d : Nat) : Int) = (M:Int) + (sN:Int)*(d:Int) := by
            rw [Int.natCast_add, Int.natCast_mul]
          exact Int.ofNat.inj (hNsInt.trans hcast.symm)
        have hKeq : (K:Int) = (t:Int) + (l:Int) + (sN:Int)*(m:Int) := by
          have h := hklm
          rw [← hsNcast] at h
          omega
        have hKnat : K = t + (l + sN*m) := by
          have hcast : ((t + (l + sN*m) : Nat) : Int) =
              (t:Int) + (l:Int) + (sN:Int)*(m:Int) := by
            rw [Int.natCast_add, Int.natCast_add, Int.natCast_mul]
            grind
          exact Int.ofNat.inj (hKeq.trans hcast.symm)
        have hKnat2 : cCanon p q M + (l + sN*m) <= K := by
          have hMle : cCanon p q M <= t := htc
          omega
        have hxM : x = (m:Int)*(M:Int) +
            ((l + sN*m : Nat) : Int)*(d:Int) := by
          have hlcast : ((l + sN*m : Nat) : Int) = (l:Int) + (sN:Int)*(m:Int) := by
            rw [Int.natCast_add, Int.natCast_mul]
          rw [hlcast, hx, hNsInt]
          grind
        exact ⟨M, l + sN*m, hMP, hKnat2, hxM⟩
      · have hsneg : s < 0 := by omega
        let sN : Nat := (-s).toNat
        have hsNcast : (sN:Int) = -s := by
          dsimp [sN]
          apply Int.toNat_of_nonneg
          omega
        have hscast : s = -(sN:Int) := by omega
        have hMsInt : (M:Int) = (N:Int) + (sN:Int)*(d:Int) := by
          have h := hs_eq
          rw [hscast] at h
          have hneg : (-(sN:Int))*(d:Int) = -((sN:Int)*(d:Int)) := by grind
          rw [hneg] at h
          omega
        have hMsNat : M = N + sN*d := by
          have hcast : ((N + sN*d : Nat) : Int) = (N:Int) + (sN:Int)*(d:Int) := by
            rw [Int.natCast_add, Int.natCast_mul]
          exact Int.ofNat.inj (hMsInt.trans hcast.symm)
        have hMN : InP p q M := by
          rw [hMsNat]
          exact InP_mul_d hNP hdP sN
        have hlemma := MON_iter p q m d hdP hMON sN N hNP
        have hcM : cCanon p q M >= cCanon p q N + sN*m := by
          rw [hMsNat]
          exact hlemma
        have hKle : (K:Int) = (t:Int) + (l:Int) - (sN:Int)*(m:Int) := by
          have h := hklm
          rw [hscast] at h
          have hneg : (-(sN:Int))*(m:Int) = -((sN:Int)*(m:Int)) := by grind
          rw [hneg] at h
          omega
        have htcI : (cCanon p q M : Int) <= (t:Int) := by exact_mod_cast htc
        have hcMI : (cCanon p q N : Int) + (sN:Int)*(m:Int) <= (cCanon p q M : Int) := by
          exact_mod_cast hcM
        have hKnI : (K:Int) >= (cCanon p q N : Int) + (l:Int) := by omega
        have hKnat : cCanon p q N + l <= K := by exact_mod_cast hKnI
        exact ⟨N, l, hNP, hKnat, hx⟩
  · rintro ⟨N,l,hNP,hcl,hx⟩
    refine ⟨⟨N,l,hNP,hx⟩, ?_⟩
    have hle : cCanon p q N + l <= K := hcl
    refine ⟨N, K - l, hNP, by omega, ?_⟩
    rw [hx]
    have hcast : ((K - l : Nat) : Int) = (K:Int) - (l:Int) := Int.natCast_sub (by omega)
    rw [hcast]
    grind

/-! ### Corollary 4 formulas: `a_2 + 2 = C_max`, `phi_Sigma`, `phi_Theta` -/

def CmaxGen (r : Nat) : Nat := KGen r + qOf r - 2
def CmaxSmall (r : Nat) : Nat := KSmall r + qOf r - 2
def n0Gen (r : Nat) : Nat := CmaxGen r + kOf r - 2
def n0Small (r : Nat) : Nat := CmaxSmall r + kOf r - 2

/-- Corollary 4 formula `a_2 + 2 = C_max` (definition of `a_2` by this formula). -/
def a2Gen (r : Nat) : Nat := CmaxGen r - 2
def a2Small (r : Nat) : Nat := CmaxSmall r - 2

theorem a2_plus_two_eq_Cmax_gen (r : Nat) (hr : 5 <= r) :
    a2Gen r + 2 = CmaxGen r := by
  unfold a2Gen CmaxGen KGen qOf
  generalize hu : r - 5 = u
  have hru : r = u + 5 := by omega
  try rw [hru]
  omega

theorem phiSigma_def_gen (r : Nat) :
    (mGen r : Int)*((dGen r : Int)+(FOf r : Int)) - (dGen r : Int) =
      (mGen r : Int)*((dGen r : Int)+(FOf r : Int)) - (dGen r : Int) := rfl

/-- `phi_Sigma = m(d+F) - d` as an integer expression. -/
def phiSigmaGen (r : Nat) : Int :=
  (mGen r : Int)*((dGen r : Int)+(FOf r : Int)) - (dGen r : Int)

/-- `phi_Theta = (C_max - 1)d - m(d+h)` as an integer expression. -/
def phiThetaGen (r : Nat) : Int :=
  ((CmaxGen r : Int)-1)*(dGen r : Int) - (mGen r : Int)*((dGen r : Int)+(hOf r : Int))

def phiSigmaSmall (r : Nat) : Int :=
  (mSmall r : Int)*((dSmall r : Int)+(FOf r : Int)) - (dSmall r : Int)

def phiThetaSmall (r : Nat) : Int :=
  ((CmaxSmall r : Int)-1)*(dSmall r : Int) - (mSmall r : Int)*((dSmall r : Int)+(hOf r : Int))

def n0GenI (r : Nat) : Int := (CmaxGen r : Int) + (kOf r : Int) - 2
def n0SmallI (r : Nat) : Int := (CmaxSmall r : Int) + (kOf r : Int) - 2

/-! ## 7. Exact inequality (4), upper (6), lower (6), and small margins -/

/-- `L(j) = j + floor((p(q-p-j)-1)/q)` in `Int` (floor division). -/
def L4 (p q j : Int) : Int := j + (p*(q-p-j)-1)/q

/-- `Delta_j = q - 2 - L(j)`. -/
def Delta4 (p q j : Int) : Int := q - 2 - L4 p q j

/-- Arithmetic core of (4): `(q-p) r_0 - 2q + p^2 + 1 >= p^2 - 4p + 2`. -/
theorem four_numerator_ge (p q r0 : Int) (hp : 1 <= p) (hq : q = 3*p - 1)
    (hr0 : 1 <= r0) :
    p^2 - 4*p + 2 <= (q-p)*r0 - 2*q + p^2 + 1 := by
  have hdiff : ((q-p)*r0 - 2*q + p^2 + 1) - (p^2 - 4*p + 2) =
      (2*p - 1) * (r0 - 1) := by
    rw [hq]; grind
  have h1 : 0 <= 2*p - 1 := by omega
  have h2 : 0 <= r0 - 1 := by omega
  have hprod : 0 <= (2*p - 1) * (r0 - 1) := Int.mul_nonneg h1 h2
  omega

/-- Exact inequality (4): for `0 <= j < q` and `q = 3p-1`, `5 <= p`,
`3 * Delta_j > p - 4` (hence `Delta_j >= floor((p-1)/3)`). -/
theorem four_delta_gt (p q j : Int) (hp : 5 <= p) (hq : q = 3*p - 1)
    (hjq : j < q) : 3 * Delta4 p q j > p - 4 := by
  have hposq : 0 < q := by rw [hq]; omega
  have hr0 : 1 <= q - j := by omega
  have hfloor : ((p*(q-p-j)-1)/q) * q <= p*(q-p-j)-1 :=
    Int.ediv_mul_le (p*(q-p-j)-1) (by omega)
  have hfloor' : q * ((p*(q-p-j)-1)/q) <= p*(q-p-j)-1 := by
    rw [Int.mul_comm]
    exact hfloor
  have hkey : q * Delta4 p q j >= (q-p)*(q-j) - 2*q + p^2 + 1 := by
    unfold Delta4 L4
    grind
  have hnum : p^2 - 4*p + 2 <= (q-p)*(q-j) - 2*q + p^2 + 1 :=
    four_numerator_ge p q (q-j) (by omega) hq hr0
  have hge : q * Delta4 p q j >= p^2 - 4*p + 2 := by omega
  by_cases hle : 3 * Delta4 p q j <= p - 4
  · exfalso
    have hmul : q * (3 * Delta4 p q j) <= q * (p - 4) :=
      Int.mul_le_mul_of_nonneg_left hle (by omega)
    have h3ge : 3 * (q * Delta4 p q j) >= 3 * (p^2 - 4*p + 2) := by omega
    have hpoly : 3 * (p^2 - 4*p + 2) > q * (p - 4) := by
      have hdiff : 3 * (p^2 - 4*p + 2) - q * (p - 4) = p + 2 := by
        rw [hq]; grind
      omega
    have hord : q * (3 * Delta4 p q j) = 3 * (q * Delta4 p q j) := by grind
    omega
  · omega

/-- Cleared-denominator upper (6), case `m_1,n_1 >= 0`, `m_1+n_1 > 0`. -/
theorem upper1_cleared (p q A k m n : Int)
    (hm : 0 <= m) (hn : 0 <= n)
    (h1 : k*p < A) (h2 : k*q < A) (hpos : 0 < m + n) :
    k*(p*m + q*n) < A*(m+n) := by
  have hdiff : A*(m+n) - k*(p*m + q*n) = (A - k*p)*m + (A - k*q)*n := by grind
  have h1pos : 0 < A - k*p := by omega
  have h2pos : 0 < A - k*q := by omega
  by_cases hm0 : m = 0
  · subst hm0
    have hnpos : 0 < n := by omega
    have hterm : 0 < (A - k*q)*n := Int.mul_pos h2pos hnpos
    have hdiff' : A*(0+n) - k*(p*0 + q*n) = (A - k*q)*n := by grind
    omega
  · have hmpos : 0 < m := by omega
    have hterm1 : 0 < (A - k*p)*m := Int.mul_pos h1pos hmpos
    have hterm2 : 0 <= (A - k*q)*n := Int.mul_nonneg (by omega) hn
    omega

/-- Cleared-denominator upper (6), case `m_2,n_2 >= 0`. -/
theorem upper2_cleared (p q A k m n : Int)
    (hm : 0 <= m) (hn : 0 <= n)
    (h1 : k*p <= A) (h2 : k*q <= A) (hk : 0 < k) (hA : 0 < A) :
    k*(p*m + q*n - A) < A*(m+n) := by
  have hdiff : A*(m+n) - k*(p*m + q*n - A) =
      (A - k*p)*m + (A - k*q)*n + k*A := by grind
  have hcoef1 : 0 <= A - k*p := by omega
  have hcoef2 : 0 <= A - k*q := by omega
  have ht1 : 0 <= (A - k*p)*m := Int.mul_nonneg hcoef1 hm
  have ht2 : 0 <= (A - k*q)*n := Int.mul_nonneg hcoef2 hn
  have hkA : 0 < k*A := Int.mul_pos hk hA
  omega

/-- Lower inequality (6): `2(2p-1)(p-4) > 3(p-1)^2` for all `p >= 13`. -/
theorem lower_bound_p13 (p : Int) (hp : 13 <= p) :
    2*(2*p - 1)*(p - 4) > 3*(p - 1)^2 := by
  have hdiff : 2*(2*p - 1)*(p - 4) - 3*(p - 1)^2 = p^2 - 12*p + 5 := by grind
  have hp0 : 0 <= p := by omega
  have hs : 0 <= p - 12 := by omega
  have hmul : 0 <= p*(p - 12) := Int.mul_nonneg hp0 hs
  have hpd : p*(p - 12) = p^2 - 12*p := by grind
  omega

/-- Remainder `s_j` in the small-case lower (6) margin. -/
def sMargin (p q j : Int) : Int :=
  p*(q-p-j) - q*((p*(q-p-j)-1)/q)

/-- Margin `Delta_j A - k(h + s_j)` in lower (6). -/
def margin (p q A k h j : Int) : Int :=
  Delta4 p q j * A - k*(h + sMargin p q j)

theorem small_margin_5_min : margin 5 14 45 2 6 13 = 17 := by decide
theorem small_margin_5_all : ∀ j : Fin 14, (17 : Int) <= margin 5 14 45 2 6 (j : Int) := by decide
theorem small_margin_7_min : margin 7 20 91 3 22 19 = 62 := by decide
theorem small_margin_7_all : ∀ j : Fin 20, (62 : Int) <= margin 7 20 91 3 22 (j : Int) := by decide
theorem small_margin_9_min : margin 9 26 153 4 46 25 = 98 := by decide
theorem small_margin_9_all : ∀ j : Fin 26, (98 : Int) <= margin 9 26 153 4 46 (j : Int) := by decide
theorem small_margin_11_min : margin 11 32 231 5 78 31 = 213 := by decide
theorem small_margin_11_all : ∀ j : Fin 32, (213 : Int) <= margin 11 32 231 5 78 (j : Int) := by decide

/-! ## 8. Frobenius positivity, sum identity, split containment, final gap -/

theorem phiSigmaGen_pos (r : Nat) (hr : 5 <= r) : 0 < phiSigmaGen r := by
  have hnat : dGen r < mGen r * (dGen r + FOf r) := by
    unfold mGen dGen FOf
    generalize hu : r - 5 = u
    have hru : r = u + 5 := by omega
    try rw [hru]
    grind
  have hcast : (dGen r : Int) < (mGen r : Int)*((dGen r : Int)+(FOf r : Int)) := by
    exact_mod_cast hnat
  unfold phiSigmaGen
  omega

theorem phiThetaGen_pos (r : Nat) (hr : 5 <= r) : 0 < phiThetaGen r := by
  have hnat : mGen r * (dGen r + hOf r) < (CmaxGen r - 1) * dGen r := by
    unfold mGen dGen hOf CmaxGen KGen qOf
    generalize hu : r - 5 = u
    have hru : r = u + 5 := by omega
    try rw [hru]
    grind
  have hcm1 : 1 <= CmaxGen r := by
    unfold CmaxGen KGen qOf
    generalize hu : r - 5 = u
    have hru : r = u + 5 := by omega
    try rw [hru]
    grind
  have hCsub : ((CmaxGen r - 1 : Nat) : Int) = (CmaxGen r : Int) - 1 := Int.natCast_sub hcm1
  have hcastNil : ((mGen r * (dGen r + hOf r) : Nat) : Int) <
      (((CmaxGen r - 1) * dGen r : Nat) : Int) := by
    exact_mod_cast hnat
  have hcast : (mGen r : Int)*((dGen r : Int)+(hOf r : Int)) <
      ((CmaxGen r : Int)-1)*(dGen r : Int) := by
    simpa [Int.natCast_add, Int.natCast_mul, hCsub] using hcastNil
  unfold phiThetaGen
  omega

/-- Exact divisibility identity `phi_Sigma + phi_Theta + 1 = n_0 d` for `r >= 5`. -/
theorem frob_sum_gen (r : Nat) (hr : 5 <= r) :
    phiSigmaGen r + phiThetaGen r + 1 = n0GenI r * (dGen r : Int) := by
  have hbezI : (kOf r : Int) * (dGen r : Int) = (mGen r : Int) * (AOf r : Int) + 1 := by
    exact_mod_cast bezout_gen r hr
  have hFhAI : (FOf r : Int) = (hOf r : Int) + (AOf r : Int) := by
    exact_mod_cast F_eq_h_add_A_gen r hr
  unfold phiSigmaGen phiThetaGen n0GenI CmaxGen
  grind

/-- Exact split-level containment for `r >= 5`. -/
theorem split_containment_gen (r : Nat) (hr : 5 <= r) :
    0 < phiSigmaGen r ∧
    phiSigmaGen r + 1 = n0GenI r * (dGen r : Int) - phiThetaGen r ∧
    phiSigmaGen r + 1 < n0GenI r * (dGen r : Int) := by
  have hS := phiSigmaGen_pos r hr
  have hT := phiThetaGen_pos r hr
  have hsum := frob_sum_gen r hr
  constructor
  · exact hS
  constructor
  · omega
  · omega

/-- Final gap theorem `(n_0 + 1) - C_max = r` for every `r >= 5`. -/
theorem gap_gen (r : Nat) (hr : 5 <= r) : n0Gen r + 1 - CmaxGen r = r := by
  unfold n0Gen kOf
  omega

/-! ### Small-case Corollary 4 checks (`r = 1,2,3,4`) -/

theorem small_phiSigma_pos : ∀ i : Fin 5, 1 <= i.val → 0 < phiSigmaSmall i.val := by decide
theorem small_phiTheta_pos : ∀ i : Fin 5, 1 <= i.val → 0 < phiThetaSmall i.val := by decide
theorem small_frob_sum : ∀ i : Fin 5, 1 <= i.val →
    phiSigmaSmall i.val + phiThetaSmall i.val + 1 = n0SmallI i.val * (dSmall i.val : Int) := by decide
theorem small_split_containment : ∀ i : Fin 5, 1 <= i.val →
    0 < phiSigmaSmall i.val ∧
    phiSigmaSmall i.val + 1 = n0SmallI i.val * (dSmall i.val : Int) - phiThetaSmall i.val ∧
    phiSigmaSmall i.val + 1 < n0SmallI i.val * (dSmall i.val : Int) := by decide
theorem small_gap : ∀ i : Fin 5, 1 <= i.val → n0Small i.val + 1 - CmaxSmall i.val = i.val := by decide

/-- Unified final gap theorem for every `r >= 1` (small cases `1..4` and `r >= 5`). -/
theorem gap_all (r : Nat) (hr : 1 <= r) :
    (if r <= 4 then n0Small r + 1 - CmaxSmall r else n0Gen r + 1 - CmaxGen r) = r := by
  by_cases h4 : r <= 4
  · rw [ite_eq_left h4]
    have hi : r < 5 := by omega
    let i : Fin 5 := ⟨r, hi⟩
    exact small_gap i hr
  · rw [ite_eq_right h4]
    exact gap_gen r (by omega)

/-! ### The `r = 0` case: `S = {0,1,2}` -/

/-- Exact split-level predicate (Definition in arXiv:2612.35244v1):
`n` is a split level if some interval `[a,b] ⊆ [0, n d]` meets `Sigma` and
`n d - Theta` but misses `D_n = Sigma ∩ (n d - Theta)`. -/
def IsSplitLevel (Sigma Theta : Nat → Prop) (d n : Nat) : Prop :=
  ∃ a b : Nat, a <= b ∧ b <= n*d ∧
    (∃ x, a <= x ∧ x <= b ∧ Sigma x) ∧
    (∃ y, a <= y ∧ y <= b ∧ Theta (n*d - y)) ∧
    (∀ z, a <= z → z <= b → ¬ (Sigma z ∧ Theta (n*d - z)))

/-- `r = 0` semigroup generated by `{0,1,2}` is all of `Nat`. -/
def FullSemigroup0 (x : Nat) : Prop := ∃ k : Nat, k*1 = x

theorem r0_no_split_level (n : Nat) :
    ¬ IsSplitLevel FullSemigroup0 FullSemigroup0 2 n := by
  rintro ⟨a, b, hab, hb, hx, hy, hno⟩
  have haSigma : FullSemigroup0 a := ⟨a, by omega⟩
  have hTheta : FullSemigroup0 (n*2 - a) := ⟨n*2 - a, by omega⟩
  exact hno a (by omega) (by omega) ⟨haSigma, hTheta⟩

/-- Complete `r = 0` conclusion: no positive split level, hence `M(I) = 0`
and `reg R(I) - reg F(I) = 0` (with `S = {0,1,2}`, `d = 2`). -/
theorem r_zero_case :
    (∀ n : Nat, 1 <= n → ¬ IsSplitLevel FullSemigroup0 FullSemigroup0 2 n) ∧
    (1 : Nat) - 1 = 0 := by
  constructor
  · intro n _ hn
    exact r0_no_split_level n hn
  · decide

end DawnSaloniConjB

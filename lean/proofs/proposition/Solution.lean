import Target

private theorem remainder_bounds {x : ℝ} (hx : 2 ≤ x) :
    x + 1 / (3 * x) ≤ (x + 1) * (x ^ 2 - 1) /
      (x ^ 2 + x - Real.sqrt (2 * x + 2)) := by
  let s := Real.sqrt (2 * x + 2)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = 2 * x + 2 := Real.sq_sqrt (by linarith)
  have hs : 2 ≤ s := by nlinarith
  have hsx : s ≤ x + 1 := by
    nlinarith [sq_nonneg (x - 2), mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ x + 2 by linarith)]
  let den := x ^ 2 + x - s
  have hd : 0 < den := by dsimp [den]; nlinarith
  have he : (x + 1) * (x ^ 2 - 1) - x * den = x * s - (x + 1) := by
    dsimp [den]
    ring
  have hr : x - 1 ≤ (x + 1) * (x ^ 2 - 1) - x * den := by
    rw [he]
    nlinarith [mul_nonneg (show 0 ≤ x by linarith) (sub_nonneg.mpr hs)]
  have hd' : den ≤ 3 * x * (x - 1) := by
    dsimp [den]
    nlinarith [mul_nonneg (show 0 ≤ x by linarith) (sub_nonneg.mpr hx)]
  apply (le_div_iff₀ hd).mpr
  rw [add_mul]
  have hr' : 1 / (3 * x) * den ≤ x - 1 := by
    rw [one_div, inv_mul_eq_div]
    exact (div_le_iff₀ (by linarith : 0 < 3 * x)).mpr (by simpa [mul_comm] using hd')
  linarith

private theorem remainder_upper {x : ℝ} (hx : 3 ≤ x) :
    (x + 1) * (x ^ 2 - 1) / (x ^ 2 + x - Real.sqrt (2 * x + 2)) < x + 1 / 2 := by
  let s := Real.sqrt (2 * x + 2)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = 2 * x + 2 := Real.sq_sqrt (by linarith)
  have hsx : s ≤ x + 1 := by nlinarith [sq_nonneg (x - 1)]
  have hd : 0 < x ^ 2 + x - s := by nlinarith
  have hsq : ((x + 1) * (x + 2)) ^ 2 - ((2 * x + 1) * s) ^ 2 =
      (x + 1) * (x ^ 2 * (x - 3) + 2) := by
    simp only [mul_pow, hs2]
    ring
  have hp : 0 < (x + 1) * (x ^ 2 * (x - 3) + 2) := by
    exact mul_pos (by linarith) (by nlinarith [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hx)])
  have hlt : (2 * x + 1) * s < (x + 1) * (x + 2) := by
    have h1 : 0 ≤ (2 * x + 1) * s := mul_nonneg (by linarith) hs0
    have h2 : 0 ≤ (x + 1) * (x + 2) := by positivity
    nlinarith
  apply (div_lt_iff₀ hd).mpr
  nlinarith only [hlt]


private theorem cost_at_top {n : ℕ} (hn : 5 ≤ n) :
    printedCost37327 n (n - 2) = n ^ 2 + 2 := by
  let k := n - 2
  have hk : 3 ≤ k := by dsimp [k]; omega
  have hnk : n - k = 2 := by dsimp [k]; omega
  have hn' : n = k + 2 := by dsimp [k]; omega
  have hkr : 3 ≤ (k : ℝ) := by exact_mod_cast hk
  have hlo := remainder_bounds (show 2 ≤ (k : ℝ) by linarith)
  have hup := remainder_upper hkr
  have hp : 0 < 1 / (3 * (k : ℝ)) := by positivity
  have hfloor : ⌊stripRatio37327 k * (2 : ℝ)⌋₊ = 2 * k := by
    have hnon : 0 ≤ stripRatio37327 k * (2 : ℝ) := by
      unfold stripRatio37327
      linarith
    apply (Nat.floor_eq_iff hnon).mpr
    simp only [Nat.cast_mul, Nat.cast_ofNat]
    unfold stripRatio37327
    constructor <;> linarith
  change printedCost37327 n k = _
  rw [printedCost37327, hnk, Nat.cast_ofNat, hfloor, hn']
  ring

private theorem cost_lower {n k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) :
    n ^ 2 + 2 ≤ printedCost37327 n k := by
  let l := n - k
  have hsum : l + k = n := Nat.sub_add_cancel hkn
  have hkr : 2 ≤ (k : ℝ) := by exact_mod_cast hk
  have hr : (k : ℝ) ≤ stripRatio37327 k := by
    have h := remainder_bounds hkr
    have hp : (0 : ℝ) ≤ 1 / (3 * (k : ℝ)) := by positivity
    unfold stripRatio37327
    linarith
  have hfloor : k * l ≤ ⌊stripRatio37327 k * l⌋₊ := by
    apply Nat.le_floor
    push_cast
    exact mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg l)
  change n ^ 2 + 2 ≤ l ^ 2 + k ^ 2 + 2 * (⌊stripRatio37327 k * l⌋₊ + 1)
  have he : n ^ 2 = l ^ 2 + k ^ 2 + 2 * (k * l) := by rw [← hsum]; ring
  omega

private theorem optimized_eq {n : ℕ} (hn : 5 ≤ n) :
    optimizedCost37327 n = n ^ 2 + 2 := by
  let costs := {u : ℕ | ∃ k : ℕ, 2 ≤ k ∧ k ≤ n - 2 ∧ printedCost37327 n k = u}
  have hc : costs.Nonempty := ⟨printedCost37327 n (n - 2), n - 2, by omega, le_rfl, rfl⟩
  have hmin : optimizedCost37327 n ∈ costs := Nat.sInf_mem hc
  obtain ⟨k, hk, hkn, he⟩ := hmin
  apply le_antisymm
  · rw [← cost_at_top hn]
    exact Nat.sInf_le (s := costs) ⟨n - 2, by omega, le_rfl, rfl⟩
  · rw [← he]
    exact cost_lower hk (by omega)

open Filter Topology in
private theorem excess_limit_zero :
    Tendsto (fun n : ℕ => Real.log ((optimizedCost37327 n : ℝ) - (n : ℝ)^2) / Real.log n)
      atTop (𝓝 0) := by
  have he : (fun n : ℕ => Real.log ((optimizedCost37327 n : ℝ) - (n : ℝ)^2) / Real.log n)
      =ᶠ[atTop] fun n : ℕ => Real.log 2 / Real.log n := by
    filter_upwards [eventually_ge_atTop 5] with n hn
    rw [optimized_eq hn]
    push_cast
    rw [add_sub_cancel_left]
  have hl : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  exact ((tendsto_const_nhds.div_atTop hl).congr' he.symm)

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  have hh : (0 : ℝ) = 3 / 4 := tendsto_nhds_unique excess_limit_zero h
  norm_num at hh

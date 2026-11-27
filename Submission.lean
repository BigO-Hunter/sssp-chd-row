import Frontier.CostModel
import Frontier.GateC
import Frontier.CHD.Final
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
Trusted target for the Big O Speedrun directed shortest paths race,
https://bigospeedrun.com/directed-sssp.

The computation model (`Frontier.Graph`, `Frontier.RAM.Program`, `Program.run`,
`State.Solves`, `State.cost`: a deep-embedded word RAM with comparison-addition
reals) is vendored in this repository under `Frontier/`, byte-for-byte from
https://github.com/BigO-Hunter/c-hd-proof (mirror of bigospeedrun/c-hd-proof,
a fork of spicylemonade/c-hd-proof), directory formal/lean, at commit
98c53accb47a505482a1781597ae14bf67e81cec. This file adds the race statement only and assumes no
estimate or proof of any bound.

A row says: "on graphs with at most D(n) edges, the time is O(T(n))", with
D(n) = n^a · ⌊⌊log₂ n⌋^b⌋ and T(n) = n^a' · (log n)^b' · (log log n)^c'. The
controller substitutes five exact rationals a, b, a', b', c'.
-/

namespace BigOSpeedrun.DirectedSSSP

open Frontier Frontier.RAM

/-- The edge cap `D(n) = n^a · ⌊⌊log₂ n⌋^b⌋`, with both floors exact
(`Nat.log 2 n` is `⌊log₂ n⌋`). At `a = 1`, `b = 3/4` this is the C-HD threshold. -/
noncomputable def Cap (a b : ℚ) (n : ℕ) : ℝ :=
  (n : ℝ) ^ (a : ℝ) * (⌊((Nat.log 2 n : ℕ) : ℝ) ^ (b : ℝ)⌋₊ : ℝ)

/-- A graph with `n` vertices and `m` edges is in the race's density range. -/
def Sparse (a b : ℚ) (n m : ℕ) : Prop := (m : ℝ) ≤ Cap a b n

/-- The time function `T(n) = n^a · (log n)^b · (log log n)^c` (natural logarithms). -/
noncomputable def Time (a b c : ℚ) (n : ℕ) : ℝ :=
  (n : ℝ) ^ (a : ℝ) * Real.log n ^ (b : ℝ) * Real.log (Real.log n) ^ (c : ℝ)

/-- One run of `P` on `(G, s)` terminates with the exact distances and costs at most `budget`. -/
def CorrectWithin (P : Program) (G : Graph) (s : Fin G.n) (budget : ℝ) : Prop :=
  ∃ fuel r, P.run fuel G s = some r ∧ r.Solves G s ∧ (r.cost : ℝ) ≤ budget

/-- One uniform program, exact on every graph and source. On every graph with at
least `N` vertices and at most `D(n)` edges it runs within `C · T(n)`; on every
graph it runs within `C · (n+1) · (m+1)` (a polynomial fallback, as Bellman-Ford).
`P.Exact` follows from the fallback clause; it stays for readability. -/
def Bound (a b a' b' c' : ℚ) : Prop :=
  ∃ P : Program, P.Exact ∧ ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 16 ≤ N ∧
    (∀ (G : Graph) (s : Fin G.n), N ≤ G.n → Sparse a b G.n G.m →
      CorrectWithin P G s (C * Time a' b' c' G.n)) ∧
    (∀ (G : Graph) (s : Fin G.n),
      CorrectWithin P G s (C * ((G.n : ℝ) + 1) * ((G.m : ℝ) + 1)))

end BigOSpeedrun.DirectedSSSP

/-! ## The row `D = n, T = n·(log n)^(2/3)` from `Frontier.CHD.Final.chd_exact_within`

The verified theorem bounds the one uniform program by `K · Tdisp F n m` with
`Tdisp = Tchd` on `m ≤ n·F n`. At the denser cap `m ≤ n` every `Tchd` term is
`≤ c·n·(ln n)^(2/3)`, so the same witness proves this section's row. -/

namespace Bridge
open Frontier Frontier.RAM Frontier.GateCCalc Frontier.GateCTarget

/-- `ln n ≥ 8` for `n ≥ 65536` (since `ln 2 > 1/2`). -/
private lemma log_ge_eight {n : ℕ} (hn : 65536 ≤ n) : (8:ℝ) ≤ Real.log n := by
  have h1 : ((65536:ℕ):ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
  have h2 : Real.log ((65536:ℕ):ℝ) ≤ Real.log ((n:ℝ)) :=
    Real.log_le_log (by norm_num : (0:ℝ) < 65536) h1
  have h3 : Real.log ((65536:ℕ):ℝ) = 16 * Real.log 2 := by
    have h65536 : (65536 : ℕ) = 2 ^ 16 := by norm_num
    rw [h65536, Nat.cast_pow]
    exact Real.log_pow (2:ℝ) 16
  have hgt : (1:ℝ) / 2 < Real.log 2 := by
    have h9 := Real.log_two_gt_d9
    linarith
  rw [h3] at h2
  linarith

/-- `1 ≤ F n` whenever `2 ≤ n`. -/
private lemma F_ge_one {n : ℕ} (hn : 2 ≤ n) : 1 ≤ GateCCalc.F n := by
  have hL : 1 ≤ Nat.log 2 n :=
    Nat.le_log_of_pow_le (by norm_num : (1:ℕ) < 2) (show (2:ℕ)^1 ≤ n by simpa using hn)
  have h3 : 1 ≤ (Nat.log 2 n)^3 := Nat.one_le_pow _ _ hL
  have h2 : (0:ℕ) < Nat.sqrt ((Nat.log 2 n)^3) := Nat.sqrt_pos.mpr (by omega)
  have hF : (0:ℕ) < GateCCalc.F n := by
    unfold GateCCalc.F
    exact Nat.sqrt_pos.mpr h2
  omega

/-- The board cap at `b = 0` is exactly `n`, and it implies the dispatch branch. -/
private lemma sparse0_le_dispatch {n m : ℕ} (hn : 2 ≤ n)
    (h : BigOSpeedrun.DirectedSSSP.Sparse ((1:ℚ)/1) ((0:ℚ)/1) n m) :
    m ≤ n ∧ m ≤ n * GateCCalc.F n := by
  have h' : (m:ℝ) ≤ (n:ℝ) * (⌊((Nat.log 2 n : ℕ):ℝ)^((0:ℝ))⌋₊ : ℝ) := by
    unfold BigOSpeedrun.DirectedSSSP.Sparse BigOSpeedrun.DirectedSSSP.Cap at h
    simpa using h
  have hfloor : (⌊((Nat.log 2 n : ℕ):ℝ)^((0:ℝ))⌋₊ : ℝ) = 1 := by
    simp [Real.rpow_zero]
  rw [hfloor, mul_one] at h'
  have h1 : (m:ℝ) ≤ (n:ℝ) := h'
  have h2 : m ≤ n := Nat.cast_le.mp h1
  have hF : 1 ≤ GateCCalc.F n := F_ge_one hn
  exact ⟨h2, by nlinarith [h2, hF]⟩

/-- At the cap `m ≤ n` (and `n ≥ 65536`), `Tchd n m ≤ 8·n·(ln n)^(2/3)`. -/
private lemma tchd_dense_le {n m : ℕ} (hn : 65536 ≤ n) (hm : m ≤ n) :
    GateCCalc.Tchd n m ≤ 8 * (n:ℝ) * (Real.log n) ^ ((2:ℝ)/3) := by
  have hnR : (0:ℝ) < (n:ℝ) := by positivity
  have hx0 : (0:ℝ) ≤ (n:ℝ) := hnR.le
  have h2R : (2:ℝ) ≤ (n:ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
  have hLn : (1:ℝ) < Real.log n := by
    have h8 := log_ge_eight hn
    linarith
  have hlogn0 : (0:ℝ) ≤ Real.log n := by linarith
  have hone : (1:ℝ) ≤ Real.log n ^ ((2:ℝ)/3) :=
    Real.one_le_rpow (by linarith) (by norm_num)
  have hLn23 : (0:ℝ) ≤ Real.log n ^ ((2:ℝ)/3) := Real.rpow_nonneg hlogn0 _
  have hlognn2 : (0:ℝ) ≤ Real.log ((n:ℝ)+2) := Real.log_nonneg (by linarith)
  have hln2 : Real.log ((n:ℝ)+2) ≤ 2 * Real.log n := by
    have hle : (n:ℝ) + 2 ≤ (n:ℝ) ^ 2 := by nlinarith [h2R]
    have h1 : Real.log ((n:ℝ)+2) ≤ Real.log ((n:ℝ) ^ 2) :=
      Real.log_le_log (by nlinarith : (0:ℝ) < (n:ℝ)+2) hle
    rw [Real.log_pow (n:ℝ) 2] at h1
    push_cast at h1
    linarith
  have hmR : (m:ℝ) ≤ (n:ℝ) := by exact_mod_cast hm
  have hm0 : (0:ℝ) ≤ (m:ℝ) := Nat.cast_nonneg m
  have t1 : (n:ℝ) ≤ (n:ℝ) * Real.log n ^ ((2:ℝ)/3) := by nlinarith [hone, hx0]
  have t2 : (m:ℝ) ≤ (n:ℝ) * Real.log n ^ ((2:ℝ)/3) := by nlinarith [hone, hmR, hx0]
  have t3 : (m:ℝ) * Real.log ((m:ℝ)/((n:ℝ)+1) + 2)
      ≤ 4 * ((n:ℝ) * Real.log n ^ ((2:ℝ)/3)) := by
    have hden : (0:ℝ) < (n:ℝ)+1 := by positivity
    have hm0 : (0:ℝ) ≤ (m:ℝ) := Nat.cast_nonneg m
    have hdiv : (m:ℝ)/((n:ℝ)+1) ≤ 1 := by
      rw [div_le_iff₀ hden]
      nlinarith
    have hdiv0 : (0:ℝ) ≤ (m:ℝ)/((n:ℝ)+1) := div_nonneg hm0 hden.le
    have harg : ((m:ℝ)/((n:ℝ)+1) + 2) ≤ 3 := by linarith
    have hlog : Real.log ((m:ℝ)/((n:ℝ)+1) + 2) ≤ 3 :=
      (Real.log_le_self (by linarith : (0:ℝ) ≤ (m:ℝ)/((n:ℝ)+1) + 2)).trans harg
    have hmul : (m:ℝ) * Real.log ((m:ℝ)/((n:ℝ)+1) + 2) ≤ (m:ℝ) * 3 :=
      mul_le_mul_of_nonneg_left hlog hm0
    nlinarith [hmul, hone, hmR, hx0]
  have t4 : (m:ℝ) ^ ((1:ℝ)/3) * ((n:ℝ) * Real.log ((n:ℝ)+2)) ^ ((2:ℝ)/3)
      ≤ 2 * ((n:ℝ) * Real.log n ^ ((2:ℝ)/3)) := by
    have hm13 : (m:ℝ) ^ ((1:ℝ)/3) ≤ (n:ℝ) ^ ((1:ℝ)/3) :=
      Real.rpow_le_rpow hm0 hmR (by norm_num)
    have hsplit : ((n:ℝ) * Real.log ((n:ℝ)+2)) ^ ((2:ℝ)/3)
        = (n:ℝ) ^ ((2:ℝ)/3) * (Real.log ((n:ℝ)+2)) ^ ((2:ℝ)/3) :=
      Real.mul_rpow hx0 hlognn2
    have hlogb : (Real.log ((n:ℝ)+2)) ^ ((2:ℝ)/3) ≤ (2 * Real.log n) ^ ((2:ℝ)/3) :=
      Real.rpow_le_rpow hlognn2 hln2 (by norm_num)
    have hsplit2 : (2 * Real.log n) ^ ((2:ℝ)/3)
        = (2:ℝ) ^ ((2:ℝ)/3) * (Real.log n) ^ ((2:ℝ)/3) :=
      Real.mul_rpow (by norm_num) hlogn0
    have h223 : (2:ℝ) ^ ((2:ℝ)/3) ≤ 2 :=
      Real.rpow_le_self_of_one_le (by norm_num) (by norm_num)
    have hp : (n:ℝ) ^ ((1:ℝ)/3) * (n:ℝ) ^ ((2:ℝ)/3) = (n:ℝ) := by
      have hr := Real.rpow_add hnR ((1:ℝ)/3) ((2:ℝ)/3)
      rw [show ((1:ℝ)/3 + (2:ℝ)/3) = 1 by norm_num, Real.rpow_one] at hr
      exact hr.symm
    have hb23 : (0:ℝ) ≤ (n:ℝ) ^ ((2:ℝ)/3) := Real.rpow_nonneg hx0 _
    have hn23 : (n:ℝ) ^ ((2:ℝ)/3) ≤ (n:ℝ) := by
      have h113 : (1:ℝ) ≤ (n:ℝ) ^ ((1:ℝ)/3) := Real.one_le_rpow (by nlinarith) (by norm_num)
      nlinarith [h113, hb23, hp]
    have hsecond : ((n:ℝ) * Real.log ((n:ℝ)+2)) ^ ((2:ℝ)/3)
        ≤ (n:ℝ) ^ ((2:ℝ)/3) * ((2:ℝ) ^ ((2:ℝ)/3) * (Real.log n) ^ ((2:ℝ)/3)) := by
      rw [hsplit]
      exact mul_le_mul_of_nonneg_left (hlogb.trans_eq hsplit2) hb23
    calc (m:ℝ) ^ ((1:ℝ)/3) * ((n:ℝ) * Real.log ((n:ℝ)+2)) ^ ((2:ℝ)/3)
        ≤ (n:ℝ) ^ ((1:ℝ)/3) * ((n:ℝ) * Real.log ((n:ℝ)+2)) ^ ((2:ℝ)/3) :=
          mul_le_mul_of_nonneg_right hm13 (Real.rpow_nonneg (mul_nonneg hx0 hlognn2) _)
      _ ≤ (n:ℝ) ^ ((1:ℝ)/3)
          * ((n:ℝ) ^ ((2:ℝ)/3) * ((2:ℝ) ^ ((2:ℝ)/3) * (Real.log n) ^ ((2:ℝ)/3))) :=
          mul_le_mul_of_nonneg_left hsecond (Real.rpow_nonneg hx0 _)
      _ = ((n:ℝ) ^ ((1:ℝ)/3) * (n:ℝ) ^ ((2:ℝ)/3))
          * ((2:ℝ) ^ ((2:ℝ)/3) * (Real.log n) ^ ((2:ℝ)/3)) := by ring
      _ = (n:ℝ) * ((2:ℝ) ^ ((2:ℝ)/3) * (Real.log n) ^ ((2:ℝ)/3)) := by rw [hp]
      _ ≤ (n:ℝ) * (2 * Real.log n ^ ((2:ℝ)/3)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h223 hLn23) hnR.le
      _ = 2 * ((n:ℝ) * Real.log n ^ ((2:ℝ)/3)) := by ring
  have hLnL : (0:ℝ) ≤ (n:ℝ) * Real.log n ^ ((2:ℝ)/3) := mul_nonneg hx0 hLn23
  unfold GateCCalc.Tchd
  linarith [t1, t2, t3, t4, hLnL]

/-- For every `n m`, `Tdisp F n m ≤ 8·(n+1)·(m+1)` (the polynomial fallback bound). -/
private lemma tdisp_fallback_le (n m : ℕ) :
    GateCTarget.Tdisp GateCCalc.F n m ≤ 8 * ((n:ℝ)+1) * ((m:ℝ)+1) := by
  unfold GateCTarget.Tdisp
  split
  · rename_i hbr
    rcases Nat.eq_zero_or_pos n with h0 | hnposN
    · subst h0
      have hm0 : m = 0 := by omega
      subst hm0
      unfold GateCCalc.Tchd
      have e1 : ((0:ℕ):ℝ) ^ ((1:ℝ)/3) = 0 := by
        rw [Nat.cast_zero, Real.zero_rpow (by norm_num : ((1:ℝ)/3) ≠ 0)]
      rw [e1]
      norm_num
    · -- F n ≤ n
      have hB : Nat.sqrt (n^3) ≤ n^2 := by
        rcases Nat.eq_zero_or_pos n with h0 | h1
        · subst h0; norm_num
        · have h34 : n^3 ≤ n^4 := Nat.pow_le_pow_right h1 (by norm_num)
          have hlt : Nat.sqrt (n^3) < n^2 + 1 := (Nat.sqrt_lt').2 (by
            have hexp : (n^2+1)^2 = n^4 + 2*n^2 + 1 := by ring
            rw [hexp]; omega)
          omega
      have hFn : GateCCalc.F n ≤ n := by
        have hL : Nat.log 2 n ≤ n := Nat.log_le_self 2 n
        have h1 : (Nat.log 2 n)^3 ≤ n^3 := Nat.pow_le_pow_left hL 3
        have h2 : Nat.sqrt ((Nat.log 2 n)^3) ≤ Nat.sqrt (n^3) := Nat.sqrt_le_sqrt h1
        have h3 : Nat.sqrt (Nat.sqrt ((Nat.log 2 n)^3)) ≤ Nat.sqrt (Nat.sqrt (n^3)) :=
          Nat.sqrt_le_sqrt h2
        have h4 : Nat.sqrt (Nat.sqrt (n^3)) ≤ Nat.sqrt (n^2) := Nat.sqrt_le_sqrt hB
        have h5 : Nat.sqrt (n^2) = n := Nat.sqrt_eq' n
        unfold GateCCalc.F
        omega
      have hnpos : (0:ℝ) < (n:ℝ) := by positivity
      have hn1R : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast hnposN
      have hx0 : (0:ℝ) ≤ (n:ℝ) := hnpos.le
      have hy0 : (0:ℝ) ≤ (m:ℝ) := Nat.cast_nonneg m
      have hnm : (0:ℝ) ≤ (n:ℝ)*(m:ℝ) := by positivity
      have hFnR : ((GateCCalc.F n : ℕ):ℝ) ≤ (n:ℝ) := by exact_mod_cast hFn
      have hmR : (m:ℝ) ≤ (n:ℝ) * ((GateCCalc.F n : ℕ):ℝ) := by exact_mod_cast hbr
      have hmnn : (m:ℝ) ≤ (n:ℝ) * (n:ℝ) := by nlinarith [hmR, hFnR, hx0]
      -- tight term bounds
      have hT3 : (m:ℝ) * Real.log ((m:ℝ)/((n:ℝ)+1) + 2)
          ≤ (n:ℝ)*(m:ℝ) + 2*(m:ℝ) := by
        have hden : (0:ℝ) < (n:ℝ)+1 := by positivity
        have hdiv : (m:ℝ)/((n:ℝ)+1) ≤ (n:ℝ) := by
          rw [div_le_iff₀ hden]
          nlinarith [hmnn]
        have harg : (0:ℝ) < (m:ℝ)/((n:ℝ)+1) + 2 := by
          have hd := div_nonneg hy0 hden.le
          linarith
        have hlog1 : Real.log ((m:ℝ)/((n:ℝ)+1) + 2) ≤ Real.log ((n:ℝ)+2) :=
          Real.log_le_log harg (by linarith)
        have hlog2 : Real.log ((n:ℝ)+2) ≤ (n:ℝ)+2 := Real.log_le_self (by positivity)
        have hmul : (m:ℝ) * Real.log ((m:ℝ)/((n:ℝ)+1) + 2) ≤ (m:ℝ) * ((n:ℝ)+2) :=
          mul_le_mul_of_nonneg_left (hlog1.trans hlog2) hy0
        have hexp : (m:ℝ)*((n:ℝ)+2) = (n:ℝ)*(m:ℝ) + 2*(m:ℝ) := by ring
        linarith
      have hT4 : (m:ℝ) ^ ((1:ℝ)/3) * ((n:ℝ) * Real.log ((n:ℝ)+2)) ^ ((2:ℝ)/3)
          ≤ 4*((n:ℝ)*(m:ℝ)) := by
        -- log(n+2) ≤ 4√n
        have hsq4 : Real.sqrt ((n:ℝ)+2) ≤ 2 * Real.sqrt ((n:ℝ)) := by
          refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
          have hsq : ((2:ℝ) * Real.sqrt ((n:ℝ)))^2 = (4:ℝ)*(n:ℝ) := by
            rw [mul_pow, Real.sq_sqrt hx0]
            norm_num
          rw [hsq]
          nlinarith [hn1R]
        have hslog : Real.log (Real.sqrt ((n:ℝ)+2)) ≤ Real.sqrt ((n:ℝ)+2) :=
          Real.log_le_self (Real.sqrt_nonneg _)
        have hlp : Real.log ((Real.sqrt ((n:ℝ)+2))^2)
            = 2 * Real.log (Real.sqrt ((n:ℝ)+2)) := Real.log_pow _ 2
        have hsq : (Real.sqrt ((n:ℝ)+2))^2 = (n:ℝ)+2 := Real.sq_sqrt (by positivity)
        have hlog2 : Real.log ((n:ℝ)+2) = 2 * Real.log (Real.sqrt ((n:ℝ)+2)) := by
          conv_lhs => rw [← hsq]
          exact hlp
        have hlogb1 : Real.log ((n:ℝ)+2) ≤ 4 * Real.sqrt ((n:ℝ)) := by
          have h1 : (2:ℝ) * Real.log (Real.sqrt ((n:ℝ)+2)) ≤ 2 * Real.sqrt ((n:ℝ)+2) :=
            mul_le_mul_of_nonneg_left hslog (by norm_num)
          rw [hlog2]
          linarith
        have hsqrt : Real.sqrt ((n:ℝ)) = (n:ℝ) ^ ((1:ℝ)/2) := Real.sqrt_eq_rpow _
        have hn32 : (n:ℝ) ^ ((3:ℝ)/2) = (n:ℝ) * Real.sqrt ((n:ℝ)) := by
          rw [hsqrt, show ((3:ℝ)/2) = (1:ℝ)/2 + 1 by norm_num,
            Real.rpow_add hnpos, Real.rpow_one]
          ring
        have hn123 : ((n:ℝ) ^ ((3:ℝ)/2)) ^ ((2:ℝ)/3) = (n:ℝ) := by
          rw [← Real.rpow_mul hnpos.le, show ((3:ℝ)/2) * ((2:ℝ)/3) = 1 by norm_num,
            Real.rpow_one]
        have hlognn2 : (0:ℝ) ≤ Real.log ((n:ℝ)+2) := Real.log_nonneg (by linarith)
        have hA : (n:ℝ) * Real.log ((n:ℝ)+2) ≤ 4 * ((n:ℝ) * Real.sqrt ((n:ℝ))) := by
          calc (n:ℝ) * Real.log ((n:ℝ)+2) ≤ (n:ℝ) * (4 * Real.sqrt ((n:ℝ))) :=
                mul_le_mul_of_nonneg_left hlogb1 hx0
            _ = 4 * ((n:ℝ) * Real.sqrt ((n:ℝ))) := by ring
        have hC : ((4:ℝ) * ((n:ℝ) ^ ((3:ℝ)/2))) ^ ((2:ℝ)/3)
            ≤ 4 * ((n:ℝ) ^ ((3:ℝ)/2)) ^ ((2:ℝ)/3) := by
          have hsplit := Real.mul_rpow (z := (2:ℝ)/3) (by norm_num : (0:ℝ) ≤ 4)
            (Real.rpow_nonneg hnpos.le ((3:ℝ)/2))
          rw [hsplit]
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (Real.rpow_nonneg hnpos.le ((3:ℝ)/2)) ((2:ℝ)/3))
          exact Real.rpow_le_self_of_one_le (by norm_num) (by norm_num)
        have hsecond : ((n:ℝ) * Real.log ((n:ℝ)+2)) ^ ((2:ℝ)/3) ≤ 4 * (n:ℝ) := by
          calc ((n:ℝ) * Real.log ((n:ℝ)+2)) ^ ((2:ℝ)/3)
              ≤ (4 * ((n:ℝ) * Real.sqrt ((n:ℝ)))) ^ ((2:ℝ)/3) :=
                Real.rpow_le_rpow (mul_nonneg hx0 hlognn2) hA (by norm_num)
            _ = (4 * ((n:ℝ) ^ ((3:ℝ)/2))) ^ ((2:ℝ)/3) := by rw [hn32]
            _ ≤ 4 * ((n:ℝ) ^ ((3:ℝ)/2)) ^ ((2:ℝ)/3) := hC
            _ = 4 * (n:ℝ) := by rw [hn123]
        rcases Nat.eq_zero_or_pos m with hm0 | hmpos
        · subst hm0
          have e0 : ((0:ℕ):ℝ) ^ ((1:ℝ)/3) = 0 := by
            rw [Nat.cast_zero, Real.zero_rpow (by norm_num : ((1:ℝ)/3) ≠ 0)]
          rw [e0]
          linarith
        · have hm13m : ((m:ℕ):ℝ) ^ ((1:ℝ)/3) ≤ (m:ℝ) :=
            Real.rpow_le_self_of_one_le (by exact_mod_cast hmpos) (by norm_num)
          have hXnn : (0:ℝ) ≤ ((n:ℝ) * Real.log ((n:ℝ)+2)) ^ ((2:ℝ)/3) :=
            Real.rpow_nonneg (mul_nonneg hx0 hlognn2) _
          have hmul := mul_le_mul hm13m hsecond hXnn hy0
          have hexp : (m:ℝ) * (4*(n:ℝ)) = 4*((n:ℝ)*(m:ℝ)) := by ring
          linarith
      unfold GateCCalc.Tchd
      rw [show 8 * ((n:ℝ)+1) * ((m:ℝ)+1)
          = 8*((n:ℝ)*(m:ℝ)) + 8*(n:ℝ) + 8*(m:ℝ) + 8 from by ring]
      linarith [hnm, hx0, hy0]
  · rename_i hbr
    have hX : (0:ℝ) ≤ ((n:ℝ)+1) * ((m:ℝ)+1) := by positivity
    linarith

end Bridge

-- Row: D = n^1·log^0, T = n^1·log^(2/3)·loglog^0.
theorem Race.bound : BigOSpeedrun.DirectedSSSP.Bound ((1 : ℚ) / 1) ((0 : ℚ) / 1) ((1 : ℚ) / 1) ((2 : ℚ) / 3) ((0 : ℚ) / 1) := by
  obtain ⟨hExact, hRun⟩ := Frontier.CHD.Final.chd_exact_within
  have hKcC : 0 ≤ Frontier.CHD.Final.KcC := by
    unfold Frontier.CHD.Final.KcC Frontier.CHD.L6.kmaster
    positivity
  have hKpos : 0 < Frontier.CHD.L6.bodyC Frontier.CHD.Final.KcC + 65536 * 9 + 100 := by
    unfold Frontier.CHD.L6.bodyC
    nlinarith [hKcC]
  refine ⟨Frontier.CHD.Final.chdProgram, hExact,
    (Frontier.CHD.L6.bodyC Frontier.CHD.Final.KcC + 65536 * 9 + 100) * 8,
    mul_pos hKpos (by norm_num), 65536, by norm_num, ?_, ?_⟩
  · intro G s hnG hSp
    have hd := Bridge.sparse0_le_dispatch (by omega) hSp
    obtain ⟨f2, r2, hr2, hc2⟩ := hRun G s
    obtain ⟨f1, r1, hr1, hs1⟩ := hExact G s
    have hrr : r1 = r2 := Frontier.RAM.exec_det Frontier.RAM.realOps hr1 hr2
    have hTdisp : Frontier.GateCTarget.Tdisp Frontier.GateCCalc.F G.n G.m
        = Frontier.GateCCalc.Tchd G.n G.m := by
      unfold Frontier.GateCTarget.Tdisp
      simp only [hd.2, if_true]
    rw [hTdisp] at hc2
    have hTime : BigOSpeedrun.DirectedSSSP.Time ((1:ℚ)/1) ((2:ℚ)/3) ((0:ℚ)/1) G.n
        = (G.n:ℝ) * (Real.log G.n) ^ ((2:ℝ)/3) := by
      unfold BigOSpeedrun.DirectedSSSP.Time
      have h1 : (((1:ℚ)/1 : ℚ) : ℝ) = 1 := by norm_num
      have h2 : (((2:ℚ)/3 : ℚ) : ℝ) = ((2:ℝ)/3) := by norm_num
      have h3 : (((0:ℚ)/1 : ℚ) : ℝ) = 0 := by norm_num
      rw [h1, h2, h3, Real.rpow_one, Real.rpow_zero, mul_one]
    refine ⟨f2, r2, hr2, ?_, ?_⟩
    · rw [← hrr]; exact hs1
    · rw [hTime]
      calc (r2.cost : ℝ)
          ≤ (Frontier.CHD.L6.bodyC Frontier.CHD.Final.KcC + 65536*9+100)
              * Frontier.GateCCalc.Tchd G.n G.m := hc2
        _ ≤ (Frontier.CHD.L6.bodyC Frontier.CHD.Final.KcC + 65536*9+100)
              * (8 * (G.n:ℝ) * (Real.log G.n) ^ ((2:ℝ)/3)) :=
              mul_le_mul_of_nonneg_left (Bridge.tchd_dense_le hnG hd.1) hKpos.le
        _ = ((Frontier.CHD.L6.bodyC Frontier.CHD.Final.KcC + 65536*9+100) * 8)
              * ((G.n:ℝ) * (Real.log G.n) ^ ((2:ℝ)/3)) := by ring
  · intro G s
    obtain ⟨f2, r2, hr2, hc2⟩ := hRun G s
    obtain ⟨f1, r1, hr1, hs1⟩ := hExact G s
    have hrr : r1 = r2 := Frontier.RAM.exec_det Frontier.RAM.realOps hr1 hr2
    refine ⟨f2, r2, hr2, ?_, ?_⟩
    · rw [← hrr]; exact hs1
    · have hTD := Bridge.tdisp_fallback_le G.n G.m
      calc (r2.cost : ℝ)
          ≤ (Frontier.CHD.L6.bodyC Frontier.CHD.Final.KcC + 65536*9+100)
              * Frontier.GateCTarget.Tdisp Frontier.GateCCalc.F G.n G.m := hc2
        _ ≤ (Frontier.CHD.L6.bodyC Frontier.CHD.Final.KcC + 65536*9+100)
              * (8 * ((G.n:ℝ)+1) * ((G.m:ℝ)+1)) :=
              mul_le_mul_of_nonneg_left hTD hKpos.le
        _ = ((Frontier.CHD.L6.bodyC Frontier.CHD.Final.KcC + 65536*9+100) * 8)
              * ((G.n:ℝ)+1) * ((G.m:ℝ)+1) := by ring

import Kpz.Inputs.EndSym
import Kpz.Inputs.Pieri
import Kpz.Inputs.Fourier
import Kpz.Inputs.Spectral
import Kpz.Fibre.SwapDynamics
import Kpz.Fibre.SwapPackage
import Kpz.Setting.GaugeDynamics

/-!
# The interface structures for the concrete chain

* `fibre`: `Kpz.Fibre c (Kf d) k (Ik q k) (Sk q k)` for every `k` with `D_k ≠ 0`, with
  `x = xk q k`, `e = ek q k`, `P = (swapBond d).Pk k` (the spectral projections of the fibre
  dynamics), `T s = (symGate s 0).Tf k`, `Tu s r = (symGate s r).Tf k`.
* `chain`: `Kpz.Chain c (Kf d)` with `I = Ik q`, `S = Sk q`, `ct = ct q` and
  `good = {k | D_k ≠ 0}` (the complement is `2πℤ`, a null set), for `q` real diagonal.
* `exists_concrete_chain`: there are constants `c` with `c.d = d` such
  that every traceless Hermitian `q ≠ 0` has a chain with `I = Ik q`, `S = Sk q`, `ct = ct q`
  (`q` is rotated to real diagonal form by `Kpz.Setting.exists_real_diag`).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open Filter Topology Matrix MeasureTheory
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.Fibre

open Kpz.Rows Kpz.Setting

variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}

/-- **The fibre at a wavevector with `D_k ≠ 0`.** -/
def fibre {c : Consts} {k : ℝ}
    (hrow : RowFields c (Kf d) k (xk q k) (ek q k) (fun s => (symGate s 0).Tf k)
      (fun s r => (symGate s (r : ℝ)).Tf k))
    (hd : 2 ≤ d) (hqH : qᴴ = q) (hq0 : q ≠ 0)
    (hq : trace q = 0) (hk : Dk k ≠ 0) : Fibre c (Kf d) k (Ik q k) (Sk q k) where
  x := xk q k
  e := ek q k
  P := (swapBond d).Pk k
  T := fun s => (symGate s 0).Tf k
  Tu := fun s r => (symGate s (r : ℝ)).Tf k
  P_adj := fun B hB => ((swapBond d).specRes_Pk k).adj B hB
  P_univ := ((swapBond d).specRes_Pk k).univ
  P_inter := fun A B hA hB => ((swapBond d).specRes_Pk k).inter A B hA hB
  P_union := fun A B hA hB hAB => ((swapBond d).specRes_Pk k).union hA hB hAB
  I_eq := fun B hB => by
    rw [← xk_swap]; exact (swapBond d).Ik_eq (swap_conserves q) k hB
  S_eq := fun B hB => (swapBond d).Sk_eq hq k hB
  T_norm := hrow.T_norm
  T_comm := hrow.T_comm
  TP_comm := fun s B _ hB => Tf_Pk s 0 k hB
  window := window_fib hd hqH hq0 hq hk ((swapBond d).Pk k)
    (fun s v _ hv => ward_fib hqH hq0 hq ((swapBond d).specRes_Pk k) s hv.le)
  one_row := hrow.one_row
  localize_mixed := hrow.localize_mixed
  Tu_norm := hrow.Tu_norm
  TuP_comm := fun s r B _ hB => Tf_Pk s (r : ℝ) k hB
  overlap := hrow.overlap

/-- `D_k ≠ 0` for almost every `k` (the exceptions are `2πℤ`). -/
lemma ae_Dk_ne_zero : ∀ᵐ k : ℝ, Dk k ≠ 0 := by
  have hc : (Set.range fun n : ℤ => 2 * ((n : ℝ) * Real.pi)).Countable := Set.countable_range _
  rw [ae_iff]
  refine measure_mono_null (fun k hk => ?_) (hc.measure_zero volume)
  simp only [Set.mem_setOf_eq, not_not] at hk
  unfold Dk at hk
  have h0 : Real.sin (k / 2) = 0 := by
    rcases mul_eq_zero.1 hk with h | h
    · norm_num at h
    · exact abs_eq_zero.1 h
  obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 h0
  exact ⟨n, by show 2 * ((n : ℝ) * Real.pi) = k; rw [hn]; ring⟩

/-- **The chain**, for `q` with the row fields at every `k`. -/
def chain {c : Consts}
    (hrow : ∀ k : ℝ, RowFields c (Kf d) k (xk q k) (ek q k) (fun s => (symGate s 0).Tf k)
      (fun s r => (symGate s (r : ℝ)).Tf k))
    (hd : 2 ≤ d) (hqH : qᴴ = q)
    (hq0 : q ≠ 0) (hq : trace q = 0) : Chain c (Kf d) where
  I := Ik q
  S := Sk q
  good := {k | Dk k ≠ 0}
  ae_good := ae_Dk_ne_zero
  fib := fun k hk => fibre (hrow k) hd hqH hq0 hq hk
  S_prob := (chainData hqH hq0 hq).S_prob
  I_univ := Ik_univ hqH hq0 hq
  ward := (chainData hqH hq0 hq).ward
  extend := (chainData hqH hq0 hq).extend
  m1_cont := (chainData hqH hq0 hq).m1_cont
  ct := ct q
  ct_summable := (chainData hqH hq0 hq).ct_summable
  ct_sum := (chainData hqH hq0 hq).ct_sum
  fourier := (chainData hqH hq0 hq).fourier

/-- **The infinite permutation chain.** There are constants `c` (depending only on `d`) such that for every traceless Hermitian `q ≠ 0` there is a `Kpz.Chain c (Kf d)` whose measures
and correlations are `Ik q`, `Sk q`, `ct q`. -/
theorem exists_concrete_chain (hd : 2 ≤ d) :
    ∃ c : Consts, c.d = d ∧ ∀ q : Matrix (Fin d) (Fin d) ℂ, qᴴ = q → q ≠ 0 → trace q = 0 →
      ∃ X : Chain c (Kf d), X.I = Ik q ∧ X.S = Sk q ∧ X.ct = ct q := by
  obtain ⟨c, hcd, -, -, -, -, hrow⟩ := fibre_fields hd
  refine ⟨c, hcd, fun q hqH hq0 hq => ?_⟩
  obtain ⟨G, hG, hdiag, hreal, hne, htr⟩ := exists_real_diag hqH hq0 hq
  have hqH' : (G * q * Gᴴ)ᴴ = G * q * Gᴴ := conjTranspose_of_diag_real hdiag hreal
  refine ⟨chain (hrow (G * q * Gᴴ) hdiag hreal hne htr) hd hqH' hne htr, ?_, ?_, ?_⟩
  · funext k; exact Ik_conj hG q k
  · funext k; exact Sk_conj hG q k
  · funext t x; exact ct_conj hG q t x

end Kpz.Fibre

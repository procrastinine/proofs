import Kpz.Fluctuation.TransferScale

/-!
# Strong convergence at varying times

For a single block the change between two times is a difference of
two integrated currents. Uniform continuity on these generators
extends to every strong input. Interleaving two time sequences
shows that they induce the same action whenever their limits agree.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Yangian
open scoped Kronecker Matrix.Norms.L2Operator ComplexConjugate

namespace Kpz.Fluctuation

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {d : ℕ} [NeZero d]


open Kpz.Profile Kpz.Profile.Scatter

open Kpz.Setting Kpz.Experiment Filter Topology
open Kpz.Singlet (expI)
open scoped InnerProductSpace

variable {k n : ℕ} {L R : ℕ → ℕ}

open Kpz.Transport Kpz.Fibre Kpz.Profile.Cut Kpz.ZeroMomentum

variable {q : Mat (Fin d)} {b : ℕ → ℤ} {t : ℝ} {X Y : ℕ → Hs d}

variable {s u : ℕ → ℝ}

lemma scaled_add (t u : ℝ) (N : ℕ) (x : Hs d) :
    physical d (t+u) N x = physical d t N (physical d u N x) := by
  rw [physical,mul_add,(swapBond d).U_add]
  rfl

lemma scaled_norm (t : ℝ) (N : ℕ) (x : Hs d) : ‖physical d t N x‖ = ‖x‖ :=
  (swapBond d).norm_U _ _

lemma left_difference (q : Mat (Fin d)) (t : ℝ) (L : ℕ → ℕ) (N : ℕ) :
    field q (leftStart L) L N - physical d t N (field q (leftStart L) L N) =
      transfer q t N - Sh (-(L N:ℤ)) (transfer q t N) := by
  rw [field,physical,map_smul,← smul_sub,leftStart,block_difference,smul_sub,transfer,map_smul]

lemma field_difference (q : Mat (Fin d)) (s t : ℝ) (b : ℕ → ℤ) (L : ℕ → ℕ) (N : ℕ) :
    ‖physical d s N (field q b L N) - physical d t N (field q b L N)‖ ≤
      2 * ‖transfer q (s-t) N‖ := by
  let x := field q (leftStart L) L N
  have he : field q b L N = Sh (b N-leftStart L N) x := by
    simp only [x,field,map_smul,translate_block,add_sub_cancel]
  rw [he]
  have h₁ : physical d s N = physical d (t+(s-t)) N := by rw [add_sub_cancel]
  rw [h₁]
  rw [scaled_add,← map_sub,scaled_norm,physical,(swapBond d).U_Sh,← map_sub,
    LinearIsometryEquiv.norm_map,norm_sub_rev]
  change ‖x - physical d (s-t) N x‖ ≤ _
  rw [left_difference]
  exact (norm_sub_le _ _).trans (by rw [LinearIsometryEquiv.norm_map,two_mul])

theorem time_propagates (hd : 2 ≤ d) (hs : Tendsto s atTop (𝓝 t)) :
    Propagates (fun N => physical d (s N) N) := by
  refine OnBlocks.propagates (fun _ => time_realized _) ?_
  intro b L q hb hL hh ht
  by_cases hq : q = 0
  · subst q
    simp only [field_zero,map_zero]
    exact strong_zero
  have h₁ := hs.sub_const t
  rw [sub_self] at h₁
  have h₂ := (transfer_small hd hh hq ht h₁).const_mul 2
  rw [mul_zero] at h₂
  exact (time_on_blocks hd t hb hL hh ht).of_small
    (squeeze_zero (fun _ => norm_nonneg _) (fun N => field_difference q (s N) t b L N) h₂)

lemma interlace_zero (hx : Strong X) (hy : Strong Y)
    (hi : Strong (fun N => if Even N then X N else Y N)) :
    Tendsto (fun N => ‖X N-Y N‖) atTop (𝓝 0) := by
  have he : ∃ᶠ N in atTop, (if Even N then X N else Y N) - X N = 0 := by
    refine frequently_atTop.2 fun n => ⟨2*n,by omega,?_⟩
    simp
  have ho : ∃ᶠ N in atTop, (if Even N then X N else Y N) - Y N = 0 := by
    refine frequently_atTop.2 fun n => ⟨2*n+1,by omega,?_⟩
    simp
  have h := ((hi.sub hx).vanishes he).add ((hi.sub hy).vanishes ho)
  rw [add_zero] at h
  refine squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_) h
  rw [norm_sub_rev _ (X N)]
  exact norm_sub_le_norm_sub_add_norm_sub _ _ _

theorem time_independent (hd : 2 ≤ d) (hs : Tendsto s atTop (𝓝 t))
    (hu : Tendsto u atTop (𝓝 t)) (hx : Strong X) :
    Tendsto (fun N => ‖physical d (s N) N (X N) - physical d (u N) N (X N)‖) atTop (𝓝 0) := by
  refine interlace_zero (time_propagates hd hs hx) (time_propagates hd hu hx) ?_
  have hi : Tendsto (fun N => if Even N then s N else u N) atTop (𝓝 t) := by
    intro U hU
    change ∀ᶠ N in atTop, (if Even N then s N else u N) ∈ U
    filter_upwards [hs.eventually hU,hu.eventually hU] with N h₁ h₂
    split <;> assumption
  refine (time_propagates hd hi hx).congr (.of_forall fun N => ?_)
  dsimp only
  split <;> rfl

end Kpz.Fluctuation

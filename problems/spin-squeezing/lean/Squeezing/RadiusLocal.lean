module

public import Squeezing.RadiusShell

@[expose] public section

/-!
# Two local tests for torque vectors in the polarized state
-/

noncomputable section
namespace Squeezing.Radius
open ChainOperators SpinTraces OAT HybridCasimir GuardHilbert GraphEnergy
open Conjecture Exchange CollectiveTraces QuarticThermal
open scoped InnerProductSpace

variable {N : ℕ} {A B W : Mat N} {d F K Δ : ℝ} {S : Single}

open Velocity Parity Transfer Mixed

variable {n : ℕ} {e : Fin n ↪ Fin N} {a b : Mat n} {t : ℝ} {I : ℕ → Fin n → Prop}

def insert (A B : Mat N) (a b : Mat n) (Δ : ℝ) (e : Fin n ↪ Fin N) :=
  coupled A B a b Δ (embed e) fun v => (embed_norm e v).le

def probe (A B : Mat N) (Δ : ℝ) (i : Fin N) :=
  coupled A B A B Δ (occ i) fun v => by
    simpa only [one_mul] using (occ i).le_of_opNorm_le (occ_norm_one i) v

def signal (A B : Mat N) (Δ t : ℝ) (i : Fin N) :=
  translate (H (profile A B) Δ) (piece A B Δ i) t (plusX N)

theorem signal_sum (A B : Mat N) (Δ t : ℝ) (C : Finset (Fin N)) :
    ∑ i ∈ C, signal A B Δ t i =
      translate (H (profile A B) Δ) (partialTorque A B Δ C) t (plusX N) := by
  simp only [signal,translate,partialTorque,Finset.mul_sum,Finset.sum_mul,sum_apply]

theorem total_signal (ha : Averages A d) (hb : Mixer B Δ K) (t : ℝ) :
    ∑ i, signal A B Δ t i =
      translate (H (profile A B) Δ) (residual (profile A B) Δ) t (plusX N) := by
  rw [signal_sum,partialTorque,piece_sum ha hb]

theorem total_orthogonal (ha : Averages A d) (hb : Mixer B Δ K) (t : ℝ) :
    ⟪plusX N,∑ i, signal A B Δ t i⟫_ℂ = 0 := by
  let U := H (profile A B) Δ
  let ψ := propagator U t (plusX N)
  have hp : allX N ψ = ψ := GraphCost.reflection (H_reflection _ _) t
  have hr : allX N (residual (profile A B) Δ ψ) = -residual (profile A B) Δ ψ := by
    change allX N ((Complex.I • (U * transverse N 1 0 - transverse N 1 0 * U) -
      (velocity Δ:ℂ) • jz N) ψ) =
      -((Complex.I • (U * transverse N 1 0 - transverse N 1 0 * U) -
        (velocity Δ:ℂ) • jz N) ψ)
    unfold U
    simp only [sub_apply,smul_apply,mul_apply_eq_comp,map_sub,map_smul,H_reflection,
      ←PathQuench.transverse_z,allX_transverse,hp,map_neg,smul_neg]
    module
  have h := (allX N).inner_map_map ψ (residual (profile A B) Δ ψ)
  rw [hp,hr,inner_neg_right] at h
  rw [total_signal ha hb,translate,mul_apply_eq_comp,mul_apply_eq_comp,
    ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right]
  exact neg_eq_self.mp h

theorem compare_box (hA : Averages A d) (hB : Mixer B Δ K) (hN : ∀ i j, 0 ≤ B i j)
    (ha : Averages a d) (hb : Mixer b Δ K) (hn : ∀ i j, 0 ≤ b i j)
    (h : Shell (insert A B a b Δ e) e A B a b I)
    {C : Finset (Fin n)} {m : ℕ} (hi : ∀ i ∈ C, I (3*m+2) i) (ht : 0 ≤ t) :
    ‖∑ i ∈ C, signal A B Δ t (e i)‖ ≤
      16*K^2 * Real.sqrt n * d * budget K (n*d) t +
        C.card * (4*K*envelope (16*K) m t) := by
  have hh := sum_close C (fun i => piece A B Δ (e i)) (piece a b Δ)
    (fun _ => 4*K*envelope (16*K) m t)
    (fun i hc => h.piece_close hA hB hN ha hb hn rfl rfl (hi i hc) ht) (plusX n)
  change ‖translate (H (profile A B) Δ) _ t (embed e (plusX n)) -
    embed e (translate (H (profile a b) Δ) (partialTorque a b Δ C) t (plusX n))‖ ≤ _ at hh
  rw [embed_plus,plusX_norm,mul_one,Finset.sum_const,nsmul_eq_mul] at hh
  have hx : translate (H (profile A B) Δ) (∑ i ∈ C, piece A B Δ (e i)) t (plusX N) =
      ∑ i ∈ C, signal A B Δ t (e i) := by
    simp only [signal,translate,Finset.mul_sum,Finset.sum_mul,sum_apply]
  rw [hx] at hh
  have hu := norm_le_norm_sub_add (∑ i ∈ C, signal A B Δ t (e i)) (embed e
    (translate (H (profile a b) Δ) (partialTorque a b Δ C) t (plusX n)))
  refine hu.trans ?_
  rw [embed_norm,translate,mul_apply_eq_comp,mul_apply_eq_comp,
    GraphDynamics.star_time_norm (H_symm _ _),add_comm]
  exact add_le_add (partial_error ha hb C t) hh

theorem probe_bound (ha : Averages A d) (hb : Mixer B Δ K) (hn : ∀ i j, 0 ≤ B i j)
    {i j : Fin N} {I : ℕ → Fin N → Prop} (h : Shell (probe A B Δ i) (Function.Embedding.refl _) A B A B I)
    {m : ℕ} (hi : I (3*m+2) j) (ht : 0 ≤ t) :
    ‖occ i (signal A B Δ t j)‖ ≤ 4*K*envelope (16*K) m t := by
  have hh := h.piece_close ha hb hn ha hb hn rfl rfl hi ht (plusX N)
  change ‖translate (H (profile A B) Δ) (piece A B Δ j) t (occ i (plusX N)) -
    occ i (signal A B Δ t j)‖ ≤ _ at hh
  rwa [occ_plus,map_zero,zero_sub,norm_neg,plusX_norm,mul_one] at hh

end Squeezing.Radius

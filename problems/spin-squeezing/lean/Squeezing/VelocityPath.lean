module

public import Squeezing.WardRootEntropy
public import Squeezing.VelocityDynamics

@[expose] public section

/-!
# Thermal estimates along an operator-valued path

Right multiplication by a translated spatial average costs its operator
norm and one small correction controlled by the energy sum rule.
The mean value estimate is applied after the thermal column embedding,
so its constants involve the thermal norm of each derivative.
-/

noncomputable section
namespace Squeezing.Velocity
open ChainOperators GuardHilbert HybridGibbs GibbsSymmetry TowerIdentity Conjecture
  Ward Mixed
open scoped InnerProductSpace

variable {N k : ℕ} {H A B : Op N} {β C K T V R s t : ℝ}

theorem translate_comm (h : H.toLinearMap.IsSymmetric) (A B : Op N) (t : ℝ) :
    translate H (comm A B) t = comm (translate H A t) (translate H B t) := by
  change translate H (A*B-B*A) t = _
  rw [translate_sub,translate_mul h,translate_mul h]
  rfl

theorem translate_one (h : H.toLinearMap.IsSymmetric) :
    translate H 1 t = 1 := by
  rw [translate,mul_one]
  exact (Unitary.mem_iff.mp (propagator_unitary h t)).1

theorem translate_unchanged (h : H.toLinearMap.IsSymmetric) (hc : Commute H A) :
    translate H A t = A := by
  rw [translate,mul_assoc,(propagator_commutes hc t).symm.eq,←mul_assoc,
    (Unitary.mem_iff.mp (propagator_unitary h t)).1,one_mul]

theorem translate_hs (h : H.toLinearMap.IsSymmetric) :
    hs (translate H A t) = hs A := by
  rw [hs,←translate_star,←translate_mul h,translate,cyclic,←mul_assoc,
    (Unitary.mem_iff.mp (propagator_unitary h t)).2,one_mul,hs]

theorem translate_root (h : H.toLinearMap.IsSymmetric) :
    hs (comm (translate H A t) (gibbsRoot H β)) = hs (comm A (gibbsRoot H β)) := by
  have he : translate H (gibbsRoot H β) t = gibbsRoot H β :=
    translate_unchanged h (root_commutes (Commute.refl H) _).symm
  rw [←translate_hs (A:=comm A _) (t:=t) h,translate_comm h,he]

def rootCost (k : ℕ) (K C β : ℝ) :=
  Real.sqrt (β/4 * (2*(2*k:ℕ)*C*(4*k*K*C)))

theorem root_rate (a : Average A k C (R^2)) (b : Average (star A) k C (R^2))
    (h : H.toLinearMap.IsSymmetric) (e : Expansion H k K T) (hβ : 0 ≤ β) (hr : 0 < R) :
    hs (comm (translate H A t) (gibbsRoot H β)) ≤ rootCost k K C β / R := by
  rw [translate_root h,le_div_iff₀ hr]
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow]
  have ht := a.root b h e hβ
  rw [←mul_div_assoc] at ht
  exact (le_div_iff₀ (sq_pos_of_pos hr)).mp ht

theorem right_average (a : Average A k C (R^2)) (b : Average (star A) k C (R^2))
    (h : H.toLinearMap.IsSymmetric) (e : Expansion H k K T) (hβ : 0 ≤ β) (hr : 0 < R) :
    thermal H (B*translate H A t) β ≤
      C * thermal H B β + ‖B‖ * (rootCost k K C β / R) :=
  (thermal_right h).trans (add_le_add
    (mul_le_mul_of_nonneg_right ((translate_norm h).trans (Expansion.norm a)) thermal_nonneg)
    (mul_le_mul_of_nonneg_left (root_rate a b h e hβ hr) (norm_nonneg _)))

theorem thermal_path (h : H.toLinearMap.IsSymmetric)
    {f g : ℝ → Op N} (hd : ∀ x, HasDerivAt f (g x) x)
    (hg : ∀ x ∈ Set.uIcc s t, thermal H (g x) β ≤ C) :
    thermal H (f t-f s) β ≤ C * |t-s| := by
  obtain ⟨b,E,he⟩ := eigenbasis _ h
  let T := (thermalColumns b E β).restrictScalars ℝ
  have hf (x : ℝ) : HasDerivAt (T ∘ f) (T (g x)) x :=
    T.hasFDerivAt.comp_hasDerivAt x (hd x)
  have hb (x) (hx : x ∈ Set.uIcc s t) : ‖T (g x)‖ ≤ C := by
    simp only [thermal_eq_norm he] at hg
    exact hg x hx
  have ht := (convex_uIcc (𝕜:=ℝ) s t).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x _ => (hf x).hasDerivWithinAt) hb Set.left_mem_uIcc Set.right_mem_uIcc
  rw [thermal_eq_norm he,map_sub,←Real.norm_eq_abs]
  exact ht

theorem interval_gap {x y : ℝ} (hx : x ∈ Set.uIcc s t) (hy : y ∈ Set.uIcc s t) :
    |x-y| ≤ |t-s| := by
  rw [Set.mem_uIcc] at hx hy
  rcases hx with hx|hx <;> rcases hy with hy|hy <;>
    rw [abs_sub_le_iff] <;> constructor <;> linarith [le_abs_self (t-s),neg_le_abs (t-s)]

end Squeezing.Velocity

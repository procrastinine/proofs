module

public import Squeezing.RadiusTransport
public import Squeezing.RadiusCrossing

@[expose] public section

/-!
# Finite propagation for a spin coupled to normalized bond averages
-/

noncomputable section
namespace Squeezing.Radius
open ChainOperators SpinTraces OAT HybridCasimir GuardHilbert GraphEnergy
open Conjecture Exchange CollectiveTraces QuarticThermal
open scoped InnerProductSpace

variable {N : ℕ} {A B W : Mat N} {d F K Δ : ℝ} {S : Single}

open Velocity
open Sharp (bilinear)
open WeightedTorque (bracket bracket_norm ad_bilinear_site commute_bracket
  ad_scale_left ad_add_left)

variable {n : ℕ} {e : Fin n ↪ Fin N} {w : Mat n} {T : Single}

/-- Symmetric interactions of nonnegative unit row weight. -/
structure Markov (W : Mat N) : Prop where
  symm : W.IsSymm
  nn : ∀ i j, 0 ≤ W i j
  rows : ∀ i, ∑ j, W i j = 1

theorem profile_markov (ha : Averages A d) (hb : Mixer B Δ K)
    (hn : ∀ i j, 0 ≤ B i j) : Markov (profile A B) := by
  refine ⟨hb.profile_symm A,?_,profile_rows ha hb⟩
  intro i j
  rw [profile_apply]
  exact Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun l _ =>
    mul_nonneg (mul_nonneg (ha.nn _ _) (hn _ _)) (ha.nn _ _)

theorem mix_norm_one (A : Mat N) (i : Fin N)
    (hn : ∀ j, 0 ≤ A i j) (hs : ∑ j, A i j = 1)
    {f : Fin N → Op N} (hf : ∀ j, ‖f j‖ ≤ 1) : ‖mix A f i‖ ≤ 1 := by
  refine (norm_sum_le _ _).trans (le_trans (Finset.sum_le_sum ?_) hs.le)
  intro j _
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hn j)]
  exact mul_le_of_le_one_right (hn j) (hf j)

theorem site_norm_one (hs : Axis S) (i : Fin N) : ‖site S i‖ ≤ 1 :=
  (hs.site_norm i).trans (by norm_num)

theorem field_norm_one (hw : Markov W) (hs : Axis S) (i : Fin N) :
    ‖field W S i‖ ≤ 1 := mix_norm_one W i (hw.nn i) (hw.rows i) (site_norm_one hs)

theorem site_component (hw : W.IsSymm) (S T : Single) (i : Fin N) :
    ad (component S W) (site T i) =
      bracket S T i * field W S i + field W S i * bracket S T i := by
  change ad (bilinear S S W) (site T i) = _
  rw [ad_bilinear_site hw,add_assoc,←commute_bracket]
  rfl

theorem site_torque (W : Mat N) (Δ : ℝ) (S : Single) (i : Fin N) :
    torque (H W Δ) (site S i) = Complex.I • -(((1/2:ℝ):ℂ) •
      (ad (component X W) (site S i) + ad (component Y W) (site S i) +
        (Δ:ℂ) • ad (component Z W) (site S i))) := by
  change Complex.I • ad (H W Δ) (site S i) = _
  rw [H,GraphDynamics.xxz,zero_sub,V,one_smul,component_scale,←scale_neg,
    ad_scale_left,ad_add_left,ad_add_left,ad_scale_left,scale_neg]

namespace Transfer

variable {p : Transfer n N} {t a : ℝ} {i : Fin n}

def spins (p : Transfer n N) (e : Fin n ↪ Fin N) (t a : ℝ) (i : Fin n) : Prop :=
  ∀ {S : Single}, Axis S → p.Close t (site S (e i)) (site S i) a

theorem spin_bound (p : Transfer n N) (e : Fin n ↪ Fin N) (i : Fin n) (t : ℝ) :
    p.spins e t 1 i := by
  intro S hs v
  rw [distance,one_mul]
  have hl := (translate p.large (site S (e i)) t).le_of_opNorm_le
    ((translate_norm p.large_sym).trans (hs.site_norm _)) (p.map v)
  have hr := (translate p.small (site S i) t).le_of_opNorm_le
    ((translate_norm p.small_sym).trans (hs.site_norm _)) v
  refine (norm_sub_le _ _).trans ?_
  linarith only [hl,hr,p.bound v,p.bound (translate p.small (site S i) t v)]

theorem spins.bracket_close (h : p.spins e t a i) (ha : 0 ≤ a) (hs : Axis S) (ht : Axis T) :
    p.Close t (bracket S T (e i)) (bracket S T i) (4*a) := by
  have h1 := (h hs).mul (h ht) ha (site_norm_one hs _) (site_norm_one ht _)
  have h2 := (h ht).mul (h hs) ha (site_norm_one ht _) (site_norm_one hs _)
  exact (h1.sub h2).mono (by linarith)

theorem component_close (hW : Markov W) (hw : Markov w)
    (he : Linked e (W (e i)) (w i)) (hi : p.spins e t a i)
    (hj : ∀ j, w i j ≠ 0 → p.spins e t a j) (ha : 0 ≤ a)
    (hs : Axis S) (ht : Axis T) :
    p.Close t (ad (component S W) (site T (e i))) (ad (component S w) (site T i)) (10*a) := by
  rw [site_component hW.symm,site_component hw.symm]
  have hf : p.Close t (field W S (e i)) (field w S i) a :=
    mix_close (f:=site S) (g:=site S) he (hw.nn i) (hw.rows i) fun j h => hj j h hs
  have hb := hi.bracket_close ha hs ht
  have h1 := hb.mul hf (by positivity) (bracket_norm hs ht _) (field_norm_one hw hs _)
  have h2 := hf.mul hb ha (field_norm_one hW hs _) (bracket_norm hs ht _)
  exact (h1.add h2).mono (by linarith)

theorem torque_close (hW : Markov W) (hw : Markov w)
    (he : Linked e (W (e i)) (w i)) (hi : p.spins e t a i)
    (hj : ∀ j, w i j ≠ 0 → p.spins e t a j) (ha : 0 ≤ a)
    (hs : Axis S) (hk : 1 ≤ K) (hd : |Δ| ≤ K) :
    p.Close t (torque (H W Δ) (site S (e i))) (torque (H w Δ) (site S i)) (16*K*a) := by
  rw [site_torque,site_torque]
  have hx := component_close hW hw he hi hj ha x_axis hs
  have hy := component_close hW hw he hi hj ha y_axis hs
  have hz := component_close hW hw he hi hj ha z_axis hs
  refine (((((hx.add hy).add (hz.smul (Δ:ℂ))).smul (((1/2:ℝ):ℂ))).neg).smul
    Complex.I).mono ?_
  rw [Complex.norm_I,one_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
  linarith only [mul_le_mul_of_nonneg_right hk ha,mul_le_mul_of_nonneg_right hd ha,ha]

/-- Each step into the interior leaves the coefficient row and the
initial spin unchanged. All sites that influence it belong to the
previous interior. -/
structure Interior (p : Transfer n N) (e : Fin n ↪ Fin N) (W : Mat N) (w : Mat n)
    (I : ℕ → Fin n → Prop) : Prop where
  initial : ∀ m i, I (m+1) i → ∀ {S : Single}, Axis S → ∀ v,
    site S (e i) (p.map v) = p.map (site S i v)
  row : ∀ m i, I (m+1) i → Linked e (W (e i)) (w i)
  nested : ∀ m i, I (m+1) i → I m i
  neighbors : ∀ m i, I (m+1) i → ∀ j, w i j ≠ 0 → I m j

theorem propagation {I : ℕ → Fin n → Prop} (h : Interior p e W w I)
    (hW : Markov W) (hw : Markov w)
    (hl : p.large = H W Δ) (hr : p.small = H w Δ)
    (hk : 1 ≤ K) (hd : |Δ| ≤ K) (m : ℕ) (i : Fin n) (hi : I m i) (t : ℝ) (ht : 0 ≤ t) :
    p.spins e t (envelope (16*K) m t) i := by
  induction m generalizing i t with
  | zero =>
    intro S hs
    refine (p.spin_bound e i t hs).mono ?_
    rw [envelope,pow_zero,div_one,Real.one_le_exp_iff]
    have hk' := zero_le_one.trans hk
    positivity
  | succ m ih =>
    intro S hs
    refine integrate ht (h.initial m i hi hs) ?_
    intro s h0
    rw [hl,hr]
    exact torque_close hW hw (h.row m i hi) (ih i (h.nested m i hi) s h0)
      (fun j hj => ih j (h.neighbors m i hi j hj) s h0) (envelope_nonneg _ _ _) hs hk hd

end Transfer
end Squeezing.Radius

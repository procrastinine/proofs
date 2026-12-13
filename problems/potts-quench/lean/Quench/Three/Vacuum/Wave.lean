module

public import Quench.Three.Line.Mode
public import Quench.Three.Spin.Primary
public import Quench.Thermal.Cylinder

/-!
# A projected two-point function on the infinite cylinder

Projection onto one incoming vacuum window commutes with the
scaling limit at every positive spatial separation. The growth
factor in the finite normalization cancels the correction of the
limiting kernel. This identifies the remaining coefficient with
the leading squared spin matrix element.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts.Three.Magnetic

open Real Filter Topology SpinTorus Spectral RowSpectrum Modular

variable {M : ℕ} [NeZero M]

def vacuumWave (S : RowSpectrum Colour M) (f : Colour → ℝ) (t s : ℕ) :=
  ∑ i ∈ Modular.window S origin, ∑ b,
    (↑((S.line b).square (ringVacuum Colour M) ell ^ t * ‖S.spin f i b‖^2) : ℂ) *
      star (S.ratio i b ^ s)

def groundSignal (S : RowSpectrum Colour M) (f : Colour → ℝ) (A : ℝ)
    (t s : ℕ) (q : PairIndex M) :=
  if q.1 ∈ Modular.window S origin then signal S f A M t s q else 0

theorem groundSignal_sum {S : RowSpectrum Colour M} (h : IsolatedVacuum S)
    (f : Colour → ℝ) (A : ℝ) (t s : ℕ) :
    ∑ q, groundSignal S f A t s q =
      vacuumWave S f t s / (A:ℂ) * (growth Colour normalization M ^ (M+t) : ℝ) := by
  rw [Fintype.sum_prod_type,sum_comm,vacuumWave]
  conv_rhs => rw [sum_comm]
  simp only [groundSignal,Finset.sum_ite_mem,univ_inter,Finset.sum_div,Finset.sum_mul]
  refine sum_congr rfl fun b _ => sum_congr rfl fun i hi => ?_
  rw [signal,charge,strength,S.base_growth calibrated,S.base_growth calibrated,
    h.equal _ hi,one_mul,mul_pow,pow_add]
  push_cast
  ring

theorem groundSignal_cell (S : RowSpectrum Colour M) (f : Colour → ℝ) (A : ℝ)
    (t s : ℕ) (p : Label × Label) :
    ∑ q ∈ cell S p, groundSignal S f A t s q =
      if p.1 = origin then ∑ q ∈ cell S p, signal S f A M t s q else 0 := by
  rw [Finset.ite_sum_zero]
  refine sum_congr rfl fun q hq => ?_
  unfold groundSignal
  have h := (mem_product.mp hq).1
  simp only [show q.1 ∈ Modular.window S origin ↔ p.1 = origin from
    ⟨fun h' => ((mem_window _ _ _).mp h).unique ((mem_window _ _ _).mp h'),
    fun he => he ▸ h⟩]

variable {ι : Type*} {l : Filter ι} {n s t : ι → ℕ} [∀ i, NeZero (n i)]
  {S : ∀ i, RowSpectrum Colour (n i)} {A : ι → ℝ} {f : Colour → ℝ}
  {r θ u : ℝ} {W : ℕ → Weights}

theorem vacuum_growth_limit (hn : Tendsto n l atTop)
    (ht : Tendsto (fun i => (t i:ℝ)/n i) l (𝓝 (r/(2*π)))) :
    Tendsto (fun i => growth Colour normalization (n i) ^ (n i+t i)) l
      (𝓝 (exp ((2*π+r)/15))) := by
  have hπ := Real.pi_pos
  rw [show (2*π+r)/15 = (1+r/(2*π)) * (2*π/15) by field_simp]
  refine (((ht.const_add 1).mul (correction_limit.comp hn)).rexp).congr fun i => ?_
  have hp : (0:ℝ) < n i := by exact_mod_cast NeZero.pos _
  simp only [Function.comp_apply]
  rw [show (1+(t i:ℝ)/n i)*(n i*log (growth Colour normalization (n i))) =
    ((n i+t i:ℕ):ℝ)*log (growth Colour normalization (n i)) by push_cast;field_simp,
    Real.exp_nat_mul,Real.exp_log (growth_pos calibrated _)]

theorem Control.wave (h : Control W u) (hu : 0 ≤ u) (hu' : u < 8/3)
    (hr : 0 < r) (θ : ℝ) :
    ∑' b, (W 0 (origin,b):ℂ) * bareWave 1 (r/(2*π)) θ (origin,b) =
      ↑(W 0 (origin,⟨2,0,0⟩) * Thermal.cylinder (2/15) r θ) *
        (exp ((2*π+r)/15) : ℝ) := by
  obtain ⟨A,_,hp⟩ := h.profile hu hu'
  obtain ⟨B,_,he⟩ := h.pair hu hu'
  have h₀ := he 1 one_pos 0
  rw [h.spatial_sum hu _ (show 0 < ((1:ℝ):ℂ).re from one_pos) 0,cos_zero] at h₀
  have hx : ↑(A * axisProfile 1) = (↑(B * axisProfile 1):ℂ) := by
    rw [← (hp 1 one_pos).tsum_eq,Complex.ofReal_tsum]
    refine Eq.trans ?_ h₀
    exact tsum_congr fun a => by simp [timeTerm,kernel,energy_origin]
  have hab := mul_right_cancel₀ (profile_pos one_pos).ne' (Complex.ofReal_injective hx)
  have h₁ := he r hr θ
  rw [h.spatial_sum hu _ (show 0 < (r:ℂ).re from hr) (↑(2*π:ℝ))] at h₁
  rw [h.primary hp,hab,Thermal.cylinder,← h₁,← tsum_mul_right]
  refine tsum_congr fun b => ?_
  have ht := bareWave_eq (2*π) r θ (origin,b)
  rw [div_self (by positivity)] at ht
  rw [ht]
  ring

variable [l.NeBot]

theorem HasTable.wave_limit (h : HasTable l S f A (W 0)) (hw : Control W u)
    (hu : 0 ≤ u) (hu' : u < 8/3) (hn : Tendsto n l atTop)
    (ho : ∀ i, (S i).Orthonormal) (hA : ∀ᶠ i in l, 0 < A i)
    (ha : AxisBound l normalization f n A)
    (ht : Tendsto (fun i => (t i:ℝ)/n i) l (𝓝 (r/(2*π)))) (hr : 0 < r)
    (hs : Tendsto (fun i => (s i:ℝ)/n i) l (𝓝 (θ/(2*π)))) :
    Tendsto (fun i => vacuumWave (S i) f (t i) (s i) / (A i:ℂ)) l
      (𝓝 (↑(W 0 (origin,⟨2,0,0⟩) * Thermal.cylinder (2/15) r θ) : ℂ)) := by
  have hₙ : Tendsto (fun i => (n i:ℝ)/n i) l (𝓝 1) := by
    exact tendsto_const_nhds.congr fun i => (div_self (by exact_mod_cast NeZero.ne (n i))).symm
  have hy : 0 < r/(2*π) := by positivity
  let v := fun p : Label × Label => if p.1 = origin then
    (W 0 p:ℂ) * bareWave 1 (r/(2*π)) θ p else 0
  let g := fun i => groundSignal (S i) f (A i) (t i) (s i)
  have hg : ∀ᶠ i in l, ∀ p, ‖g i p‖ ≤ charge (S i) f (A i) (n i) (t i) p := by
    filter_upwards [hA] with i hi
    intro p
    simp only [g,groundSignal,apply_ite norm,norm_zero,signal_norm (S i) f hi]
    split
    · exact le_rfl
    exact charge_nonneg (S i) f hi _ _ _
  have hv (p) : Tendsto (fun i => ∑ q ∈ cell (S i) p, g i q) l (𝓝 (v p)) := by
    by_cases hp : p.1 = origin
    · simpa only [g,v,groundSignal_cell,ite_eq_left hp] using
        h.signal_limit hA hn hₙ one_pos ht hy hs p
    simp only [g,v,groundSignal_cell,ite_eq_right hp]
    exact tendsto_const_nhds
  obtain ⟨hv',hx⟩ := packed_limit hn ho hA ha hₙ one_pos ht hy g v hg hv
  rw [hv'.tsum_prod,tsum_eq_single origin] at hx
  · simp only [v,ite_true] at hx
    rw [hw.wave hu hu' hr θ] at hx
    have he : (↑(exp ((2*π+r)/15)):ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos _).ne'
    have hd := hx.div ((Complex.continuous_ofReal.tendsto _).comp
      (vacuum_growth_limit hn ht)) he
    rw [mul_div_cancel_right₀ _ he] at hd
    refine hd.congr' ?_
    filter_upwards [hn.eventually square_gap] with i hi
    have hi' : (↑(growth Colour normalization (n i) ^ (n i+t i)):ℂ) ≠ 0 := by
      exact_mod_cast (pow_pos (growth_pos calibrated _) _).ne'
    simp only [Pi.div_apply,Function.comp_apply,g,groundSignal_sum (hi _),mul_div_cancel_right₀ _ hi']
  · intro b hb
    simp [v,hb]

end Quench.Potts.Three.Magnetic

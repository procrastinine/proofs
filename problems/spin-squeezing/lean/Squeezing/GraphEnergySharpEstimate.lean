module

public import Squeezing.GraphEnergySharpPressure
public import Squeezing.GraphEnergySharpFlat
public import Squeezing.SharpPressureComponent

@[expose] public section

/-!
# Combining spectral estimates for different spatial couplings

We retain a separate family of large nonuniform modes for each matrix.
Their union has a Bessel bound given by the number of matrices, and all
uniform terms share a single spatial mode.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Sharp
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal MeanField
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace

open SharpPressure (shortfall)
variable {N : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] {G H σ : Op N}
  {v : ι → Fin N → ℝ} {w : κ → Fin N → ℝ} {L K D M q u a b F F' R R' E E' : ℝ}
  {g h : Op N → ℝ}

def fluctuations (σ : Op N) (v : ι → Fin N → ℝ) :=
  total (fun A => fluct σ A v)

theorem fluctuations_nonneg (d : Density σ) (v : ι → Fin N → ℝ) :
    0 ≤ fluctuations σ v := by
  rw [fluctuations,total]
  exact add_nonneg (add_nonneg (fluct_nonneg d x_axis v) (fluct_nonneg d y_axis v))
    (fluct_nonneg d z_axis v)

theorem fluctuations_append (σ : Op N) (v : ι → Fin N → ℝ) (w : κ → Fin N → ℝ) :
    fluctuations σ (Sum.elim v w) = fluctuations σ v + fluctuations σ w := by
  simp only [fluctuations,total,fluct_append]
  ring

/-- The sum of nonuniform mode counts costs at most 128² times F. -/
def Estimate (G : Op N) (g : Op N → ℝ) (u D a R L E F : ℝ) : Prop :=
  ∃ ι : Type, ∃ _inst : Fintype ι, ∃ v : ι → Fin N → ℝ, Frame v L ∧
    (∀ i, ∑ j, v i j = 0) ∧ (Fintype.card ι:ℝ) ≤ 128^2*F ∧
    ∀ σ : Op N, ∀ d : Density σ, mean σ G ≤ g σ + a*shortfall d (u/2) + E +
      R*fluctuations σ (flat N) + D*fluctuations σ v

theorem Estimate.add (hg : Estimate G g u D a R L E F) (hh : Estimate H h u D b R' K E' F') :
    Estimate (G+H) (fun σ => g σ + h σ) u D (a+b) (R+R') (L+K) (E+E') (F+F') := by
  obtain ⟨ι,_,v,hv,hz,hn,hc⟩ := hg
  obtain ⟨κ,_,w,hw,hy,hm,hd⟩ := hh
  refine ⟨ι ⊕ κ,inferInstance,Sum.elim v w,hv.append hw,?_,?_,?_⟩
  · rintro (i|i)
    · exact hz i
    exact hy i
  · rw [Fintype.card_sum,Nat.cast_add]
    linarith only [hn,hm]
  intro σ d
  rw [mean_add,fluctuations_append]
  linarith only [hc σ d,hd σ d]

def stiffness (ι : Type) (b : ℝ) : Unit ⊕ ι → ℝ := Sum.elim (fun _ => 0) (fun _ => b)

theorem join_budget (hv : Frame v L) (hn : 0 < N) (hz : ∀ i, ∑ j, v i j = 0)
    (hb : 0 ≤ b) {δ : ℝ} (hδ : b*(1+L) ≤ δ) :
    Budget (Sum.elim (flat N) v) (stiffness ι b) δ := by
  refine ⟨⟨1+L,b,(flat_frame hn).append hv,hb,hδ,?_⟩,?_⟩
  · rintro (i|i)
    · exact hb
    exact le_rfl
  rintro (i|i) hi
  · exact False.elim (lt_irrefl (0:ℝ) hi)
  exact hz i

omit [Fintype ι] in
theorem stiffness_bounds (ι : Type) (hb : 0 ≤ b) (hu : b ≤ 1) (i : Unit ⊕ ι) :
    0 ≤ stiffness ι b i ∧ stiffness ι b i ≤ 1 := by
  rcases i with i|i
  · exact ⟨le_rfl,zero_le_one⟩
  exact ⟨hb,hu⟩

theorem record_sum (ι : Type) [Fintype ι] (hn : 0 < N) (hb : 0 < b) :
    (∑ i, -Real.log (max (stiffness ι b i) (N:ℝ)⁻¹)) ≤
      Real.log N + (Fintype.card ι:ℝ)*|Real.log b| := by
  have hn' : (0:ℝ) < (N:ℝ)⁻¹ := by positivity
  rw [Fintype.sum_sum_type,Fintype.sum_unique]
  simp only [stiffness,Sum.elim_inl,Sum.elim_inr,max_eq_right hn'.le,
    Real.log_inv,neg_neg,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left
    (by linarith only [Real.log_le_log hb (le_max_left b (N:ℝ)⁻¹),
      neg_le_abs (Real.log b)]) (Nat.cast_nonneg _))

/-- The gap in the classical score can be spent on an arbitrary such family. -/
def Stability (g : Op N → ℝ) (u δ q : ℝ) : Prop :=
  ∀ ⦃ι : Type⦄ [Fintype ι] ⦃v : ι → Fin N → ℝ⦄ ⦃k : ι → ℝ⦄, Budget v k δ →
    ∀ σ : Op N, ∀ d : Density σ, d.entropy + shortfall d (u/2) + g σ ≤
      q - total (fun A => charge σ A v k)

def overhead (D M L E F b : ℝ) (N : ℕ) :=
  E + (18 + 3*M + (32*(1+L)+7)*D)*(1+128^2*F) +
    3/2*(Real.log N + 128^2*F*|Real.log b|)

theorem Estimate.capped (h : Estimate G g u D 1 R L E F)
    {δ : ℝ} (hc : Stability g u δ q) (hn : 0 < N) (hb : 0 < b) (hu : b ≤ 1)
    (hδ : b*(1+L) ≤ δ) (hD : 1 ≤ D) (hl : 0 ≤ L) (hr : R ≤ D) (hm : 0 ≤ M)
    (hg : G.toLinearMap.IsSymmetric) (hcost : Cost G M) :
    Capped G (q + overhead D M L E F b N) := by
  obtain ⟨ι,_,v,hv,hz,hf,he⟩ := h
  have hh : Envelope G (Sum.elim (flat N) v) (stiffness ι b) D (q+E) := by
    intro σ d
    change _ ≤ _ + D*fluctuations σ (Sum.elim (flat N) v)
    rw [fluctuations_append]
    linarith only [hc (join_budget hv hn hz hb.le hδ) σ d,he σ d,
      mul_le_mul_of_nonneg_right hr (fluctuations_nonneg d (flat N))]
  have hp := hh.capped ((flat_frame hn).append hv) hn (stiffness_bounds ι hb.le hu)
    hD (by positivity) hg hcost
  intro σ d
  have ht := hp σ d
  rw [Fintype.card_sum,Fintype.card_unit,Nat.cast_add,Nat.cast_one] at ht
  unfold overhead
  linarith only [ht,record_sum ι hn hb,
    mul_le_mul_of_nonneg_right hf (abs_nonneg (Real.log b)),
    mul_le_mul_of_nonneg_left hf (by positivity : 0 ≤ 18+3*M+(32*(1+L)+7)*D)]

end Squeezing.GraphEnergy.Sharp

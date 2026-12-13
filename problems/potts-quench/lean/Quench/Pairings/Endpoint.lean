module

public import Quench.Pairings.Projection
public import Quench.Bethe.Bulk

/-!
# The antiperiodic energy at a vanishing loop weight
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Bethe.Pairings

open Four Matrix Real Set FK.Network.Fourier
open scoped Classical

variable {n : ℕ} [NeZero n] {c e b : ℝ}

theorem left_limit (n : ℕ) [NeZero n] :
    ∃ b : ℝ, Tendsto (fun c : ℝ => candidate n (0,c)) (𝓝[<] (1/2)) (𝓝 b) := by
  let f := fun t => candidate n (0,max 0 t)
  have hp {t : ℝ} (ht : t ∈ Set.Iio (1/2:ℝ)) : |max 0 t| < 1/2 := by
    rw [abs_of_nonneg (le_max_left _ _)]
    exact max_lt (by norm_num) ht
  have hm : AntitoneOn f (Set.Iio (1/2)) := by
    intro x hx y hy h
    exact compare n (hp hx) (hp hy) (kernel_mono (le_max_left _ _) (max_le_max le_rfl h)
      ((le_abs_self _).trans (hp hy).le))
  have hlow : BddBelow (f '' Set.Iio (1/2)) := by
    refine ⟨0,?_⟩
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨u,hu,he⟩ := kernel_eigen n (hp hx)
    exact (abs_nonneg _).trans ((kernel_positive n (hp hx)).bound
      (kernel_pos (hp hx)) (fun _ _ => le_rfl) hu he)
  refine ⟨_,(hm.tendsto_nhdsLT hlow).congr' ?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (by norm_num : (0:ℝ)<1/2))] with t ht
  exact congrArg (fun t => candidate n (0,t)) (max_eq_right (le_of_lt ht))

theorem endpoint_upper (hb : Tendsto (fun c : ℝ => candidate n (0,c)) (𝓝[<] (1/2)) (𝓝 b)) :
    2*(n:ℝ)-2*b ∈ realLevels (arrowChain n 1) := by
  have hclosed := Perron.closed_eigenvectors
    (M := fun p : ℝ × ℂ => B n 0 p.1) (e := Prod.snd)
    (fun i j => (B_continuous i j).comp continuous_fst) continuous_snd
    (P := fun _ => True) (by simp) (fun _ _ _ _ => trivial)
  have hc := hclosed.mem_of_tendsto
    ((tendsto_id.mono_left (nhdsWithin_le_nhds (s := Set.Iio (1/2)))).prodMk_nhds
      (Complex.continuous_ofReal.continuousAt.tendsto.comp hb)) (by
        filter_upwards [eventually_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
          (lt_mem_nhds (by norm_num : -(1/2:ℝ)<1/2))] with c hc hl
        obtain ⟨w,hw,h⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr
          (candidate_det n (γ := 0) le_rfl (by positivity) (c := c) (abs_lt.mpr ⟨hl,hc⟩))
        rw [sub_mulVec,smul_mulVec,one_mulVec,sub_eq_zero] at h
        exact ⟨w,hw,trivial,h⟩)
  obtain ⟨w,hw,_,h⟩ := hc
  change B n 0 (1/2) *ᵥ w = (b:ℂ) • w at h
  rw [B_half,cos_zero] at h
  obtain ⟨x,hx,hx'⟩ := real_part hw h
  exact in_levels hx hx'

/-- The inequality in the other direction uses only the nonzero
overlap with a single matching at the endpoint. Irreducibility at
zero loop weight is unnecessary. -/
theorem endpoint_least (hb : Tendsto (fun c : ℝ => candidate n (0,c)) (𝓝[<] (1/2)) (𝓝 b)) :
    IsLeast (realLevels (arrowChain n 1)) (2*(n:ℝ)-2*b) := by
  obtain ⟨e,w,he,hw,h⟩ := half_vector n
  obtain ⟨x,hx,hx'⟩ := project_real h hw
  have hu : (2*(n:ℝ)-e)/2 ≤ b := by
    apply ge_of_tendsto hb
    filter_upwards [eventually_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (lt_mem_nhds (by norm_num : (0:ℝ)<1/2))] with c hc hl
    have hp : |c| < 1/2 := by rwa [abs_of_pos hl]
    exact (le_abs_self _).trans ((kernel_positive n hp).bound kernel_half
      (kernel_mono hl.le hc.le le_rfl) hx hx')
  have hy : e ≤ 2*(n:ℝ)-2*b := he.2 (endpoint_upper hb)
  rwa [show 2*(n:ℝ)-2*b = e by linarith]

def edge (n : ℕ) : ℝ :=
  if _h : NeZero n then (left_limit n).choose else 0

theorem edge_limit (n : ℕ) [hn : NeZero n] :
    Tendsto (fun c : ℝ => candidate n (0,c)) (𝓝[<] (1/2)) (𝓝 (edge n)) := by
  rw [edge,dite_eq_left hn]
  exact (left_limit n).choose_spec

def value (n : ℕ) (c : ℝ) : ℝ :=
  if |c| < 1/2 then candidate n (0,c) else edge n

theorem continuous_value (n : ℕ) [NeZero n] :
    ContinuousOn (value n) (Set.Icc (-(1/2)) (1/2)) := by
  let g := fun t : ℝ => if t < 1/2 then candidate n (0,t) else edge n
  have h : ContinuousOn g (Set.Icc 0 (1/2)) := by
    intro t ht
    rcases ht.2.eq_or_lt with h|h
    · subst t
      have he : ContinuousWithinAt g (Set.Iio (1/2)) (1/2) := by
        unfold ContinuousWithinAt
        rw [show g (1/2) = edge n from ite_eq_right (lt_irrefl _)]
        exact (edge_limit n).congr' (eventually_mem_nhdsWithin.mono fun c hc =>
          (ite_eq_left hc).symm)
      apply (continuousWithinAt_insert_self.mpr he).mono
      intro x hx
      exact hx.2.eq_or_lt
    have hc : |t| < 1/2 := by rwa [abs_of_nonneg ht.1]
    apply ContinuousAt.continuousWithinAt
    apply (candidate_twist_analytic n le_rfl (by positivity) hc).continuousAt.congr_of_eventuallyEq
    exact (gt_mem_nhds h : Set.Iio (1/2) ∈ 𝓝 t).mono fun _ hx => ite_eq_left hx
  apply (h.comp continuous_abs.continuousOn
    (fun c hc => ⟨abs_nonneg c,abs_le.mpr hc⟩)).congr
  intro c _
  simp only [value,Function.comp_apply,g]
  split_ifs with hc
  · exact (candidate_abs n hc).symm
  rfl

theorem endpoints : Endpoints value := by
  filter_upwards with n
  intro h
  have h₀ : value n 0 = candidate n (0,0) := ite_eq_left (by norm_num)
  have h₁ : value n (1/2) = edge n := ite_eq_right (by norm_num)
  rw [h₀,h₁]
  exact ⟨periodic_level n,endpoint_least (edge_limit n)⟩

theorem filled : Branch (rational (1/2)) (rational 1) (smoothing (rational (1/2))) 1 value := by
  have h := branch_of_candidate (α := value) (γ := 0) le_rfl (by positivity) (by
    filter_upwards [eventually_gt_atTop 0] with n hn
    let : NeZero n := ⟨hn.ne'⟩
    exact ⟨continuous_value n,fun c hc => ite_eq_left hc⟩)
  simpa only [phaseDensity_zero,phaseP_zero,scaledSin_zero] using h
/-- Bulk energy per site, finite-size vacuum correction and first gap
of the periodic four-state ring. All couplings are one. -/
theorem four_energies :
    Potts.bulkEnergy Colour = 2-8*log 2 ∧
    Tendsto (fun n : ℕ => n*((n:ℝ)*(2-8*log 2) - (Potts.ringVacuum Colour n).energy))
      atTop (𝓝 (π^2/6)) ∧
    Tendsto (fun n : ℕ => n*(Potts.ringFirst Colour n - (Potts.ringVacuum Colour n).energy))
      atTop (𝓝 (π^2/4)) :=
  Four.constants isotropic_kernel filled endpoints isotropic_integral
end Quench.Bethe.Pairings
end

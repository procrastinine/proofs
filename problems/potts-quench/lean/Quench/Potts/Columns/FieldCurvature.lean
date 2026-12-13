module

public import Quench.Potts.Columns.FieldLength
public import Quench.Kubo.SiteSignal
public import Quench.Kubo.TraceDeriv

/-!
# Zero-field curvature and the static response at the source site
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts.Spatial.Field

open Heat Matrix
open scoped Classical
variable {C : Type*} [Fintype C] [DecidableEq C] {n m L j : ℕ}
    {β t s : ℝ}
local notation "X" => (Fin n → C)

variable [Nonempty C] [NeZero n] {f : C → ℝ}

def P (β r : ℝ) (n : ℕ) [NeZero n] (f : C → ℝ) (t : ℝ) :=
  Z β (t*r) (0 : Fin n) f

def slopeP (β r : ℝ) (n : ℕ) [NeZero n] (f : C → ℝ) (t : ℝ) :=
  trace (Twist.site 0 f * NormedSpace.exp (density β (t*r) (0 : Fin n) f)) * r

theorem P_zero (β r : ℝ) (n : ℕ) [NeZero n] (f : C → ℝ) :
    P β r n f 0 = Z₀ C β n := by rw [P,zero_mul,Z_zero]

theorem first (β r : ℝ) (n : ℕ) [NeZero n] (f : C → ℝ) (t : ℝ) :
    HasDerivAt (P β r n f) (slopeP β r n f t) t := by
  let A := β • ((n * bulkEnergy C) • (1 : Matrix (Fin n → C) (Fin n → C) ℝ) - H (finRotate n))
  have h := (Kubo.trace_exp_deriv_at A (Twist.site (0 : Fin n) f) (t*r)).comp t
    ((hasDerivAt_id' t).mul_const r)
  rw [one_mul] at h
  exact h

theorem second (hβ : 0 < β) (hf : ∑ i, f i = 0) (r : ℝ) (n : ℕ) [NeZero n] :
    HasDerivAt (slopeP β r n f)
      (Z₀ C β n * (timeMode (bulkEnergy C) β f 0 0 n).re * r^2) 0 := by
  let l := Kubo.localized β 0 f f n (0 : Fin n).val
  have hel (t : ℝ) :
      l (t * (r/β)) = Kubo.observe f 0 (NormedSpace.exp (density β (t*r) (0 : Fin n) f)) /
        P β r n f t := by
    have he : β * (t * (r/β)) = t*r := by field_simp
    dsimp only [l]
    rw [Kubo.localized_eq,Kubo.released_eq,Kubo.prepared,smul_add,smul_smul β (t * (r/β)),he]
    rfl
  have hl := Kubo.localized_deriv β 0 f f (0:Fin n)
  rw [← hl.deriv,Kubo.site_static hβ.le hf] at hl
  have hd : HasDerivAt l (β * (timeMode (bulkEnergy C) β f 0 0 n).re) (0 * (r/β)) := by
    rw [zero_mul]
    exact hl
  have h := ((hd.comp 0 ((hasDerivAt_id' (0:ℝ)).mul_const (r/β))).fun_mul
    (first β r n f 0)).mul_const r
  have h₀ : l (0 * (r/β)) = 0 := by
    rw [hel,zero_mul,density,zero_smul,add_zero]
    change Kubo.observe f 0 (Kubo.heatMatrix C n β) / _ = 0
    rw [Kubo.centred hf,zero_div]
  rw [zero_mul] at h₀
  simp only [Function.comp_def,h₀,P_zero,zero_mul,add_zero] at h
  have hpos : 0 < P β r n f 0 := by rw [P_zero];exact Kubo.partition_pos C n β
  refine (h.congr_deriv (by field_simp :
    β * (timeMode (bulkEnergy C) β f 0 0 n).re * (1 * (r/β)) * Z₀ C β n * r =
      Z₀ C β n * (timeMode (bulkEnergy C) β f 0 0 n).re * r^2)).congr_of_eventuallyEq ?_
  filter_upwards [(first β r n f 0).continuousAt.eventually (lt_mem_nhds hpos)] with t ht
  simp only [slopeP,hel,Kubo.observe_zero,div_mul_cancel₀ _ (ne_of_gt ht)]

end Quench.Potts.Spatial.Field
end

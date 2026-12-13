module

public import Kpz.Profile.WaveSquareRelative
public import Kpz.Profile.WaveSquarePlanes
public import Kpz.Profile.WaveSquareSampling

/-!
# Reading off an angle inside a variable subspace

For each fixed outer configuration a smaller unitary group acts inside
the two frames' common ambient space. Its Haar average has the same law
for all such configurations, including when the starting frames are
chosen separately at every configuration.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix
open scoped Matrix.Norms.L2Operator

namespace Kpz.Profile.UniformColour.Certificate.Square.Rotation

variable {d n p r m : ℕ} {f : Matrix (Fin n) (Fin p) ℂ → ℝ}

def angle (hn : n ≤ d) (hp : p ≤ d) (f : Matrix (Fin n) (Fin p) ℂ → ℝ)
    (L : Group d) : ℝ := f (overlap (Angular.frame hn) (Angular.frame hp) L)

lemma measurable_angle (hn : n ≤ d) (hp : p ≤ d)
    (hf : Measurable (fun t : Fin n → Fin p → ℂ => f (Matrix.of t))) :
    Measurable (angle hn hp f) := hf.comp (entries_overlap _ _)

theorem random_on (hn : n ≤ d) (hp : p ≤ d)
    (hf : Measurable (fun t : Fin n → Fin p → ℂ => f (Matrix.of t)))
    {g : Group r → ℝ} (hg : Measurable g) (J : Group d → Group r) (hj : Continuous J)
    (hi : ∀ᵐ K ∂haar r, ∃ (W : Matrix (Fin d) (Fin n) ℂ) (V : Matrix (Fin d) (Fin p) ℂ),
      Wᴴ * W = 1 ∧ Vᴴ * V = 1 ∧ ∀ L, g (J L * K) = f (overlap W V L)) :
    IdentDistrib g (angle hn hp f) (haar r) (haar d) := by
  have hm : Measurable (fun z : Group r × Group d => g (J z.2 * z.1)) :=
    hg.comp ((hj.comp continuous_snd).mul continuous_fst).measurable
  refine ⟨hg.aemeasurable,(measurable_angle hn hp hf).aemeasurable,map_average (ν:=haar d) hm ?_ ?_⟩
  · intro L
    change (haar r).map (g ∘ (J L * ·)) = _
    rw [← Measure.map_map hg (by fun_prop),map_mul_left_eq_self]
  filter_upwards [hi] with K hK
  obtain ⟨W,V,hw,hv,he⟩ := hK
  rw [funext he]
  let F := fun t : Fin n → Fin p → ℂ => f (Matrix.of t)
  change (haar d).map (F ∘ entries (overlap W V)) =
    (haar d).map (F ∘ entries (overlap (Angular.frame hn) (Angular.frame hp)))
  rw [← Measure.map_map hf (entries_overlap W V),← Measure.map_map hf (entries_overlap _ _),
    intrinsic hw hv (Angular.frame_iso hn) (Angular.frame_iso hp)]

theorem condition_right {g : Group m → ℝ} {Y : Group d → ℝ}
    (hg : Measurable g) (hy : Measurable Y) (J : Group r → Group m) (hj : Continuous J)
    (hi : ∀ᵐ G ∂haar m, IdentDistrib (fun K => g (G * J K)) Y (haar r) (haar d)) :
    IdentDistrib g Y (haar m) (haar d) := by
  have hm : Measurable (fun z : Group m × Group r => g (z.1 * J z.2)) :=
    hg.comp (continuous_fst.mul (hj.comp continuous_snd)).measurable
  refine ⟨hg.aemeasurable,hy.aemeasurable,map_average hm ?_ (hi.mono fun _ h => h.map_eq)⟩
  intro K
  change (haar m).map (g ∘ (· * J K)) = _
  rw [← Measure.map_map hg (by fun_prop),map_mul_right_eq_self]

lemma measurable_norm_entry :
    Measurable (fun t : Fin n → Fin p → ℂ => ‖Matrix.of t‖) :=
  (continuous_matrixOf.mpr continuous_id).norm.measurable

lemma measurable_dual_entry :
    Measurable (fun t : Fin n → Fin p → ℂ => ‖dual (Matrix.of t)‖) :=
  dual_norm (continuous_matrixOf.mpr continuous_id)

end Kpz.Profile.UniformColour.Certificate.Square.Rotation

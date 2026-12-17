import Kpz.ThermalCorrected.ResponseSize
import Kpz.ThermalTransport.Laws

/-!
# The three thermal powers from approximate transport on finite boxes

The lower bound uses one large transported spin at a time. The proof
works for a reducible physical site and requires no convergence of
an auxiliary matrix at any fixed register size.
-/

noncomputable section

open MeasureTheory Filter Set Kpz.ThermalCurrent
open scoped Topology InnerProductSpace ENNReal

namespace Kpz.ThermalTransport

open timeSum
variable {X : Spectrum}

/-- A single row with a static overlap. Both currents are compared with
the physical correlation only through the chosen observation time. -/
def FiniteResponse (X : Spectrum) : Prop :=
  ∃ A B D r : ℝ, 0 < A ∧ 0 < B ∧ 0 < D ∧ 0 < r ∧
    ∀ᶠ s : ℕ in atTop, ∀ T : ℝ, 1 ≤ T → T ≤ (s:ℝ)^3 →
    ∀ k : ℝ, |k| *(s:ℝ)^2 ≤ r →
    ∃ (F : Realization (X.I k)) (R : Probe F T D) (W : Transported R),
      Close T D R.V W.z F.V F.x ∧ ‖W.b‖ ≤ B*(s:ℝ)^2 ∧
      A*s ≤ ‖⟪R.x,W.b⟫_ℂ‖

lemma projection_power (h : UpperArc X.currentMass) {a : ℝ} (ha : 0 < a) (ha' : a < 1/3) :
    ∃ M : ℝ, 0 < M ∧ ∀ k, ∀ F : Realization (X.I k), ∀ w : ℝ, 0 < w →
      ‖F.P (Icc (-w) w) F.x‖ ≤ M*w^a := by
  obtain ⟨M,hM,hm⟩ := X.currentMass_bound h (a:=2*a) (by positivity) (by linarith)
  refine ⟨Real.sqrt M,by positivity,fun k F w hw => le_of_sq_le_sq ?_ (by positivity)⟩
  rw [← mass_of_projection F,mul_pow,Real.sq_sqrt hM.le,← Real.rpow_two (w^a),
    ← Real.rpow_mul hw.le,mul_comm a]
  exact hm k w hw

namespace FiniteResponse

theorem lower (h : FiniteResponse X) (hu : UpperArc X.currentMass) :
    LowerArc X.currentMass := by
  intro δ hδ
  let η := min δ (1/6)
  let a := 1/3 - η/12
  have he : 0 < η := lt_min hδ (by norm_num)
  have he' : η ≤ 1/6 := min_le_right ..
  have ha : 0 < a := by unfold a; linarith
  have ha' : a < 1/3 := by unfold a; linarith
  have ha₁ : a < 1/2 := by linarith
  obtain ⟨A,B,D,r,hA,hB,hD,hr,hF⟩ := h
  obtain ⟨s₀,hs₀⟩ := eventually_atTop.1 hF
  obtain ⟨M,hM,hm⟩ := projection_power hu ha ha'
  let C := shellCost M a
  let E := shortCost (growthCost M D a) a
  let c := min (r/4) ((A/(2*B))^2/4)
  have hC : 0 < C := shellCost_pos hM (by linarith)
  have hc : 0 < c := by unfold c; positivity
  have hsize := sizes (E:=E) he he' (show a = _ from rfl) hA hB hC hD s₀
  obtain ⟨u,h₀,h₁⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hsize
  refine ⟨c,min u 1,hc,lt_min h₀ one_pos,fun k w hw hw₀ hk => ?_⟩
  obtain ⟨s,T,hs,hs',ht,ht',hf,hp,hh⟩ := h₁ ⟨hw,(le_min_iff.mp hw₀).1⟩
  have hs₀' : (0:ℝ) < s := by exact_mod_cast hs'
  have ht₀ := zero_lt_one.trans_le ht
  have hw' : w^(2/3+2*δ) ≤ w^(2*(1/3+η)) :=
    Real.rpow_le_rpow_of_exponent_ge hw (le_min_iff.mp hw₀).2
      (by linarith [show η ≤ δ from min_le_left ..])
  have hkr : |k| *(s:ℝ)^2 ≤ r := by
    have hm' : |k| ≤ r/4*w^(2*(1/3+η)) :=
      hk.trans (mul_le_mul (min_le_left ..) hw' (by positivity) (by positivity))
    calc
      _ ≤ (r/4*w^(2*(1/3+η)))*(s:ℝ)^2 := by gcongr
      _ = r/4*((s:ℝ)^2*w^(2*(1/3+η))) := by ring
      _ ≤ r := by linarith [mul_le_mul_of_nonneg_left hf hr.le]
  obtain ⟨F,R,W,hz,hb,ho⟩ := hs₀ s hs T ht ht' k hkr
  have hg := W.pair hD.le ht hz hM ha.le ha₁ (hm k F) hw
  let m := ‖F.P (Icc (-w) w) F.x‖
  have hp' : A*s ≤ (T*m+(C*w^(a-1)+D))*(B*(s:ℝ)^2)/T + E*T^(1-2*a) := by
    rw [← add_assoc]
    apply (ho.trans hg).trans
    gcongr
  rw [mass_of_projection F]
  exact (mul_le_mul (min_le_right ..) hw' (by positivity) (by positivity)).trans
    (positive_mass hs₀' ht₀ hA hB (by positivity) hh hp hf hp')

theorem arcs (h : FiniteResponse X) (hu : FiniteErasure X) : Arcs X.currentMass :=
  ⟨hu.upper,h.lower hu.upper⟩

theorem laws (h : FiniteResponse X) (hu : FiniteErasure X)
    {Y : Correlation} (hf : Y.HasTransform X.S) : Laws X Y :=
  Kpz.ThermalTransport.laws hf (h.arcs hu)

end FiniteResponse
end Kpz.ThermalTransport

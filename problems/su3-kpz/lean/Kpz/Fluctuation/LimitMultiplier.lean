import Kpz.Fluctuation.RowContinuity
import Kpz.Fluctuation.Exponential

/-!
# Spectral multipliers and their limiting operators

A multiplier on the charge spectrum specifies a sequence of vectors. To
identify its limit one has to keep track of its action on representatives
through sums, products and norm convergence.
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

open MeasureTheory ProbabilityTheory Kpz.Transport Kpz.Fibre Kpz.Profile.Cut
open scoped ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω}
  {q Q : Mat (Fin d)} {D : ChargeSpectrum Q κ} {f g : ℕ → ℝ × Ω → ℂ}
  {X Y Z : ℕ → Hs d}

open Kpz.Profile.Gauge Kpz.Profile.Gauge.Shear Contact Contact.Scales Optical Scatter.Cell
open Kpz.ZeroMomentum


open NormedSpace
variable {A B : Operator d}

def Acts (D : ChargeSpectrum Q κ) (f : ℕ → ℝ × Ω → ℂ) (A : Operator d) : Prop :=
  ∀ X, Inside D X → ∀ hX : Strong X,
    ∃ Y, Inside D Y ∧ Multiplies D f X Y ∧ ∃ hY : Strong Y, hY.vec = A hX.vec

namespace Acts

lemma preserves (h : Acts D f A) : Preserves D f := by
  intro X hx hX
  obtain ⟨Y,hy,he,hY,_⟩ := h X hx hX
  exact ⟨Y,hy,hY,he⟩

lemma const (D : ChargeSpectrum Q κ) (c : ℂ) :
    Acts D (fun _ _ => c) (c • 1) := by
  intro X hx hX
  exact ⟨_,fun N => D.space.smul_mem c (hx N),Multiplies.const D X c,
    hX.smul c,hX.vec_smul c⟩

lemma add (hf : Acts D f A) (hg : Acts D g B) :
    Acts D (fun N p => f N p + g N p) (A + B) := by
  intro X hx hX
  obtain ⟨Y,hy,he,hY,h₁⟩ := hf X hx hX
  obtain ⟨Z,hz,hh,hZ,h₂⟩ := hg X hx hX
  refine ⟨_,fun N => D.space.add_mem (hy N) (hz N),Multiplies.add he hh,hY.add hZ,?_⟩
  rw [hY.vec_add hZ,h₁,h₂]
  rfl

lemma mul (hf : Acts D f A) (hg : Acts D g B) :
    Acts D (fun N p => f N p * g N p) (A * B) := by
  intro X hx hX
  obtain ⟨Y,hy,he,hY,h₁⟩ := hg X hx hX
  obtain ⟨Z,hz,hh,hZ,h₂⟩ := hf Y hy hY
  refine ⟨Z,hz,Multiplies.mul hh he,hZ,?_⟩
  rw [h₂,h₁]
  rfl

lemma smul (hf : Acts D f A) (c : ℂ) : Acts D (fun N p => c * f N p) (c • A) := by
  simpa only [smul_mul_assoc, one_mul] using (Acts.const D c).mul hf

lemma pow (hf : Acts D f A) (k : ℕ) : Acts D (fun N p => f N p ^ k) (A ^ k) := by
  induction k with
  | zero => simpa only [pow_zero,one_smul] using Acts.const D 1
  | succ k h => simp only [pow_succ]; exact h.mul hf

lemma sum {ι : Type*} (s : Finset ι) {F : ι → ℕ → ℝ × Ω → ℂ} {V : ι → Operator d}
    (hf : ∀ i ∈ s, Acts D (F i) (V i)) :
    Acts D (fun N p => ∑ i ∈ s, F i N p) (∑ i ∈ s, V i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [sum_empty,zero_smul] using Acts.const D 0
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (hf i (mem_insert_self _ _)).add (ih fun j hj => hf j (mem_insert_of_mem hj))

lemma congr (hf : Acts D f A) (he : ∀ N p, f N p = g N p) : Acts D g A :=
  (funext fun N => funext (he N) : f = g) ▸ hf

lemma compare (hf : Acts D f A) (hx : Inside D X) (hX : Strong X)
    (hy : Inside D Y) (hY : Strong Y) (hg : Multiplies D g X Y)
    {δ : ℝ} (hδ : ∀ N p, ‖g N p - f N p‖ ≤ δ) :
    ‖hY.vec - A hX.vec‖ ≤ δ * ‖hX.vec‖ := by
  obtain ⟨Z,hz,he,hZ,h₁⟩ := hf X hx hX
  rw [← h₁]
  refine le_of_tendsto_of_tendsto (hY.vec_distance hZ) (hX.vec_norm.const_mul δ)
    (.of_forall fun N => ?_)
  simpa only [coefficient_norm (hx N)] using multiplier_distance hy hz hg he N (hδ N)

lemma identify (hf : Acts D f A) (hx : Inside D X) (hX : Strong X)
    (hy : Inside D Y) (hY : Strong Y) (hg : Multiplies D f X Y) :
    hY.vec = A hX.vec := by
  have h := hf.compare hx hX hy hY hg (δ:=0) (fun _ _ => by simp)
  exact sub_eq_zero.mp (by simpa using h)

end Acts


theorem Acts.exp (hf : Acts D f A) (hp : Preserves D (fun N p => Complex.exp (f N p)))
    {b : ℝ} (hb : ∀ N p, ‖f N p‖ ≤ b) :
    Acts D (fun N p => Complex.exp (f N p)) (NormedSpace.exp A) := by
  intro X hx hX
  obtain ⟨Y,hy,hY,hg⟩ := hp X hx hX
  refine ⟨Y,hy,hg,hY,?_⟩
  let err := fun j : ℕ => ‖(j.factorial:ℂ)⁻¹ • (b:ℂ)^j‖
  let F := fun j : ℕ => (j.factorial:ℂ)⁻¹ • A^j
  have hs : Tendsto (fun k => ∑ j ∈ range k, F j) atTop (𝓝 (NormedSpace.exp A)) := by
    rw [exp_eq_tsum ℂ]
    exact (norm_expSeries_summable' (𝕂 := ℂ) A).of_norm.hasSum.tendsto_sum_nat
  have ht := ((ContinuousLinearMap.apply ℂ (Space d) hX.vec).continuous.tendsto _).comp hs
  have he := (tendsto_sum_nat_add err).mul_const ‖hX.vec‖
  rw [zero_mul] at he
  apply sub_eq_zero.mp
  apply norm_le_zero_iff.mp
  refine le_of_tendsto_of_tendsto
    ((tendsto_const_nhds (x:=hY.vec)).sub ht).norm he (.of_forall fun k => ?_)
  have hk := Acts.sum (range k) (V:=F) (F:=fun j N p => (j.factorial:ℂ)⁻¹ * f N p^j)
    (fun j _ => (hf.pow j).smul _)
  refine hk.compare hx hX hy hY hg (fun N p => ?_)
  rw [Complex.exp_eq_exp_ℂ]
  exact exp_tail (hb N p) k


end Kpz.Fluctuation

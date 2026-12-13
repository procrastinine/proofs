import Kpz.Profile.JetRealization
import Kpz.Profile.JetChord

/-!
# The two pairs of neighbours of a real row

We use the same convex combination for the imaginary parts and the
mean squared changes of the four neighbouring rows. Boundary rows
have value one and hence a vanishing imaginary part.
-/
noncomputable section
open Real Filter Set MeasureTheory ProbabilityTheory Matrix
open scoped ComplexConjugate Topology
namespace Kpz.Profile.Cut
open Kpz.LaxFamily Scatter.Cell Kpz.Fibre Kpz.Transport Kpz.ZeroMomentum
namespace Jet
open Scatter Scatter.RectangleModule
variable {d : ℕ}

def mix (i : RowIndex d) (f : ℕ → ℕ → ℝ) :=
  let a := height i.1
  let s := i.2+1
  interpolate (verticalWeight d a s) (f a (s-1)+f a (s+1)) (f (a-1) s+f (a+1) s)

lemma weight_eq (i : RowIndex d) :
    verticalWeight d (height i.1) (i.2+1) = branch d (height i.1) ((i.2:ℝ)+1) := by
  unfold verticalWeight branch
  push_cast
  rfl

lemma weight_mem (i : RowIndex d) :
    verticalWeight d (height i.1) (i.2+1) ∈ Icc (0:ℝ) 1 := by
  rw [weight_eq]
  exact Ico_subset_Icc_self (probability _ _)

lemma weight_cost (i : RowIndex d) :
    verticalWeight d (height i.1) (i.2+1)*((i.2:ℝ)+1)^2 ≤ (d:ℝ)^2 := by
  have ha := height_lt i.1
  have hap : 1 ≤ (height i.1:ℝ) := by exact_mod_cast height_pos i.1
  have had : (height i.1:ℝ) ≤ d := by exact_mod_cast ha.le
  have hp : 0 < (i.2:ℝ)+1+d-height i.1 := by linarith [Nat.cast_nonneg (α := ℝ) i.2]
  rw [weight_eq,branch,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  calc
    _ ≤ ((d:ℝ)*d)*(((i.2:ℝ)+1+height i.1)*((i.2:ℝ)+1+d-height i.1)) := by
      rw [sq]
      gcongr <;> linarith [Nat.cast_nonneg (α := ℝ) (height i.1)]
    _ = _ := by ring

lemma mix_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (i : RowIndex d) {g : Ω → ℕ → ℕ → ℝ}
    (hi : ∀ a s, Integrable (fun z => g z a s) μ) :
    Integrable (fun z => mix i (g z)) μ ∧
    (∫ z, mix i (g z) ∂μ) = mix i (fun a s => ∫ z, g z a s ∂μ) := by
  have hl := (hi (height i.1) (i.2+1-1)).add (hi (height i.1) (i.2+1+1))
  have hv := (hi (height i.1-1) (i.2+1)).add (hi (height i.1+1) (i.2+1))
  unfold mix interpolate
  refine ⟨(hl.const_mul _).add (hv.const_mul _),?_⟩
  dsimp only
  rw [integral_add (Integrable.const_mul (f := fun z => g z (height i.1) (i.2+1-1) + g z (height i.1) (i.2+1+1)) hl _) (Integrable.const_mul (f := fun z => g z (height i.1-1) (i.2+1) + g z (height i.1+1) (i.2+1)) hv _),integral_const_mul,integral_const_mul,
    integral_add (hi _ _) (hi _ _),integral_add (hi _ _) (hi _ _)]

lemma mix_test {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (Z : Test Ω) (i : RowIndex d) {g : Ω → ℕ → ℕ → ℝ}
    (hi : ∀ a s, Integrable (fun z => g z a s) μ) :
    Integrable (fun z => Z.z z * mix i (g z)) μ ∧
    (∫ z, Z.z z * mix i (g z) ∂μ) = mix i (fun a s => ∫ z, Z.z z * g z a s ∂μ) := by
  refine ⟨Z.integrable (mix_integral i hi).1,?_⟩
  refine Eq.trans ?_ (mix_integral i (g := fun z a s => Z.z z * g z a s)
    (fun a s => Z.integrable (hi a s))).2
  apply integral_congr_ae
  filter_upwards with z
  unfold mix interpolate
  ring

theorem mix_outward (p : Response d) (i : RowIndex d) (u : ℝ) (f : ℕ → ℕ → ℝ)
    (h₀ : ∀ s, f 0 s = 0) (hd : ∀ s, f d s = 0) (hs : ∀ a, f a 0 = 0)
    (hin : ∀ j : RowIndex d, f (height j.1) (j.2+1) = p.p j u) :
    mix i f = p.outward i.1 i.2 u := by
  rcases i with ⟨a,n⟩
  have hprev : f (height a) n = previous (fun m => p.p (a,m) u) n := by
    cases n with
    | zero => exact hs _
    | succ m => exact hin (a,m)
  have hnext : f (height a) (n+1+1) = p.p (a,n+1) u := hin (a,n+1)
  have hv := Cauchy.neighbour_sum a (fun r => f ⌊r⌋₊ (n+1))
    (by simpa only [Nat.floor_zero] using h₀ (n+1)) (by simpa using hd (n+1))
  have hm : (height a:ℝ)-1 = ((height a-1:ℕ):ℝ) := by
    rw [Nat.cast_sub (height_pos a),Nat.cast_one]
  have hp : (height a:ℝ)+1 = ((height a+1:ℕ):ℝ) := by simp
  simp only [hm,hp,Nat.floor_natCast] at hv
  unfold mix interpolate Response.outward lateral
  dsimp only
  rw [show verticalWeight d (height a) (n+1) = branch d (height a) ((n:ℝ)+1) from weight_eq (a,n),
    Nat.add_sub_cancel,hprev,hnext,add_comm (previous _ _),←hv,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro b _
  rw [show f (height b) (n+1) = p.p (b,n) u from hin (b,n),vertical]
  simp only [or_comm (a := b.val+1 = a.val),mul_ite,ite_mul,mul_zero,zero_mul]

end Jet
end Kpz.Profile.Cut

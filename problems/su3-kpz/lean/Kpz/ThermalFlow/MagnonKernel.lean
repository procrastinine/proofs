import Kpz.YangianEnergy.Flows

/-!
# The hopping kernel of a local hierarchy

Apply a finite difference to a sequence, first at the origin and
then at translated sites. At each boost the difference is multiplied
by the displacement. This construction acts on scalars and on
operator-valued sequences by the same rule.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open scoped Kronecker Fin.CommRing

namespace Kpz.Yangian.Magnon

open Periodic

variable {E B : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup B] [Module ℂ B]
    {κ : ℝ} {n L : ℕ}


def sample (s : ℤ) : (ℤ → E) →ₗ[ℂ] E where
  toFun u := u s
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def laplace (s : ℤ) : (ℤ → E) →ₗ[ℂ] E :=
  (sample (s+1) - sample s) +
  (sample (s-1) - sample s)

lemma laplace_apply (s : ℤ) (u : ℤ → E) :
    laplace s u = (u (s+1) - u s) + (u (s-1) - u s) := rfl

def step : Module.End ℂ (ℤ → E) :=
  LinearMap.pi (fun s : ℤ => (s:ℂ) • laplace s)

lemma step_apply (u : ℤ → E) (s : ℤ) : step u s = (s:ℂ) • laplace s u := rfl

def kernel (κ : ℝ) : ℕ → (ℤ → E) →ₗ[ℂ] E
  | 0 => (κ:ℂ) • laplace 0
  | n+1 => (-Complex.I * (κ:ℂ)) • ((kernel κ n).comp step)

lemma kernel_zero (u : ℤ → E) : kernel κ 0 u = (κ:ℂ) • laplace 0 u := rfl

lemma kernel_succ (u : ℤ → E) :
    kernel κ (n+1) u = (-Complex.I * (κ:ℂ)) • kernel κ n (step u) := rfl

theorem radius {u v : ℤ → E}
    (h : ∀ s, |s| ≤ (n:ℤ)+1 → u s = v s) : kernel κ n u = kernel κ n v := by
  induction n generalizing u v with
  | zero =>
    rw [kernel_zero,kernel_zero,laplace_apply,laplace_apply,h _ (by norm_num),
      h _ (by norm_num),h _ (by norm_num)]
  | succ n ih =>
    rw [kernel_succ,kernel_succ]
    congr 1
    apply ih
    intro s hs
    rw [abs_le] at hs
    rw [step_apply,step_apply,laplace_apply,laplace_apply,h _ (by rw [abs_le]; omega),
      h _ (by rw [abs_le]; omega),h _ (by rw [abs_le]; omega)]

theorem kernel_map (T : E →ₗ[ℂ] B) (u : ℤ → E) :
    T (kernel κ n u) = kernel κ n (fun s => T (u s)) := by
  induction n generalizing u with
  | zero =>
    simp only [kernel_zero,laplace_apply,map_smul,map_add,map_sub]
  | succ n ih =>
    rw [kernel_succ,kernel_succ,map_smul,ih]
    congr 2
    ext s
    simp only [step_apply,laplace_apply,map_smul,map_add,map_sub]

theorem kernel_scalar (u : ℤ → ℂ) (A : E) :
    kernel κ n (fun s => u s • A) = kernel κ n u • A :=
  (kernel_map (κ:=κ) (n:=n) (LinearMap.toSpanSingleton ℂ E A) u).symm

theorem kernel_displace (u v : ℤ → E) (h : ∀ s, |s| ≤ (n:ℤ)+1 →
    v s = (κ:ℂ) • ((s:ℂ) • (u (s+1) - u s) +
      ((s:ℂ) - 1) • (u (s-1) - u s))) :
    -Complex.I • (kernel κ n v - (κ:ℂ) • (kernel κ n u -
      kernel κ n (fun s => u (s-1)))) = kernel κ (n+1) u := by
  rw [← map_sub,← map_smul,← map_sub,kernel_succ,← smul_smul,← map_smul (kernel κ n) (κ:ℂ)]
  congr 1
  apply radius
  intro s hs
  rw [Pi.sub_apply,Pi.smul_apply,Pi.smul_apply,Pi.sub_apply,h s hs,
    step_apply,laplace_apply,sub_smul,one_smul]
  module

end Kpz.Yangian.Magnon

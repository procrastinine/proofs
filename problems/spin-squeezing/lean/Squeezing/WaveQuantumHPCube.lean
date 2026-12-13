module

public import Squeezing.WaveQuantumHPSite
public import Squeezing.WaveQuantumBox

@[expose] public section

/-!
# The many-site norm on an occupation cube
-/

noncomputable section
namespace Squeezing.WaveQuantum
open Finset

namespace Spin
open scoped InnerProductSpace ENNReal
open Complex (I)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {ι : Type*} {e : HilbertBasis (Config ι) ℂ E}
variable {A B : Observable ι ℂ} {X Y : E →L[ℂ] E} {K : ℝ}

namespace HP
variable {i j : ι} {α β : ℕ → ℕ} {f g : ℕ → ℝ} {M : ℕ}

variable {u v : Config ι → ℂ} {a b L R : ℝ} {k r : ℕ}

variable {l : ι} {w : Config ι → ℝ} {c d : ℝ}

variable [Fintype ι] [DecidableEq ι] {n : ℕ}

abbrev Cube (ι : Type*) (n : ℕ) := ι → Fin n

def ambient (m : Cube ι n) : Config ι := fun i => m i

omit [Fintype ι] [DecidableEq ι] in
theorem ambient_inj : Function.Injective (ambient (ι:=ι) (n:=n)) :=
  fun _ _ h => funext fun i => Fin.ext (congrFun h i)

def cubeEval (n : ℕ) (v : Config ι → ℂ) : Observable ι ℂ →ₗ[ℂ] EuclideanSpace ℂ (Cube ι n) where
  toFun A := WithLp.toLp 2 (fun m => A v (ambient m))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def cubeNorm (n : ℕ) (v : Config ι → ℂ) := ‖cubeEval n v 1‖

theorem cubeNorm_nonneg (n : ℕ) (v : Config ι → ℂ) : 0 ≤ cubeNorm n v := norm_nonneg _

theorem cubeNorm_sq (n : ℕ) (v : Config ι → ℂ) :
    cubeNorm n v ^ 2 = ∑ m : Cube ι n, ‖v (ambient m)‖^2 := by
  rw [cubeNorm,PiLp.norm_sq_eq_of_L2]
  rfl

theorem cubeNorm_image (n : ℕ) (v : Config ι → ℂ) :
    cubeNorm n v ^ 2 = ∑ m ∈ univ.image (ambient (ι:=ι) (n:=n)), ‖v m‖^2 := by
  rw [cubeNorm_sq,sum_image ambient_inj.injOn]

theorem cubeNorm_le (h : Limited v c) (hc : 0 ≤ c) (n : ℕ) : cubeNorm n v ≤ c := by
  rw [←sq_le_sq₀ (cubeNorm_nonneg _ _) hc,cubeNorm_image]
  exact h _

theorem cube_covers (S : Finset (Config ι)) (r : ℕ) :
    ∃ n ≥ r, S ⊆ univ.image (ambient (ι:=ι) (n:=n)) := by
  let n := r + (S.sup fun m => univ.sup m) + 1
  refine ⟨n,by unfold n; omega,?_⟩
  intro m hm
  have he (i : ι) : m i < n := by
    have h₀ := le_sup (f:=m) (mem_univ i)
    have h₁ := le_sup (f:=fun m : Config ι => univ.sup m) hm
    unfold n
    omega
  exact mem_image.mpr ⟨fun i => ⟨m i,he i⟩,mem_univ _,rfl⟩

theorem limited_cubes (h : ∀ n ≥ r, cubeNorm n v ≤ c) : Limited v c := by
  intro S
  obtain ⟨n,hn,hs⟩ := cube_covers S r
  have he := pow_le_pow_left₀ (cubeNorm_nonneg _ _) (h n hn) 2
  rw [cubeNorm_image] at he
  exact (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _)).trans he

omit [Fintype ι] in
def exchangeValue (i : ι) (q : Cube ι n × Fin n) : Cube ι n × Fin n :=
  (Function.update q.1 i q.2,q.1 i)

omit [Fintype ι] in
theorem exchangeValue_involution (i : ι) :
    Function.Involutive (exchangeValue (n:=n) i) := by
  intro q
  simp [exchangeValue]

theorem sum_replace (i : ι) (n : ℕ) (f : Config ι → ℝ) :
    ∑ m : Cube ι n, ∑ a ∈ range n, f (replace i (ambient m) a) =
      (n:ℝ)*∑ m : Cube ι n, f (ambient m) := by
  let g (q : Cube ι n × Fin n) := f (ambient q.1)
  let E : Equiv.Perm (Cube ι n × Fin n) := ⟨exchangeValue i,exchangeValue i,
    exchangeValue_involution i,exchangeValue_involution i⟩
  have he (m : Cube ι n) (a : Fin n) :
      g (E (m,a)) = f (replace i (ambient m) a) := by
    change f (ambient (Function.update m i a)) = _
    congr 1
    funext j
    by_cases h : i=j
    · subst j
      simp [ambient,replace]
    simp [ambient,replace,Ne.symm h]
  have hh := Equiv.sum_comp E g
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at hh
  simp only [he] at hh
  simpa only [←Fin.sum_univ_eq_sum_range,g,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,←mul_sum] using hh

theorem strand_sum (i : ι) (n : ℕ) (v : Config ι → ℂ) :
    ∑ m : Cube ι n, mass n (strand i (ambient m) v)^2 = (n:ℝ)*cubeNorm n v^2 := by
  rw [cubeNorm_sq]
  simp only [mass_sq,strand_apply]
  exact sum_replace i n (fun m => ‖v m‖^2)

end HP
end Spin
end Squeezing.WaveQuantum

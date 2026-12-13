import Gacs.FaultProduct

/-!
# Conditional updates and finite histories

The state can include the full transcript. The update at a node depends on
the current transcript and the steps remaining. A joint policy can read
all the transcripts. For a product of nonnegative terminal scores its
best possible value is achieved by separate policies.
-/

noncomputable section
namespace Gacs.Fault

variable {X A : Type*} [Fintype X]

abbrev Game (X A : Type*) := ℕ → X → Tests X A
abbrev Policy (X : Type*) := ℕ → X → X → ℝ

def Allowed (C : Game X A) (K : Policy X) := ∀ t x, (C t x).Admissible (K t x)

def run (K : Policy X) (f : X → ℝ) : ℕ → X → ℝ
  | 0 => f
  | t+1 => fun x => avg (K t x) (run K f t)

def best (C : Game X A) (f : X → ℝ) : ℕ → X → ℝ
  | 0 => f
  | t+1 => fun x => (C t x).value (best C f t)

def optimal (C : Game X A) (f : X → ℝ) : Policy X :=
  fun t x => (C t x).opt (best C f t)

theorem allowed_optimal (C : Game X A) (f : X → ℝ) : Allowed C (optimal C f) :=
  fun t x => (C t x).opt_admissible _

theorem run_optimal (C : Game X A) (f : X → ℝ) (n : ℕ) :
    run (optimal C f) f n = best C f n := by
  induction n with
  | zero => rfl
  | succ t ih => rw [run,best,ih]; rfl

theorem avg_mono {p f g : X → ℝ} (hp : ∀ x, 0 ≤ p x) (h : f ≤ g) : avg p f ≤ avg p g :=
  Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (hp x)

theorem run_le {K : Policy X} {C : Game X A} (hk : Allowed C K) (f : X → ℝ) (n : ℕ) :
    run K f n ≤ best C f n := by
  induction n with
  | zero => exact le_rfl
  | succ t ih =>
    rw [run,best]
    exact fun x => (avg_mono (hk t x).nn ih).trans ((hk t x).le _)

theorem greatest (C : Game X A) (f : X → ℝ) (n : ℕ) :
    IsGreatest {g | ∃ K, Allowed C K ∧ run K f n = g} (best C f n) := by
  refine ⟨⟨optimal C f, allowed_optimal C f,run_optimal C f n⟩,?_⟩
  rintro _ ⟨K,hK,rfl⟩
  exact run_le hK f n

theorem best_nonneg (C : Game X A) {f : X → ℝ} (hf : ∀ x, 0 ≤ f x)
    (n : ℕ) (x : X) : 0 ≤ best C f n x := by
  induction n generalizing x with
  | zero => exact hf x
  | succ t ih => exact (C t x).value_nonneg ih

section Joint
variable {I : Type*} [Fintype I] [DecidableEq I] {Y D : I → Type*}
    [∀ i, Fintype (Y i)] (C : ∀ i, Game (Y i) (D i))

def together : Game (∀ i, Y i) (∀ i, D i) := fun t x => joint fun i => C i t (x i)

theorem best_product {f : ∀ i, Y i → ℝ} (hf : ∀ i x, 0 ≤ f i x) (n : ℕ) :
    best (together C) (tensor f) n = tensor (fun i => best (C i) (f i) n) := by
  induction n with
  | zero => rfl
  | succ t ih =>
    funext x
    rw [best,ih]
    exact value_product (fun i => C i t (x i)) (f := fun i => best (C i) (f i) t)
      (fun i => best_nonneg (C i) (hf i) t)

/-- The product formula for conditional fault budgets, as a genuine maximum
over joint transition kernels, simultaneous for all initial transcripts. -/
theorem conditional_product {f : ∀ i, Y i → ℝ} (hf : ∀ i x, 0 ≤ f i x) (n : ℕ) :
    IsGreatest {g | ∃ K, Allowed (together C) K ∧ run K (tensor f) n = g}
      (tensor fun i => best (C i) (f i) n) := by
  rw [← best_product C hf n]
  exact greatest _ _ _

/-- An arbitrary correlated kernel can therefore be used in place of
independent noise when bounding a prescribed list of simultaneous errors. -/
theorem conditional_bound {K : Policy (∀ i, Y i)} (hk : Allowed (together C) K)
    {f : ∀ i, Y i → ℝ} (hf : ∀ i x, 0 ≤ f i x) (n : ℕ) (x : ∀ i, Y i)
    (b : I → ℝ) (hb : ∀ i k, Allowed (C i) k → run k (f i) n (x i) ≤ b i) :
    run K (tensor f) n x ≤ ∏ i, b i := by
  have h := run_le hk (tensor f) n x
  rw [best_product C hf] at h
  refine h.trans (Finset.prod_le_prod₀ (fun i _ => best_nonneg (C i) (hf i) n (x i))
    (fun i _ => ?_))
  change best (C i) (f i) n (x i) ≤ b i
  rw [← run_optimal]
  exact hb i _ (allowed_optimal _ _)

end Joint
end Gacs.Fault

module

public import Mbl.Probability.Packing

/-!
# Finite-rank kernels and parameter concentration

A factorization by n scalar functions bounds the rank on every finite
sample, with no regularity assumptions on the factors. Addition and
pointwise multiplication combine these factorizations by direct sums and
tensor products. This lets us apply the separation estimate to derivatives,
where products of several matrix elements occur.
-/

@[expose] public section
noncomputable section

open Finset Module

namespace Mbl.Probability

variable {𝕜 X : Type*} [RCLike 𝕜]

/-- A separated expansion with at most n terms. -/
def KernelRank (K : X → X → 𝕜) (n : ℕ) : Prop :=
  ∃ m ≤ n, ∃ a b : X → Fin m → 𝕜, ∀ x y, K x y = a x ⬝ᵥ b y

namespace KernelRank

variable {K L : X → X → 𝕜} {n m : ℕ}

lemma mono (h : KernelRank K n) (hle : n ≤ m) : KernelRank K m := by
  obtain ⟨d, hd, hh⟩ := h
  exact ⟨d, hd.trans hle, hh⟩

lemma congr (h : KernelRank K n) (he : ∀ x y, K x y = L x y) : KernelRank L n := by
  rwa [← funext (fun x => funext (he x))]

lemma pullback {Y : Type*} (h : KernelRank K n) (f : Y → X) :
    KernelRank (fun x y => K (f x) (f y)) n := by
  obtain ⟨d, hd, a, b, hh⟩ := h
  exact ⟨d, hd, a ∘ f, b ∘ f, fun x y => hh (f x) (f y)⟩

lemma of_dot {ι : Type*} [Fintype ι] (a b : X → ι → 𝕜)
    (he : ∀ x y, K x y = a x ⬝ᵥ b y) : KernelRank K (Fintype.card ι) := by
  let e := Fintype.equivFin ι
  refine ⟨_, le_rfl, fun x => a x ∘ e.symm, fun y => b y ∘ e.symm, fun x y => ?_⟩
  rw [he, dotProduct, dotProduct]
  exact Fintype.sum_equiv e _ _ (by simp)

lemma of_linear {E : Type*} [AddCommGroup E] [Module 𝕜 E] [FiniteDimensional 𝕜 E]
    (a : X → E →ₗ[𝕜] 𝕜) (b : X → E) (he : ∀ x y, K x y = a x (b y)) :
    KernelRank K (finrank 𝕜 E) := by
  let e := finBasis 𝕜 E
  refine ⟨_, le_rfl, fun x i => a x (e i), fun y i => e.repr (b y) i, fun x y => ?_⟩
  rw [he, dotProduct_comm, dotProduct]
  have h := congrArg (a x) (e.sum_repr (b y))
  simpa only [map_sum, map_smul, smul_eq_mul] using h.symm

lemma const (c : 𝕜) : KernelRank (fun _ _ : X => c) 1 := by
  refine ⟨1, le_rfl, fun _ _ => c, fun _ _ => 1, ?_⟩
  simp [dotProduct]

lemma mul_const (h : KernelRank K n) (c : 𝕜) :
    KernelRank (fun x y => c * K x y) n := by
  obtain ⟨d, hd, a, b, hh⟩ := h
  exact ⟨d, hd, fun x => c • a x, b, fun x y => by simp only [hh, smul_dotProduct, smul_eq_mul]⟩

lemma add (hK : KernelRank K n) (hL : KernelRank L m) :
    KernelRank (fun x y => K x y + L x y) (n + m) := by
  obtain ⟨d, hd, a, b, h⟩ := hK
  obtain ⟨d', hd', a', b', h'⟩ := hL
  refine (of_dot (fun x => Sum.elim (a x) (a' x)) (fun y => Sum.elim (b y) (b' y)) ?_).mono ?_
  · intro x y
    simp only [h, h', dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  · simpa only [Fintype.card_sum, Fintype.card_fin] using Nat.add_le_add hd hd'

lemma sub (hK : KernelRank K n) (hL : KernelRank L m) :
    KernelRank (fun x y => K x y - L x y) (n + m) := by
  simpa only [neg_one_mul, sub_eq_add_neg] using hK.add (hL.mul_const (-1))

lemma mul (hK : KernelRank K n) (hL : KernelRank L m) :
    KernelRank (fun x y => K x y * L x y) (n * m) := by
  obtain ⟨d, hd, a, b, h⟩ := hK
  obtain ⟨d', hd', a', b', h'⟩ := hL
  refine (of_dot (fun x (i : Fin d × Fin d') => a x i.1 * a' x i.2)
      (fun y i => b y i.1 * b' y i.2) ?_).mono ?_
  · intro x y
    simp only [h, h', dotProduct, Fintype.sum_prod_type, sum_mul, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    ring
  · simpa only [Fintype.card_prod, Fintype.card_fin] using Nat.mul_le_mul hd hd'

/-- An arbitrary collection of witnesses with parameter s and a kernel K.
Large diagonal entries and inverse-distance decay off the diagonal control
the number of intervals needed to cover all their parameter values. -/
theorem cover (h : KernelRank K n) (s : X → ℝ)
    {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η)
    (hdiag : ∀ x, η ≤ ‖K x x‖)
    (hcross : ∀ x y, ‖K x y‖ * |s x - s y| ≤ 2 * δ) :
    ∃ t : Finset ℝ, t.card ≤ 2 * n ∧ ↑t ⊆ Set.range s ∧
      Set.range s ⊆ ⋃ z ∈ t, Set.Icc (z - 4 * δ / η) (z + 4 * δ / η) := by
  classical
  obtain ⟨d, hd, a, b, hh⟩ := h
  apply finite_interval_cover (by positivity)
  intro t ht hsep
  choose v hv using fun x : t => ht x.property
  let f : (Fin d → 𝕜) →ₗ[𝕜] EuclideanSpace 𝕜 t :=
    { toFun := fun z => WithLp.toLp 2 fun x => a (v x) ⬝ᵥ z
      map_add' := fun x y => by ext; simp [dotProduct_add]
      map_smul' := fun r x => by ext; simp [dotProduct_smul] }
  have he (i j : t) : f (b (v j)) i = K (v i) (v j) := (hh _ _).symm
  have hb := separated_card_le (fun x : t => s (v x)) f (fun x => b (v x)) hδ hη
    (fun i j hij => by
      rw [hv, hv]
      exact hsep i.property j.property fun h => hij (Subtype.ext h))
    (fun i => by rw [he]; exact hdiag _)
    (fun i j => by rw [he]; exact hcross _ _)
  rw [Fintype.card_coe, finrank_pi] at hb
  exact hb.trans (Nat.mul_le_mul_left 2 (by simpa using hd))

end KernelRank

end Mbl.Probability

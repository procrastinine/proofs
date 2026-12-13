module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section


/-! # Exact compression of path anisotropy to the symmetric spin space

Computational-basis configurations are actual spin-one-half strings. For every
pair of permutation-symmetric complex amplitudes, the path's nearest-neighbor
Ising term has the same matrix elements as (Jz²-N/4)/N within this space.
The equality of all such matrix elements is the orthogonal-compression identity
P B P = P (Jz²-N/4) P / N. No assumption on time evolution is used here. -/
namespace Squeezing.Exchange

open scoped BigOperators

abbrev Config (n : ℕ) := Fin n → Bool

noncomputable def z {n : ℕ} (x : Config n) (i : Fin n) : ℂ :=
  if x i then 1/2 else -1/2

def Symmetric {n : ℕ} (v : Config n → ℂ) : Prop :=
  ∀ (p : Equiv.Perm (Fin n)) (x : Config n), v (fun i => x (p i)) = v x

private def reindex {n : ℕ} (p : Equiv.Perm (Fin n)) : Equiv.Perm (Config n) where
  toFun x i := x (p i)
  invFun x i := x (p.symm i)
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp

noncomputable def weighted {n : ℕ} (w f : Config n → ℂ) : ℂ := ∑ x, w x * f x

theorem pair_reindex {n : ℕ} (w : Config n → ℂ) (hw : Symmetric w)
    (p : Equiv.Perm (Fin n)) (i j : Fin n) :
    weighted w (fun x => z x (p i)*z x (p j)) =
    weighted w (fun x => z x i*z x j) := by
  have h := Equiv.sum_comp (reindex p) (fun x => w x*(z x i*z x j))
  unfold weighted
  have hsym (x : Config n) : w (fun i => x (p i)) = w x := hw p x
  simpa only [reindex, Equiv.coe_fn_mk, hsym, z] using! h

theorem pair_perm {α : Type*} [DecidableEq α] {i j k l : α}
    (hij : i ≠ j) (hkl : k ≠ l) :
    ∃ p : Equiv.Perm α, p i = k ∧ p j = l := by
  let e := Equiv.swap i k
  have hei : e i = k := Equiv.swap_apply_left _ _
  have hkj : k ≠ e j := by rw [← hei]; exact fun h => hij (e.injective h)
  refine ⟨e.trans (Equiv.swap (e j) l), ?_, ?_⟩
  · simp only [Equiv.trans_apply, hei, Equiv.swap_apply_of_ne_of_ne hkj hkl]
  · exact Equiv.swap_apply_left _ _

private theorem square_z {n : ℕ} (x : Config n) (i : Fin n) : z x i * z x i = 1/4 := by
  unfold z
  split <;> norm_num

theorem offdiag {N : ℕ} (x : Config N) :
    (∑ i, z x i)^2 - (N:ℂ)/4 =
      ∑ i, ∑ j ∈ Finset.univ.erase i, z x i * z x j := by
  have h (i : Fin N) :
      (∑ j ∈ Finset.univ.erase i, z x i * z x j) =
      (∑ j, z x i*z x j) - 1/4 := by
    have hsum := Finset.sum_erase_add (s := Finset.univ)
      (fun j => z x i*z x j) (Finset.mem_univ i)
    simp only [square_z] at hsum
    exact eq_sub_iff_add_eq.mpr hsum
  simp_rw [h, ←Finset.mul_sum]
  rw [Finset.sum_sub_distrib, ←Finset.sum_mul]
  simp
  ring

/-- A path on n+2 sites has one bond for each i : Fin (n+1). -/
noncomputable def bonds (n : ℕ) (x : Config (n+2)) : ℂ :=
  ∑ i : Fin (n+1), z x i.castSucc * z x i.succ

/-- Weighted form of the compression. The weight can be complex. -/
theorem path_compression (n : ℕ) (w : Config (n+2) → ℂ) (hw : Symmetric w) :
    weighted w (bonds n) =
      weighted w (fun x => (∑ i, z x i)^2 - ((n+2:ℕ):ℂ)/4) / (n+2:ℕ) := by
  let a : Fin (n+2) := 0
  let b : Fin (n+2) := 1
  have hab : a ≠ b := by
    intro h
    have := congrArg Fin.val h
    simp [a,b] at this
  let C := weighted w (fun x => z x a * z x b)
  have pair (i j : Fin (n+2)) (hij : i ≠ j) :
      weighted w (fun x => z x i * z x j) = C := by
    obtain ⟨p, hi, hj⟩ := pair_perm hab hij
    simpa only [hi, hj] using! pair_reindex w hw p a b
  have bondValue : weighted w (bonds n) = (n+1:ℕ) * C := by
    unfold weighted bonds
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    change (∑ i : Fin (n+1), weighted w (fun x => z x i.castSucc*z x i.succ)) = _
    have h (i : Fin (n+1)) : i.castSucc ≠ i.succ := by
      intro hi
      have hv := congrArg Fin.val hi
      simp at hv
    simp [pair, h]
  have collective : weighted w (fun x => (∑ i, z x i)^2 - ((n+2:ℕ):ℂ)/4) =
      ((n+2:ℕ):ℂ) * ((n+1:ℕ):ℂ) * C := by
    simp_rw [offdiag]
    unfold weighted
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hrow (i : Fin (n+2)) :
        (∑ x : Config (n+2), ∑ j ∈ Finset.univ.erase i, w x*(z x i*z x j)) =
          ((n+1:ℕ):ℂ)*C := by
      rw [Finset.sum_comm]
      change (∑ j ∈ Finset.univ.erase i, weighted w (fun x => z x i*z x j)) = _
      calc
        _ = ∑ _j ∈ (Finset.univ : Finset (Fin (n+2))).erase i, C := by
          apply Finset.sum_congr rfl
          intro j hj
          exact pair i j (Finset.ne_of_mem_erase hj).symm
        _ = _ := by simp [Finset.card_erase_of_mem]
    simp_rw [hrow]
    simp
    ring
  rw [bondValue, collective]
  have hN : ((n+2:ℕ):ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n+1)
  apply (eq_div_iff hN).2
  ring

/-- Equality of all matrix elements on the symmetric spin space. -/
theorem symmetric_matrix_elements (n : ℕ) {u v : Config (n+2) → ℂ}
    (hu : Symmetric u) (hv : Symmetric v) :
    weighted (fun x => star (u x) * v x) (bonds n) =
      weighted (fun x => star (u x)*v x)
        (fun x => (∑ i, z x i)^2 - ((n+2:ℕ):ℂ)/4) / (n+2:ℕ) := by
  apply path_compression
  intro p x
  simp only [hu p x, hv p x]


/-- Two binary configurations are in the same orbit of site permutations. -/
def SameOrbit {n : ℕ} (x y : Config n) : Prop :=
  ∃ p : Equiv.Perm (Fin n), y = fun i => x (p i)

private theorem orbit_refl {n} (x : Config n) : SameOrbit x x := ⟨Equiv.refl _, rfl⟩

private theorem orbit_trans {n} {x y z : Config n} (hx : SameOrbit x y)
    (hy : SameOrbit y z) : SameOrbit x z := by
  obtain ⟨p, rfl⟩ := hx
  obtain ⟨q, rfl⟩ := hy
  exact ⟨q.trans p, rfl⟩

private theorem orbit_symm {n} {x y : Config n} (h : SameOrbit x y) : SameOrbit y x := by
  obtain ⟨p,rfl⟩ := h
  exact ⟨p.symm, by funext i; simp⟩

noncomputable def orbit {n} (x : Config n) : Finset (Config n) := by
  classical exact Finset.univ.filter (SameOrbit x)

private theorem orbit_eq {n} {x y : Config n} (h : SameOrbit x y) : orbit x = orbit y := by
  classical
  ext z
  simp only [orbit, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨orbit_trans (orbit_symm h), orbit_trans h⟩

/-- The real symmetric kernel of the orthogonal projection. -/
noncomputable def kernel {n} (x y : Config n) : ℂ := by
  classical exact if SameOrbit x y then ((orbit x).card : ℂ)⁻¹ else 0

private theorem kernel_left {n} {x y : Config n} (h : SameOrbit x y) (z : Config n) :
    kernel x z = kernel y z := by
  classical
  have he : SameOrbit x z ↔ SameOrbit y z := ⟨orbit_trans (orbit_symm h), orbit_trans h⟩
  simp only [kernel, he, orbit_eq h]

theorem kernel_hermitian {n} (x y : Config n) : star (kernel x y) = kernel y x := by
  classical
  by_cases h : SameOrbit x y
  · simp [kernel, h, orbit_symm h, orbit_eq h]
  · have h' : ¬SameOrbit y x := fun h' => h (orbit_symm h')
    simp [kernel, h, h']

/-- Apply the orthogonal projector by averaging amplitudes within each orbit. -/
noncomputable def project {n} (v : Config n → ℂ) (x : Config n) : ℂ :=
  ∑ y, kernel x y * v y

theorem project_symmetric {n} (v : Config n → ℂ) : Symmetric (project v) := by
  intro p x
  have h : SameOrbit x (fun i => x (p i)) := ⟨p,rfl⟩
  unfold project
  simp_rw [←kernel_left h]

theorem project_fixes {n} {v : Config n → ℂ} (h : Symmetric v) : project v = v := by
  classical
  funext x
  have hval (y : Config n) (he : SameOrbit x y) : v y = v x := by
    obtain ⟨p,rfl⟩ := he
    exact h p x
  have hcard : (0:ℕ) < (orbit x).card := Finset.card_pos.mpr ⟨x, by simp [orbit, orbit_refl]⟩
  have hcard' : ((orbit x).card:ℂ) ≠ 0 := by exact_mod_cast hcard.ne'
  unfold project
  calc
    _ = ∑ y ∈ orbit x, ((orbit x).card : ℂ)⁻¹ * v y := by
      simp only [orbit, Finset.sum_filter, kernel, ite_mul, zero_mul]
    _ = ∑ _y ∈ orbit x, ((orbit x).card : ℂ)⁻¹ * v x := by
      apply Finset.sum_congr rfl
      intro y hy
      rw [hval y (by simpa [orbit] using! hy)]
    _ = v x := by simp [nsmul_eq_mul, hcard']

theorem project_idempotent {n} (v : Config n → ℂ) : project (project v) = project v :=
  project_fixes (project_symmetric v)

/-- The actual orthogonal projection on spin configurations obeys the compressed
operator identity, for every input amplitude and at every output configuration. -/
theorem projected_operator (n : ℕ) (v : Config (n+2) → ℂ) :
    project (fun x => bonds n x * project v x) =
      fun x => project (fun y => ((∑ i, z y i)^2 - ((n+2:ℕ):ℂ)/4) * project v y) x /
        (n+2:ℕ) := by
  classical
  funext x
  let w (y : Config (n+2)) := kernel x y * project v y
  have hw : Symmetric w := by
    intro p y
    have h : SameOrbit y (fun i => y (p i)) := ⟨p,rfl⟩
    have hk : kernel x (fun i => y (p i)) = kernel x y := by
      rw [←kernel_hermitian (fun i => y (p i)) x, ←kernel_hermitian y x, ←kernel_left h]
    simp only [w, hk, project_symmetric v p y]
  have hc := path_compression n w hw
  simpa only [w, weighted, project, mul_right_comm, mul_assoc, mul_comm, mul_left_comm] using! hc

/-- A permutation-invariant diagonal observable acts as a scalar on each orbit. -/
theorem project_diagonal {n} (f v : Config n → ℂ) (hf : Symmetric f) :
    project (fun y => f y * v y) = fun x => f x * project v x := by
  classical
  funext x
  unfold project
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  by_cases h : SameOrbit x y
  · obtain ⟨p,rfl⟩ := h
    simp only [hf p x]
    ring
  · simp [kernel, h]

/-- The projected path generator is the diagonal OAT generator (up to a scalar)
acting on the symmetric component of any input. -/
theorem projected_twisting (n : ℕ) (v : Config (n+2) → ℂ) :
    project (fun x => bonds n x * project v x) =
      fun x => (((∑ i, z x i)^2 - ((n+2:ℕ):ℂ)/4)/(n+2:ℕ)) * project v x := by
  let f (x : Config (n+2)) := (∑ i, z x i)^2 - ((n+2:ℕ):ℂ)/4
  have hf : Symmetric f := by
    intro p x
    have hs : (∑ i, z (fun i => x (p i)) i) = ∑ i, z x i :=
      Equiv.sum_comp p (fun i => z x i)
    simp only [f, hs]
  rw [projected_operator]
  funext x
  change project (fun y => f y * project v y) x / _ = f x / _ * project v x
  rw [project_diagonal f (project v) hf, project_idempotent]
  ring

end Squeezing.Exchange

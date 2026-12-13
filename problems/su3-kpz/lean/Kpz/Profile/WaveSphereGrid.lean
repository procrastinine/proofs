module

public import Kpz.Profile.WaveSphereFrame

/-!
# Finite spherical wave maps from their boundary products

The two sequences of vertices determine every interior value by the
reflection rule. Opposite edges have equal length. As a result only
the two incoming paths need a bound on their step lengths. Ordered
products on the outgoing paths then provide the unique normalized
factors and determine the value of the field.
-/

@[expose] public section

noncomputable section

open Real Matrix Filter Set
open scoped RealInnerProductSpace ComplexConjugate Topology Matrix.Norms.L2Operator

namespace Kpz.Profile.Sphere

variable {n : ℕ} {r : ℝ} {i j : ℕ} {q z : ℂ} {u v : Vec n}

namespace Clifford

variable (C : Clifford n)

def edgeFrame (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (h : short r u v) : Frame C.I r where
  val := C.link u v
  rev := C.link v u
  hol _ hq := C.link_differentiable h hq
  hol_rev _ hq := C.link_differentiable (short_symm h) hq
  base := C.link_zero u v
  left _ hq := C.reverse hu hv (Complex.slitPlane_ne_zero (radicand_slit h hq))

lemma edge_real (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (h : short r u v) :
    (C.edgeFrame hu hv h).RealForm :=
  fun _ hq => C.adjoint _ _ (radicand_slit h hq)

lemma edge_special (hr : 1 < r) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (h : short r u v) :
    (C.edgeFrame hu hv h).Special :=
  fun _ hq => C.link_det hr hu hv h hq

end Clifford

/-- A sequence of points on the unit sphere, indexed from zero. -/
@[ext] structure Track (n : ℕ) where
  x : ℕ → Vec n
  unit : ∀ i, ‖x i‖ = 1

namespace Track

variable (a : Track n) (C : Clifford n)

def ShortTo (r : ℝ) (m : ℕ) := ∀ k < m, short r (a.x k) (a.x (k+1))

lemma ShortTo.prev {a : Track n} (h : a.ShortTo r (i+1)) : a.ShortTo r i :=
  fun k hk => h k (Nat.lt_succ_of_lt hk)

/-- A product in traversal order, with the last step on the left. -/
def walk : (i : ℕ) → a.ShortTo r i → Frame C.I r
  | 0, _ => Frame.trivial C.I r
  | i+1, h =>
    (C.edgeFrame (a.unit i) (a.unit (i+1)) (h i (Nat.lt_succ_self _))).product
      (walk i h.prev)

lemma walk_zero (h : a.ShortTo r 0) (q : ℂ) : (a.walk C 0 h).val q = 1 := rfl

lemma walk_succ (h : a.ShortTo r (i+1)) (q : ℂ) :
    (a.walk C (i+1) h).val q =
      C.link (a.x i) (a.x (i+1)) q * (a.walk C i h.prev).val q := rfl

theorem walk_real (h : a.ShortTo r i) : (a.walk C i h).RealForm := by
  induction i with
  | zero => exact fun _ _ => conjTranspose_one
  | succ i ih =>
    rw [walk]
    exact Frame.real_product _ _ (C.edge_real _ _ _) (ih h.prev)

theorem walk_special (hr : 1 < r) (h : a.ShortTo r i) : (a.walk C i h).Special := by
  induction i with
  | zero => exact fun _ _ => det_one
  | succ i ih =>
    rw [walk]
    exact Frame.special_product _ _ (C.edge_special hr _ _ _) (ih h.prev)

theorem walk_two (h : a.ShortTo r i) :
    (a.walk C i h).val 2 = C.edge (a.x 0) (a.x i) := by
  induction i with
  | zero => rw [walk_zero,Clifford.edge,C.unit _ (a.unit 0)]
  | succ i ih => rw [walk_succ,C.link_two,ih h.prev,C.edge_chain _ (a.unit i)]

end Track

/-- The starting point is common to both prescribed sequences. -/
structure Boundary (n : ℕ) where
  a : Track n
  b : Track n
  start : a.x 0 = b.x 0

namespace Boundary

variable (D : Boundary n) (C : Clifford n)

def grid : ℕ → ℕ → Vec n
  | 0, j => D.b.x j
  | i+1, 0 => D.a.x (i+1)
  | i+1, j+1 => reflect (grid i j) (grid (i+1) j) (grid i (j+1))
termination_by i j => i+j
decreasing_by all_goals omega

lemma grid_left (j : ℕ) : D.grid 0 j = D.b.x j := by rw [grid]

lemma grid_bottom (i : ℕ) : D.grid i 0 = D.a.x i := by
  cases i
  · rw [D.grid_left,D.start]
  rw [grid]

lemma grid_step (i j : ℕ) :
    D.grid (i+1) (j+1) = reflect (D.grid i j) (D.grid (i+1) j) (D.grid i (j+1)) := by
  rw [grid]

theorem grid_unit (i j : ℕ) : ‖D.grid i j‖ = 1 := by
  induction i generalizing j with
  | zero => rw [D.grid_left,D.b.unit]
  | succ i ih =>
    cases j with
    | zero => rw [D.grid_bottom,D.a.unit]
    | succ j => rw [D.grid_step,reflect_norm,ih]

theorem horizontal_length (i j : ℕ) :
    dist (D.grid i j) (D.grid (i+1) j) = dist (D.a.x i) (D.a.x (i+1)) := by
  induction j with
  | zero => simp only [grid_bottom]
  | succ j ih =>
    rw [D.grid_step,(reflect_edges _ (D.grid_unit i j) (D.grid_unit (i+1) j)
      (D.grid_unit i (j+1))).2,ih]

theorem vertical_length (i j : ℕ) :
    dist (D.grid i j) (D.grid i (j+1)) = dist (D.b.x j) (D.b.x (j+1)) := by
  induction i with
  | zero => simp only [grid_left]
  | succ i ih =>
    rw [D.grid_step,(reflect_edges _ (D.grid_unit i j) (D.grid_unit (i+1) j)
      (D.grid_unit i (j+1))).1,ih]

def row (j : ℕ) : Track n := ⟨fun i => D.grid i j,fun i => D.grid_unit i j⟩
def col (i : ℕ) : Track n := ⟨D.grid i,D.grid_unit i⟩

lemma row_short (j : ℕ) (h : D.a.ShortTo r i) : (D.row j).ShortTo r i := by
  intro k hk
  change short r (D.grid k j) (D.grid (k+1) j)
  rw [short,horizontal_length]
  exact h k hk

lemma col_short (i : ℕ) (h : D.b.ShortTo r j) : (D.col i).ShortTo r j := by
  intro k hk
  change short r (D.grid i k) (D.grid i (k+1))
  rw [short,vertical_length]
  exact h k hk

def upper (j : ℕ) (ha : D.a.ShortTo r i) :=
  (D.row j).walk C i (D.row_short j ha)

def right (i : ℕ) (hb : D.b.ShortTo r j) :=
  (D.col i).walk C j (D.col_short i hb)

lemma upper_succ (j : ℕ) (ha : D.a.ShortTo r (i+1)) (q : ℂ) :
    (D.upper C j ha).val q = C.link (D.grid i j) (D.grid (i+1) j) q *
      (D.upper C j ha.prev).val q := rfl

lemma right_succ (i : ℕ) (hb : D.b.ShortTo r (j+1)) (z : ℂ) :
    (D.right C i hb).val z = C.link (D.grid i j) (D.grid i (j+1)) z *
      (D.right C i hb.prev).val z := rfl

lemma upper_base (ha : D.a.ShortTo r i) :
    D.upper C 0 ha = D.a.walk C i ha := by
  have he : D.row 0 = D.a := Track.ext (funext D.grid_bottom)
  exact (show ∀ (p : Track n), p = D.a → ∀ hp : p.ShortTo r i,
      p.walk C i hp = D.a.walk C i ha by rintro _ rfl _; rfl) _ he _

lemma right_base (hb : D.b.ShortTo r j) :
    D.right C 0 hb = D.b.walk C j hb := by
  have he : D.col 0 = D.b := Track.ext (funext D.grid_left)
  exact (show ∀ (p : Track n), p = D.b → ∀ hp : p.ShortTo r j,
      p.walk C j hp = D.b.walk C j hb by rintro _ rfl _; rfl) _ he _

lemma one_row (j : ℕ) (ha : D.a.ShortTo r i) (he : q*z = q+z) :
    C.link (D.grid i j) (D.grid i (j+1)) z * (D.upper C j ha).val q =
      (D.upper C (j+1) ha).val q * C.link (D.grid 0 j) (D.grid 0 (j+1)) z := by
  induction i with
  | zero =>
    change _ * (1:Mat C.I) = 1 * _
    rw [mul_one,one_mul]
  | succ i ih =>
    rw [D.upper_succ,D.upper_succ,← mul_assoc,D.grid_step,
      C.lax (D.grid_unit i j) (D.grid_unit (i+1) j) (D.grid_unit i (j+1)) he,
      mul_assoc,ih ha.prev,← mul_assoc]

/-- The two ordered products around a rectangle agree on the entire
algebraic relation between the parameters. -/
theorem rectangle (ha : D.a.ShortTo r i) (hb : D.b.ShortTo r j) (he : q*z = q+z) :
    (D.right C i hb).val z * (D.a.walk C i ha).val q =
      (D.upper C j ha).val q * (D.b.walk C j hb).val z := by
  induction j with
  | zero =>
    rw [D.upper_base]
    change (1:Mat C.I) * _ = _ * 1
    rw [one_mul,mul_one]
  | succ j ih =>
    rw [D.right_succ,Track.walk_succ,mul_assoc,ih hb.prev,← mul_assoc,D.one_row C j ha he,
      mul_assoc,D.grid_left,D.grid_left]

theorem exchange (ha : D.a.ShortTo r i) (hb : D.b.ShortTo r j) :
    Frame.Exchange (D.a.walk C i ha) (D.b.walk C j hb) (D.right C i hb) (D.upper C j ha) :=
  fun _ _ _ _ he => D.rectangle C ha hb he

theorem factors (hr : 1 < r) (ha : D.a.ShortTo r i) (hb : D.b.ShortTo r j) :
    (D.right C i hb).RealForm ∧ (D.upper C j ha).RealForm ∧
      (D.right C i hb).Special ∧ (D.upper C j ha).Special ∧
      ∀ R S, Frame.Exchange (D.a.walk C i ha) (D.b.walk C j hb) R S →
        EqOn R.val (D.right C i hb).val (disk r) ∧ EqOn S.val (D.upper C j ha).val (disk r) :=
  ⟨(D.col i).walk_real C _, (D.row j).walk_real C _,
    (D.col i).walk_special C hr _, (D.row j).walk_special C hr _,
    fun _ _ h => (D.exchange C ha hb).unique h hr⟩

theorem output (ha : D.a.ShortTo r i) (hb : D.b.ShortTo r j) :
    C.G (D.grid i j) =
      Frame.field (D.a.walk C i ha) (D.right C i hb) * C.G (D.a.x 0) := by
  have ht : (D.right C i hb).val 2 = C.edge (D.grid i 0) (D.grid i j) :=
    (D.col i).walk_two C _
  rw [Frame.field,ht,D.grid_bottom,D.a.walk_two,C.edge_chain _ (D.a.unit i),
    Clifford.edge,mul_assoc,C.unit _ (D.a.unit 0),mul_one]

/-- Any normalized analytic solution of the two boundary products
reconstructs the same interior vertex. -/
theorem output_of_exchange (hr : 1 < r) (ha : D.a.ShortTo r i) (hb : D.b.ShortTo r j)
    {R S : Frame C.I r} (h : Frame.Exchange (D.a.walk C i ha) (D.b.walk C j hb) R S) :
    C.G (D.grid i j) = Frame.field (D.a.walk C i ha) R * C.G (D.a.x 0) := by
  rw [D.output C ha hb,Frame.field,Frame.field,
    ((D.exchange C ha hb).unique h hr).1 (two_mem_disk hr)]

end Boundary
end Kpz.Profile.Sphere

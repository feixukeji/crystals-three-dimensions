import Ground.Statement

/-! Ground states of the Mie potential with steep exponents. `P x` is the
hexagonal close packing with horizontal spacing `a x` and distance
`h * b x` between layers; the ideal ratio is `a x = b x`.
A period cell contains exactly one representative per orbit. -/
noncomputable section
open scoped Classical
open Filter Topology Ground
namespace Mie

def Steep (m n : ℝ) : Prop :=
  n < m ∧ 200 ≤ n ∧ (2*n ≤ m ∨ 1000 ≤ n)

def V (m n r : ℝ) : ℝ := (n*r^(-m) - m*r^(-n))/(m-n)

def pair (m n : ℝ) (p q : E) : ℝ :=
  if p = q then 0 else V m n (dist p q)

def energy (m n : ℝ) (F : Finset E) : ℝ :=
  (∑ p ∈ F, ∑ q ∈ F, pair m n p q) / 2

/-- No fixed hard core. Each periodic configuration has its own separation. -/
def Periodic (X : Set E) (F : Finset E) : Prop :=
  Ground.Cell X F ∧ ∃ ρ : ℝ, 0 < ρ ∧ Ground.Allowed ρ X

/-- The sum is over the whole set, including all nonzero self-images. -/
def row (m n : ℝ) (X : Set E) (p : E) : ℝ := ∑' q : X, pair m n p q

def perParticle (m n : ℝ) (X : Set E) (F : Finset E) : ℝ :=
  (∑ p ∈ F, row m n X p) / 2 / F.card

abbrev Shape := ℝ × ℝ
def a (x : Shape) := Real.exp x.1
def b (x : Shape) := Real.exp x.2
def h := Real.sqrt (2/3)
def u (x : Shape) : E := !₂[a x, 0, 0]
def v (x : Shape) : E := !₂[a x/2, a x*Real.sqrt 3/2, 0]
def w (x : Shape) : E := !₂[0, 0, 2*h*b x]
def d (x : Shape) : E := (1/3 : ℝ) • (u x + v x) + (1/2 : ℝ) • w x

def L (x : Shape) : Set E :=
  {p | ∃ i j k : ℤ, p = i • u x + j • v x + k • w x}

def P (x : Shape) : Set E := L x ∪ (fun p => d x + p) '' L x

def e (m n : ℝ) (x : Shape) : ℝ := row m n (P x) 0 / 2

def Congruent (X : Set E) (x : Shape) : Prop :=
  ∃ t : E, ∃ Q : Rotation, X = (fun p => t + Q p) '' P x

def Attained (m n : ℝ) (x : Shape) : Prop :=
  ∃ F : ℕ → Finset E, Monotone F ∧ (∀ k, (F k).Nonempty) ∧
    (⋃ k, (F k : Set E)) = P x ∧
    Tendsto (fun k => energy m n (F k) / (F k).card) atTop (𝓝 (e m n x))

def FiniteBound (m n c : ℝ) : Prop :=
  ∀ F : Finset E, F.Nonempty → c * F.card ≤ energy m n F

def PeriodicResult (m n : ℝ) (x : Shape) : Prop :=
  ∀ X F, Periodic X F →
    (∀ p ∈ X, Summable (fun q : X => |pair m n p q|)) ∧
    e m n x ≤ perParticle m n X F ∧
    (perParticle m n X F = e m n x ↔ Congruent X x)

def Equilibrium (m n : ℝ) (x : Shape) : Prop :=
  b x < a x ∧ FiniteBound m n (e m n x) ∧ PeriodicResult m n x ∧ Attained m n x

def Statement : Prop := ∀ m n : ℝ, Steep m n → ∃ x : Shape, Equilibrium m n x

end Mie

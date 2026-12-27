import Ground.Imports

/-! Zero pressure and temperature. Length unit = contact distance.
The potential is evaluated only on the open hard-core domain. -/
noncomputable section
open scoped Classical
open Filter Topology
namespace Ground

abbrev E := EuclideanSpace ℝ (Fin 3)
abbrev Rotation := E ≃ₗᵢ[ℝ] E
abbrev Idx := ℤ × ℤ × ℤ

def L (t : ℝ) := if 0 < t then Real.exp (-1 / t) else 0
def S (t : ℝ) := L t / (L t + L (1-t))
def C (v : ℝ) := 1 - S ((v-0.6)/0.4)
def H₀ (z : ℝ) := if |z| < 1 then Real.exp (-(z^2)/(1-z^2)) else 0
def P (r : ℝ) := 1 - S ((r-1.77)/0.09)

structure Params where
  p : ℝ
  d : ℝ
  s : ℝ

def Slack (a : Params) : Prop :=
  1 ≤ a.p ∧ 0 < a.d ∧ 0 < a.s ∧
  0 < a.s * (0.26*(1-a.d) - 13*a.d*(1+1/a.p)) - 1

def U (a : Params) (r : ℝ) :=
  let t := r - 1
  C (a.s*t) * (-1 + a.s*(t-a.d/a.p + a.d^(a.p+1)/(a.p*(t+a.d)^a.p)))

def plus (a : Params) (γ r : ℝ) := U a r + γ * H₀ ((r-1.60)/0.12)
def minus (a : Params) (ε r : ℝ) := U a r - ε * P r
def explicitV (r : ℝ) := (-1+4*(r-1)^2/(r-0.99965))*C (4*(r-1)) +
  0.01 * H₀ ((r-1.60)/0.12)

/-- Primitive FCC coordinates. The integer numerators are (j+k,i+k,i+j),
which parametrize precisely the triples with even sum. -/
def vec (i j k : ℝ) : E :=
  (Real.sqrt 2)⁻¹ • !₂[j+k, i+k, i+j]

def site (n : Idx) := vec n.1 n.2.1 n.2.2
def Λ : Set E := Set.range site
def Rigid (X : Set E) : Prop := ∃ x : E, ∃ Q : Rotation, X = (fun y => x + Q y) '' Λ

def Packing (X : Set E) : Prop := X.Pairwise (fun x y => 1 ≤ dist x y)
def Allowed (η : ℝ) (X : Set E) : Prop := X.Pairwise (fun x y => η < dist x y)

/-- Hales, arXiv:1209.6043v1 Lemma 1 (1), also arXiv:1110.0402v2
Remark 4 (L12). Divide all coordinates by 2, including both closed endpoints. -/
def L12 : Prop := ∀ V : Finset E, Packing ↑V →
  (∀ v ∈ V, 1 ≤ ‖v‖ ∧ ‖v‖ ≤ 1.26) → ∑ v ∈ V, (1.26 - ‖v‖)/0.26 ≤ 12

def FCCStar : Set E := {v | v ∈ Λ ∧ ‖v‖ = 1}
-- Six equatorial sites, and two congruent triples with coincident projections.
def HCPStar : Set E :=
  {vec 1 0 0, vec 0 1 0, vec (-1) 1 0, vec (-1) 0 0, vec 0 (-1) 0, vec 1 (-1) 0,
   vec 0 0 1, vec (-1) 0 1, vec 0 (-1) 1,
   vec (2/3) (2/3) (-1), vec (-1/3) (2/3) (-1), vec (2/3) (-1/3) (-1)}

/-- Hales, arXiv:1209.6043v1 Definition 1, Theorem 3 and Lemmas 9, 10.
Scale by 1/2 as above. This local result does not use the global hypothesis
of Theorem 1. The upper bound 2 on pair distances follows by triangle. -/
def Stars : Prop := ∀ V : Finset E, V.card = 12 → (∀ v ∈ V, ‖v‖ = 1) →
  (V : Set E).Pairwise (fun u v => dist u v = 1 ∨ 1.26 ≤ dist u v) →
  ∃ Q : Rotation, (V : Set E) = Q '' FCCStar ∨ (V : Set E) = Q '' HCPStar

def TriPlane : Set E := {v | ∃ i j : ℤ, v = vec i j 0}

/-- Hales, arXiv:1110.0402v2 §4 Theorem 3. Disjoint complete hexagonal
layers, with no assumption on their relative orientation, offsets or spacing. -/
def Layers : Prop := ∀ X : Set E, Packing X →
  (∀ x ∈ X, ∃ F : Finset E, F.card = 12 ∧ (F : Set E) = {y ∈ X | dist x y = 1}) →
  ∃ A : Set (Set E), X = ⋃₀ A ∧ A.Pairwise Disjoint ∧
    ∀ Y ∈ A, ∃ t : E, ∃ Q : Rotation, Y = (fun y => t + Q y) '' TriPlane

/-- A full-rank period group and one representative per orbit. -/
def Cell (X : Set E) (F : Finset E) : Prop :=
  F.Nonempty ∧ (F : Set E) ⊆ X ∧ ∃ G : AddSubgroup E,
    Submodule.span ℝ (G : Set E) = ⊤ ∧
    (∀ t ∈ G, ∀ y, y + t ∈ X ↔ y ∈ X) ∧
    ∀ x ∈ X, ∃! y, y ∈ F ∧ x-y ∈ G

def near (X : Set E) (x : E) (R : ℝ) : Finset E :=
  let B := {y ∈ X | y ≠ x ∧ dist x y ≤ R}
  if h : B.Finite then h.toFinset else ∅

/-- Both potentials vanish beyond 2. Count each pair from both ends. -/
def row (V : ℝ → ℝ) (X : Set E) (x : E) := ∑ y ∈ near X x 2, V (dist x y)
def energy (V : ℝ → ℝ) (F : Finset E) := (∑ x ∈ F, row V F x) / 2
def perParticle (V : ℝ → ℝ) (X : Set E) (F : Finset E) :=
  (∑ x ∈ F, row V X x) / 2 / F.card

def FiniteBound (η : ℝ) (V : ℝ → ℝ) (e : ℝ) : Prop :=
  ∀ F : Finset E, Allowed η ↑F → e * F.card ≤ energy V F

def PeriodicBound (η : ℝ) (V : ℝ → ℝ) (e : ℝ) : Prop :=
  ∀ X F, Allowed η X → Cell X F →
    e ≤ perParticle V X F ∧ (perParticle V X F = e ↔ Rigid X)

def Attained (η : ℝ) (V : ℝ → ℝ) (e : ℝ) : Prop :=
  ∃ F : ℕ → Finset E, Monotone F ∧ (∀ n, (F n).Nonempty ∧ Allowed η ↑(F n)) ∧
    (⋃ n, (F n : Set E)) = Λ ∧
    Tendsto (fun n => energy V (F n) / (F n).card) atTop (𝓝 e)

def Result (η : ℝ) (V : ℝ → ℝ) (e : ℝ) :=
  FiniteBound η V e ∧ PeriodicBound η V e ∧ Attained η V e

def PlusStatement : Prop := L12 → Stars → ∀ a, Slack a → ∀ γ, 0 < γ →
  Result (1-a.d) (plus a γ) (-6)

def ExplicitStatement : Prop := L12 → Stars → Result 0.99965 explicitV (-6)

def MinusStatement : Prop := L12 → Stars → Layers → ∀ a, Slack a →
  ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε, 0 < ε → ε ≤ ε₀ →
    Result (1-a.d) (minus a ε) (-6-21*ε)

end Ground

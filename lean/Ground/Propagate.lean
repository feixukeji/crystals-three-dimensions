import Ground.Union
namespace Ground.Star
set_option linter.all false
set_option maxHeartbeats 1200000

abbrev Z := Fin 7 → ℕ
def unpackList (n : ℕ) (m : ℕ) : List ℕ :=
  match n with
  | 0 => []
  | k+1 => m%65536 :: unpackList k (m >>> 16)
def InMask (z : Z) (s : ℕ) := ∀ i, Has s (z i)
def Met (z : Z) (s : ℕ) := ∃ i, Has s (z i)
def Covered (z : Z) (l : List ℕ) := ∀ i, ∃ m ∈ l, Has m (z i)
def Pass (z : Z) (ts : List ℕ) := ∃ t ∈ ts, InMask z t
structure Clique (T : ℕ → Masks) (z : Z) : Prop where
  small : ∀ i, z i < 19080
  pair : ∀ i j, i ≠ j → RowsHit T (z i) (z j)

def mix : List ℕ → ℕ
  | [] => 0
  | x::xs => x ||| mix xs

lemma mix_iff {l : List ℕ} {i : ℕ} : Has (mix l) i ↔ ∃ m ∈ l, Has m i := by
  induction l with
  | nil => simp [mix,no_zero]
  | cons a l ih => simp [mix,has_or,ih,or_and_right,exists_or]

def restrict (T : ℕ → Masks) (u m : ℕ) (is : List ℕ) :=
  u &&& (m ||| (foldRows T m is).any)

lemma restrict_ok {T : ℕ → Masks} {u m : ℕ} {z : Z} (c : Clique T z)
    (h : InMask z u) (e : Met z m) (is : List ℕ) : InMask z (restrict T u m is) := by
  obtain ⟨i,a⟩ := e
  intro j
  refine has_and.mpr ⟨h _,has_or.mpr ?_⟩
  by_cases b : i = j
  · exact Or.inl (by subst j; exact a)
  obtain ⟨r,s⟩ := foldRows_sound T is a (c.small j)
  exact Or.inr (has_or.mpr ((has_or.mp (c.pair i j b)).imp r s))

inductive Trace where
 | empty (i : ℕ)
 | done (i : ℕ)
 | step (i : ℕ) (is : List ℕ) (next : Trace)
 | split (i k : ℕ) (is : List ℕ) (left right : Trace)

def run (T : ℕ → Masks) (g ts : List ℕ) (u : ℕ) : Trace → Bool
 | .empty i => match g[i]? with
    | none => false
    | some m => u &&& m == 0
 | .done i => match ts[i]? with
    | none => false
    | some m => u &&& m == u
 | .step i is next => match g[i]? with
    | none => false
    | some m => run T g ts (restrict T u (u &&& m) is) next
 | .split i k is left right => match g[i]? with
    | none => false
    | some m =>
      let b := u &&& m &&& ((1 <<< k)-1)
      run T g ts (restrict T u b is) left && run T g ts (u ^^^ b) right

lemma run_ok {T : ℕ → Masks} {g ts : List ℕ} {z : Z}
    (c : Clique T z) (a : ∀ m ∈ g, Met z m)
    (tr : Trace) {u} (h : InMask z u) (ok : run T g ts u tr) : Pass z ts := by
  induction tr generalizing u with
  | empty i =>
    rw [run] at ok
    split at ok
    · contradiction
    · next m hm =>
        obtain ⟨j,hj⟩ := a m (List.mem_of_getElem? hm)
        exact (disj (eq_of_beq ok) (h j) hj).elim
  | done i =>
    rw [run] at ok
    split at ok
    · contradiction
    · next m hm =>
        exact ⟨m,List.mem_of_getElem? hm,fun j => incl (eq_of_beq ok) (h j)⟩
  | step i is next ih =>
    rw [run] at ok
    split at ok
    · contradiction
    · next m hm =>
        obtain ⟨j,hj⟩ := a m (List.mem_of_getElem? hm)
        exact ih (restrict_ok c h ⟨j,has_and.mpr ⟨h j,hj⟩⟩ is) ok
  | split i k is left right il ir =>
    rw [run] at ok
    split at ok
    · contradiction
    · next m hm =>
        let b := u &&& m &&& ((1 <<< k)-1)
        obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp ok
        by_cases hb : Met z b
        · exact il (restrict_ok c h hb is) l
        · apply ir _ r
          intro j
          have hh : b.testBit (z j) = false := Bool.eq_false_iff.mpr (fun e => hb ⟨j,e⟩)
          change (u ^^^ b).testBit (z j) = true
          rw [Nat.testBit_xor,hh,show u.testBit (z j)=true from h j]
          rfl

inductive Choices where
 | skip
 | leaf (t : Trace)
 | fork (take drop : Choices)

def walk (T : ℕ → Masks) (ts : List ℕ) : ℕ → List ℕ → List ℕ → Choices → Bool
 | n, _, xs, .skip => decide (xs.length < n)
 | n, taken, _, .leaf t => n == 0 && run T taken ts (mix taken) t
 | n+1, taken, x::xs, .fork l r =>
    walk T ts n (x::taken) xs l && walk T ts (n+1) taken xs r
 | _, _, _, .fork _ _ => false

lemma walk_ok {T : ℕ → Masks} {ts : List ℕ} {z : Z} (c : Clique T z)
    (w : Choices) {xs taken ys : List ℕ} {n}
    (sub : ys.Sublist xs) (cnt : ys.length = n)
    (met : ∀ m ∈ ys ++ taken, Met z m) (cov : Covered z (ys ++ taken))
    (ok : walk T ts n taken xs w) : Pass z ts := by
  induction w generalizing xs taken ys n with
  | skip =>
    rw [walk,decide_eq_true_eq] at ok
    have := sub.length_le
    omega
  | leaf t =>
    rw [walk,Bool.and_eq_true,beq_iff_eq] at ok
    have e := List.eq_nil_of_length_eq_zero (cnt.trans ok.1)
    subst ys
    exact run_ok c met t (fun i => mix_iff.mpr (cov i)) ok.2
  | fork l r il ir =>
    cases n with
    | zero => cases xs <;> simp [walk] at ok
    | succ n =>
      cases sub with
      | slnil => contradiction
      | cons a sub =>
        rw [walk,Bool.and_eq_true] at ok
        exact ir sub cnt met cov ok.2
      | cons_cons a sub =>
        rename_i ys xs
        rw [walk,Bool.and_eq_true] at ok
        have eq : ∀ m, m ∈ ys ++ (a::taken) ↔ m ∈ (a::ys) ++ taken := by
          intro m; simp only [List.mem_append,List.mem_cons,or_comm,or_left_comm,or_assoc]
        refine il sub (Nat.succ.inj cnt) (fun m hm => met _ ((eq m).mp hm)) ?_ ok.1
        intro i
        obtain ⟨m,h,e⟩ := cov i
        exact ⟨m,(eq m).mpr h,e⟩

lemma solve_ok {T : ℕ → Masks} {ts g : List ℕ} {z : Z} (c : Clique T z)
    (w : Choices) (cov : Covered z g)
    (ind : ∀ m ∈ g, ∀ i j, Has m (z i) → Has m (z j) → i = j)
    (ok : walk T ts 7 [] g w) : Pass z ts := by
  choose f mem h using cov
  have inj : Function.Injective f := by
    intro i j e
    exact ind _ (mem i) i j (h i) (by rw [e]; exact h j)
  let ys := (g.filter (fun m => decide (m ∈ Finset.univ.image f))).dedup
  have key (m) : m ∈ ys ↔ ∃ i, f i = m := by
    simp [ys]
    exact fun i hi => hi ▸ mem i
  have eq : ys.toFinset = Finset.univ.image f := by
    ext i; simpa using key i
  have sz : ys.length = 7 := by
    rw [← List.toFinset_card_of_nodup (List.nodup_dedup _),eq,
      Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin]
  apply walk_ok c w (ys := ys) ((List.dedup_sublist _).trans List.filter_sublist) sz _ _ ok
  · intro m hm
    rw [List.append_nil,key] at hm
    obtain ⟨i,rfl⟩ := hm
    exact ⟨i,h i⟩
  · rw [List.append_nil]
    exact fun i => ⟨_,(key _).mpr ⟨i,rfl⟩,h i⟩
end Ground.Star

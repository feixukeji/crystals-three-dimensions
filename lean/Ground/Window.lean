import Ground.Finish
import Ground.Lookup
namespace Ground.Star
set_option linter.all false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

def Dom (g : I → Bucket) := mix (List.ofFn fun i => (g i).dom)
def fills (g : I → Bucket) (s : ℕ) := (s ||| anchors) &&& Dom g == (s ||| anchors)

def Closed (w : Box × Box) (s : ℕ) : Prop :=
  ∀ {z : Z} {f : Fin 7 → Box}, Places db z w f → compatible (board w f) →
    InMask z s → Good (board w f)

lemma close {w : Box × Box} {s : ℕ} (g : I → Bucket) (h : Bool)
    (t : ∀ {z f}, Places db z w f → ∀ i, Tracks (board w f) (nums z) (g i))
    (r : ready g h) (e : fills g s) : Closed w s := by
  intro z f p c a
  apply conclude c (t p) _ r
  intro j
  have u : Has (s ||| anchors) (nums z j) := by
    unfold nums
    refine Fin.addCases (m := 5) (n := 7) ?_ ?_ j
    · intro i
      rw [Fin.append_left]
      exact has_or.mpr (Or.inr (mem_anchors i))
    · intro i
      rw [Fin.append_right]
      exact has_or.mpr (Or.inl (a i))
  obtain ⟨m,hm,mj⟩ := mix_iff.mp (incl (eq_of_beq e) u)
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hm
  exact ⟨i,mj⟩

def BaseWindow (w : Box × Box) (s : ℕ) : Prop :=
  ∀ z f, Places db z w f → compatible (board w f) → InMask z s

def gridWindow (w : Box × Box) : Prop := ∀ f : Fin 7 → Box, (∀ i, Belt (f i)) →
    compatible (board w f) → Good (board w f)

def location (b : Box) (i : ℕ) := ∃ r < 53, ∃ j, Loc (base r) b j ∧ code r j = i

lemma place {w : Box × Box} {f : Fin 7 → Box} {z : Z} (hw : w ∈ windows)
    (a : ∀ i, location (f i) (z i)) : Places db z w f := by
  constructor
  · intro i
    obtain ⟨r,h,j,m,e⟩ := a i
    have := m.col
    unfold code at e;omega
  · intro i j
    obtain ⟨u,hu,k,l,e⟩ := a i
    obtain ⟨v,hv,t,r,eq⟩ := a j
    have := l.col
    have g : env db (z i) = offset (db u) k := by
      rw [env,← e,code,show (360*u+k)/360=u by omega,show (360*u+k)%360=k by omega]
    rw [g,← eq]
    exact db_ok u hu l hv r
  · intro i j m ok
    have v : mid (headBox w i) ≤ 36000 := by
      fin_cases i
      · norm_num [headBox,mid,pole]
      · norm_num [headBox,mid,az]
      · norm_num [headBox,mid,az]
      · exact (windows_valid w hw).1.2
      · exact (windows_valid w hw).2.2
    obtain ⟨r,h,t,l,e⟩ := a j
    rw [← e]
    exact ok (a := headBox w i) ⟨⟨rfl,rfl,rfl⟩,by simp,v,by decide⟩ h l

def possible (B : ℕ) (m : Fin 5 → Masks) :=
  B &&& (offset (m 0) 0).any &&& (offset (m 1) 0).any &&& (offset (m 2) 0).any
    &&& (offset (m 3) 0).any &&& (offset (m 4) 0).any

lemma compA {w : Box × Box} {f : Fin 7 → Box} (c : compatible (board w f)) (i : Fin 5) (j) :
    short (headBox w i) (f j) ∨ long (headBox w i) (f j) := by
  have t := c (i.castAdd 7) (j.natAdd 5) (by intro e; have t := congrArg Fin.val e; change i.val = 5+j.val at t; omega)
  rwa [board_eq,Fin.append_left,Fin.append_right] at t

def Palette (g : List ℕ) : Prop := ∀ t ∈ g, ∀ {z : Z}, Clique db z →
  ∀ i j, Has t (z i) → Has t (z j) → i=j

lemma paletteCons {m : ℕ} {gs : List ℕ} (l : List ℕ)
    (u : Safe db m l) (p : Palette gs) : Palette (m :: gs) := by
  intro t ht z c i j a b
  rcases List.mem_cons.mp ht with rfl | h
  · exact by_contra fun e => safe_sound u a b (c.small _) (c.pair i j e)
  · exact p _ h c _ _ a b

theorem checkWindow (w : Box × Box) (hw : w ∈ windows)
    (B : ℕ) (all : ∀ b, Belt b → ∃ k, location b k ∧ Has B k)
    (m : Fin 5 → Masks) (base : ∀ i, GoodRow (headBox w i) (m i))
    (g ts : List ℕ) (ind : Palette g) (cov : possible B m &&& mix g = possible B m)
    (endgame : ∀ t ∈ ts, Closed w t)
    (cert : Choices) (ok : walk db ts 7 [] g cert) : gridWindow w := by
  intro f hf c
  choose z pos hz using fun i => all _ (hf i)
  have p := place hw pos
  have a : Clique db z := by
    refine ⟨p.small,?_⟩
    intro i j ne
    have e := c (Fin.natAdd 5 i) (Fin.natAdd 5 j) (by intro e; have t := congrArg Fin.val e; change 5+i.val = 5+j.val at t; omega)
    rw [board_eq,Fin.append_right,Fin.append_right] at e
    exact has_or.mpr (e.imp (p.belt i j).1 (p.belt i j).2)
  have b (i j) : Has (offset (m i) 0).any (z j) :=
    has_or.mpr ((compA c i j).imp (p.link i j _ (base i)).1 (p.link i j _ (base i)).2)
  have t : Covered z g := by
    intro j
    apply mix_iff.mp
    apply incl cov
    simp only [possible,has_and]
    exact ⟨⟨⟨⟨⟨hz _,b _ _⟩,b _ _⟩,b _ _⟩,b _ _⟩,b _ _⟩
  obtain ⟨r,hr,u⟩ := solve_ok a cert t (fun i hi => ind i hi a) ok
  exact endgame _ hr p c u
end Ground.Star

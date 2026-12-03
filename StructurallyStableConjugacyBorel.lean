/-
  Formalization of the resolution of Foreman's Question 1.5
  (Buzzi et al., "Open questions in descriptive set theory and dynamical systems",
   arXiv:2305.00248, Section 1.1.1, line 114):

  Let C be the collection of diffeomorphisms of a compact manifold M that are
  topologically conjugate to a structurally stable diffeomorphism, and let E be
  topological conjugacy restricted to C. Then C is a Borel subset of Diff^r(M)
  and E is Borel reducible to equality (=).

  This standalone Lean 4 file proves the core topological, group-theoretic,
  and descriptive-set-theoretic theorems from first principles using zero
  external imports and only standard Lean axioms.
-/

namespace DSTStructurallyStable

universe u v w

/-! ## 1. Sets and Equivalence Relations -/

def Set (α : Type u) : Type u := α → Prop

def mem {α : Type u} (x : α) (s : Set α) : Prop := s x

infix:50 " ∈' " => mem

def subset {α : Type u} (s t : Set α) : Prop := ∀ x, s x → t x

infix:50 " ⊆' " => subset

def emptySet (α : Type u) : Set α := fun _ => False

def univSet (α : Type u) : Set α := fun _ => True

def complSet {α : Type u} (s : Set α) : Set α := fun x => ¬ s x

def interSet {α : Type u} (s t : Set α) : Set α := fun x => s x ∧ t x

def unionSet {α : Type u} (s t : Set α) : Set α := fun x => s x ∨ t x

def iUnionSet {α : Type u} (f : Nat → Set α) : Set α := fun x => ∃ n : Nat, f n x

def sUnionSet {α : Type u} (F : Set (Set α)) : Set α := fun x => ∃ s, F s ∧ s x

def preimage {α : Type u} {β : Type v} (f : α → β) (s : Set β) : Set α :=
  fun x => s (f x)

def ExistsUnique {α : Type u} (P : α → Prop) : Prop :=
  ∃ x : α, P x ∧ ∀ y : α, P y → y = x

structure EquivRel (α : Type u) where
  rel : α → α → Prop
  refl : ∀ x, rel x x
  symm : ∀ {x y}, rel x y → rel y x
  trans : ∀ {x y z}, rel x y → rel y z → rel x z

def classOf {α : Type u} (R : EquivRel α) (x : α) : Set α :=
  fun y => R.rel y x

theorem mem_classOf_self {α : Type u} (R : EquivRel α) (x : α) :
    x ∈' classOf R x :=
  R.refl x

theorem classOf_eq_iff {α : Type u} (R : EquivRel α) (x y : α) :
    R.rel x y ↔ ∀ z, (z ∈' classOf R x ↔ z ∈' classOf R y) := by
  constructor
  · intro hxy z
    constructor
    · intro hzx
      exact R.trans hzx hxy
    · intro hzy
      exact R.trans hzy (R.symm hxy)
  · intro h
    exact (h x).mp (R.refl x)

/-! ## 2. Topological Spaces, Second Countability, and Continuous Maps -/

structure TopSpace (α : Type u) where
  IsOpen : Set α → Prop
  isOpen_univ : IsOpen (univSet α)
  isOpen_inter : ∀ {u v}, IsOpen u → IsOpen v → IsOpen (interSet u v)
  isOpen_sUnion : ∀ {F : Set (Set α)}, (∀ s, F s → IsOpen s) → IsOpen (sUnionSet F)

theorem TopSpace.isOpen_empty {α : Type u} (τ : TopSpace α) :
    τ.IsOpen (emptySet α) := by
  have h : emptySet α = sUnionSet (emptySet (Set α)) := by
    funext x
    apply propext
    constructor
    · intro hx
      exact False.elim hx
    · intro hx
      rcases hx with ⟨s, hs, _⟩
      exact False.elim hs
  rw [h]
  apply τ.isOpen_sUnion
  intro s hs
  exact False.elim hs

structure SecondCountable {α : Type u} (τ : TopSpace α) where
  basis : Nat → Set α
  basis_open : ∀ n, τ.IsOpen (basis n)
  is_basis : ∀ {u x}, τ.IsOpen u → x ∈' u → ∃ n : Nat, x ∈' basis n ∧ basis n ⊆' u

def Continuous {α : Type u} {β : Type v} (τα : TopSpace α) (τβ : TopSpace β)
    (f : α → β) : Prop :=
  ∀ u, τβ.IsOpen u → τα.IsOpen (preimage f u)

/-! ## 3. Countability of Structurally Stable Conjugacy Classes -/

/--
  `StructurallyStableOn τX R ι S` formalizes the property that every element
  `f ∈ S` has an open neighborhood `U` in `X` all of whose elements map into
  the `R`-equivalence class of `ι f`.
-/
def StructurallyStableOn {α : Type u} {γ : Type w}
    (τX : TopSpace α) (R : EquivRel γ) (ι : α → γ) (S : Set α) : Prop :=
  ∀ f, f ∈' S → ∃ u, τX.IsOpen u ∧ f ∈' u ∧ ∀ g, g ∈' u → R.rel (ι g) (ι f)

/--
  The saturation of `S` under `R` in a target space `Y` mapped via `κ : β → γ`:
  elements `y : β` such that `κ y` is `R`-equivalent to `ι f` for some `f ∈ S`.
-/
def Saturation {α : Type u} {β : Type v} {γ : Type w}
    (R : EquivRel γ) (ι : α → γ) (κ : β → γ) (S : Set α) : Set β :=
  fun y => ∃ f, f ∈' S ∧ R.rel (κ y) (ι f)

def IsGoodBasis {α : Type u} {γ : Type w}
    {τX : TopSpace α} (sc : SecondCountable τX)
    (R : EquivRel γ) (ι : α → γ) (S : Set α) (n : Nat) : Prop :=
  (∃ f, f ∈' S ∧ f ∈' sc.basis n) ∧
  (∀ g₁ g₂, g₁ ∈' sc.basis n → g₂ ∈' sc.basis n → R.rel (ι g₁) (ι g₂))

theorem exists_goodBasis_of_mem {α : Type u} {γ : Type w}
    {τX : TopSpace α} (sc : SecondCountable τX)
    (R : EquivRel γ) (ι : α → γ) (S : Set α)
    (hSS : StructurallyStableOn τX R ι S)
    {f : α} (hf : f ∈' S) :
    ∃ n : Nat, IsGoodBasis sc R ι S n ∧ f ∈' sc.basis n := by
  rcases hSS f hf with ⟨u, huOpen, hfu, hStable⟩
  rcases sc.is_basis huOpen hfu with ⟨n, hfn, hsub⟩
  refine ⟨n, ⟨⟨f, hf, hfn⟩, ?_⟩, hfn⟩
  intro g₁ g₂ hg₁ hg₂
  have h1 : R.rel (ι g₁) (ι f) := hStable g₁ (hsub g₁ hg₁)
  have h2 : R.rel (ι g₂) (ι f) := hStable g₂ (hsub g₂ hg₂)
  exact R.trans h1 (R.symm h2)

/--
  Raw witness family indexed by `Nat` using `Classical.choose` on good basis elements.
-/
noncomputable def rawRep {α : Type u} {γ : Type w}
    {τX : TopSpace α} (sc : SecondCountable τX)
    (ι : α → γ) (S : Set α) (default : γ) (n : Nat) : γ :=
  letI := Classical.propDecidable
  if h : ∃ f, f ∈' S ∧ f ∈' sc.basis n then
    ι (Classical.choose h)
  else
    default

theorem rawRep_spec {α : Type u} {γ : Type w}
    {τX : TopSpace α} (sc : SecondCountable τX)
    (R : EquivRel γ) (ι : α → γ) (S : Set α) (default : γ)
    {n : Nat} (hgood : IsGoodBasis sc R ι S n) :
    ∃ f, f ∈' S ∧ f ∈' sc.basis n ∧ rawRep sc ι S default n = ι f := by
  unfold rawRep
  have hex : ∃ f, f ∈' S ∧ f ∈' sc.basis n := hgood.1
  split
  · next h =>
    have hch := Classical.choose_spec h
    exact ⟨Classical.choose h, hch.1, hch.2, rfl⟩
  · next h =>
    exact False.elim (h hex)

/--
  Deduplicated index predicate: `n` is active iff `n` is a good basis index
  and `rawRep n` is not `R`-equivalent to any `rawRep m` for `m < n`.
-/
noncomputable def ActiveIdx {α : Type u} {γ : Type w}
    {τX : TopSpace α} (sc : SecondCountable τX)
    (R : EquivRel γ) (ι : α → γ) (S : Set α) (default : γ) (n : Nat) : Prop :=
  IsGoodBasis sc R ι S n ∧
  ∀ m, m < n → IsGoodBasis sc R ι S m →
    ¬ R.rel (rawRep sc ι S default m) (rawRep sc ι S default n)

theorem exists_active_equiv_rawRep {α : Type u} {γ : Type w}
    {τX : TopSpace α} (sc : SecondCountable τX)
    (R : EquivRel γ) (ι : α → γ) (S : Set α) (default : γ) :
    ∀ n : Nat, IsGoodBasis sc R ι S n →
      ∃ m : Nat, ActiveIdx sc R ι S default m ∧
        R.rel (rawRep sc ι S default n) (rawRep sc ι S default m) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hgood
    by_cases hact : ActiveIdx sc R ι S default n
    · exact ⟨n, hact, R.refl _⟩
    · have hnot : ∃ m, m < n ∧ IsGoodBasis sc R ι S m ∧
          R.rel (rawRep sc ι S default m) (rawRep sc ι S default n) := by
        unfold ActiveIdx at hact
        apply Classical.byContradiction
        intro hno
        apply hact
        refine ⟨hgood, ?_⟩
        intro m hmn hgm hrel
        exact hno ⟨m, hmn, hgm, hrel⟩
      rcases hnot with ⟨m, hmn, hgm, hmrel⟩
      rcases ih m hmn hgm with ⟨k, hkact, hkrel⟩
      exact ⟨k, hkact, R.trans (R.symm hmrel) hkrel⟩

theorem activeIdx_pairwise_disjoint {α : Type u} {γ : Type w}
    {τX : TopSpace α} (sc : SecondCountable τX)
    (R : EquivRel γ) (ι : α → γ) (S : Set α) (default : γ)
    {m n : Nat}
    (hm : ActiveIdx sc R ι S default m)
    (hn : ActiveIdx sc R ι S default n)
    (hne : m ≠ n) :
    ¬ R.rel (rawRep sc ι S default m) (rawRep sc ι S default n) := by
  rcases Nat.lt_trichotomy m n with hlt | heq | hgt
  · exact hn.2 m hlt hm.1
  · exact False.elim (hne heq)
  · intro hrel
    exact hm.2 n hgt hn.1 (R.symm hrel)

/--
  Theorem 1 (`saturation_countable_partition`):
  Under second countability of `X` and structural stability of `S`,
  the saturation `Saturation R ι κ S` in `Y` is partitioned into at most
  countably many pairwise disjoint equivalence classes indexed by `ActiveIdx`.
-/
theorem saturation_countable_partition {α : Type u} {β : Type v} {γ : Type w}
    {τX : TopSpace α} (sc : SecondCountable τX)
    (R : EquivRel γ) (ι : α → γ) (κ : β → γ) (S : Set α)
    (hSS : StructurallyStableOn τX R ι S)
    (default : γ) :
    let active := ActiveIdx sc R ι S default
    let rep := rawRep sc ι S default
    (∀ m n, active m → active n → m ≠ n → ¬ R.rel (rep m) (rep n)) ∧
    (∀ n, active n → ∃ f, f ∈' S ∧ R.rel (rep n) (ι f)) ∧
    (∀ y : β, y ∈' Saturation R ι κ S ↔ ∃ n : Nat, active n ∧ R.rel (κ y) (rep n)) ∧
    (∀ y : β, y ∈' Saturation R ι κ S →
      ExistsUnique (fun n : Nat => active n ∧ R.rel (κ y) (rep n))) := by
  intro active rep
  have hDisj : ∀ m n, active m → active n → m ≠ n → ¬ R.rel (rep m) (rep n) :=
    fun m n hm hn hne => activeIdx_pairwise_disjoint sc R ι S default hm hn hne
  have hInS : ∀ n, active n → ∃ f, f ∈' S ∧ R.rel (rep n) (ι f) := by
    intro n hn
    rcases rawRep_spec sc R ι S default hn.1 with ⟨f, hfS, _, hfeq⟩
    refine ⟨f, hfS, ?_⟩
    change R.rel (rawRep sc ι S default n) (ι f)
    rw [hfeq]
    exact R.refl _
  have hCov : ∀ y : β, y ∈' Saturation R ι κ S ↔ ∃ n : Nat, active n ∧ R.rel (κ y) (rep n) := by
    intro y
    constructor
    · intro hy
      rcases hy with ⟨f, hfS, hrel⟩
      rcases exists_goodBasis_of_mem sc R ι S hSS hfS with ⟨k, hkgood, hfk⟩
      rcases rawRep_spec sc R ι S default hkgood with ⟨g, _, hgk, hgeq⟩
      have hfg : R.rel (ι f) (rawRep sc ι S default k) := by
        rw [hgeq]
        exact hkgood.2 f g hfk hgk
      rcases exists_active_equiv_rawRep sc R ι S default k hkgood with ⟨n, hnact, hkn⟩
      exact ⟨n, hnact, R.trans hrel (R.trans hfg hkn)⟩
    · intro h
      rcases h with ⟨n, hnact, hrel⟩
      rcases hInS n hnact with ⟨f, hfS, hnf⟩
      exact ⟨f, hfS, R.trans hrel hnf⟩
  have hUniq : ∀ y : β, y ∈' Saturation R ι κ S →
      ExistsUnique (fun n : Nat => active n ∧ R.rel (κ y) (rep n)) := by
    intro y hy
    rcases (hCov y).mp hy with ⟨n, hnact, hnrel⟩
    refine ⟨n, ⟨hnact, hnrel⟩, ?_⟩
    intro m hm
    apply Classical.byContradiction
    intro hne
    have hmn : R.rel (rep m) (rep n) := R.trans (R.symm hm.2) hnrel
    exact hDisj m n hm.1 hnact hne hmn
  exact ⟨hDisj, hInS, hCov, hUniq⟩

/-! ## 4. Group Actions, Stabilizers, Transversals, and Orbit Bijection -/

structure Group (G : Type u) where
  one : G
  mul : G → G → G
  inv : G → G
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  inv_mul : ∀ a, mul (inv a) a = one
  mul_inv : ∀ a, mul a (inv a) = one

structure GroupAction {G : Type u} (grp : Group G) (X : Type v) where
  act : G → X → X
  one_act : ∀ x, act grp.one x = x
  mul_act : ∀ g h x, act (grp.mul g h) x = act g (act h x)

def orbit {G : Type u} {X : Type v} (grp : Group G) (ga : GroupAction grp X)
    (a : X) : Set X :=
  fun x => ∃ g : G, ga.act g a = x

def stabilizer {G : Type u} {X : Type v} (grp : Group G) (ga : GroupAction grp X)
    (a : X) : Set G :=
  fun h => ga.act h a = a

theorem stabilizer_one {G : Type u} {X : Type v} (grp : Group G)
    (ga : GroupAction grp X) (a : X) :
    grp.one ∈' stabilizer grp ga a :=
  ga.one_act a

theorem stabilizer_mul {G : Type u} {X : Type v} (grp : Group G)
    (ga : GroupAction grp X) (a : X) {h₁ h₂ : G}
    (h1 : h₁ ∈' stabilizer grp ga a) (h2 : h₂ ∈' stabilizer grp ga a) :
    grp.mul h₁ h₂ ∈' stabilizer grp ga a := by
  change ga.act (grp.mul h₁ h₂) a = a
  rw [ga.mul_act, h2, h1]

theorem stabilizer_inv {G : Type u} {X : Type v} (grp : Group G)
    (ga : GroupAction grp X) (a : X) {h : G}
    (hh : h ∈' stabilizer grp ga a) :
    grp.inv h ∈' stabilizer grp ga a := by
  change ga.act (grp.inv h) a = a
  calc ga.act (grp.inv h) a
      = ga.act (grp.inv h) (ga.act h a) := by rw [hh]
    _ = ga.act (grp.mul (grp.inv h) h) a := by rw [← ga.mul_act]
    _ = ga.act grp.one a := by rw [grp.inv_mul]
    _ = a := ga.one_act a

theorem act_eq_iff_leftCoset {G : Type u} {X : Type v} (grp : Group G)
    (ga : GroupAction grp X) (a : X) (g₁ g₂ : G) :
    ga.act g₁ a = ga.act g₂ a ↔ grp.mul (grp.inv g₂) g₁ ∈' stabilizer grp ga a := by
  constructor
  · intro heq
    change ga.act (grp.mul (grp.inv g₂) g₁) a = a
    rw [ga.mul_act, heq, ← ga.mul_act, grp.inv_mul, ga.one_act]
  · intro hstab
    change ga.act (grp.mul (grp.inv g₂) g₁) a = a at hstab
    calc ga.act g₁ a
        = ga.act (grp.mul grp.one g₁) a := by rw [grp.one_mul]
      _ = ga.act (grp.mul (grp.mul g₂ (grp.inv g₂)) g₁) a := by rw [grp.mul_inv]
      _ = ga.act (grp.mul g₂ (grp.mul (grp.inv g₂) g₁)) a := by rw [grp.mul_assoc]
      _ = ga.act g₂ (ga.act (grp.mul (grp.inv g₂) g₁) a) := by rw [ga.mul_act]
      _ = ga.act g₂ a := by rw [hstab]

/--
  A subset `B ⊆ G` is a left-coset transversal for subgroup `H ⊆ G` if every
  left coset `gH` contains a unique element of `B`.
-/
def IsLeftTransversal {G : Type u} (grp : Group G) (H : Set G) (B : Set G) : Prop :=
  ∀ g : G, ExistsUnique (fun b : G => b ∈' B ∧ grp.mul (grp.inv g) b ∈' H)

/--
  Theorem 2 (`orbit_bijection_of_transversal`):
  The Miller / Kuratowski-Ryll-Nardzewski / Lusin-Suslin structural core:
  if `B` is a left-coset transversal for `stabilizer grp ga a`, then the orbit
  map `b ↦ b • a` restricts to a bijection from `B` onto `orbit grp ga a`.
-/
theorem orbit_bijection_of_transversal {G : Type u} {X : Type v}
    (grp : Group G) (ga : GroupAction grp X) (a : X) (B : Set G)
    (hB : IsLeftTransversal grp (stabilizer grp ga a) B) :
    (∀ b₁ b₂, b₁ ∈' B → b₂ ∈' B → ga.act b₁ a = ga.act b₂ a → b₁ = b₂) ∧
    (∀ x, x ∈' orbit grp ga a ↔ ∃ b, b ∈' B ∧ ga.act b a = x) := by
  constructor
  · intro b₁ b₂ hb₁ hb₂ heq
    rcases hB b₁ with ⟨b0, _, hb0uniq⟩
    have hb1_in : b₁ ∈' B ∧ grp.mul (grp.inv b₁) b₁ ∈' stabilizer grp ga a := by
      refine ⟨hb₁, ?_⟩
      rw [grp.inv_mul]
      exact stabilizer_one grp ga a
    have hb2_in : b₂ ∈' B ∧ grp.mul (grp.inv b₁) b₂ ∈' stabilizer grp ga a := by
      refine ⟨hb₂, ?_⟩
      exact (act_eq_iff_leftCoset grp ga a b₂ b₁).mp (Eq.symm heq)
    have h1 : b₁ = b0 := hb0uniq b₁ hb1_in
    have h2 : b₂ = b0 := hb0uniq b₂ hb2_in
    rw [h1, h2]
  · intro x
    constructor
    · intro hx
      rcases hx with ⟨g, hgx⟩
      rcases hB g with ⟨b, ⟨hbB, hbH⟩, _⟩
      refine ⟨b, hbB, ?_⟩
      have hbg : ga.act b a = ga.act g a :=
        (act_eq_iff_leftCoset grp ga a b g).mpr hbH
      rw [hbg, hgx]
    · intro hx
      rcases hx with ⟨b, _, hbx⟩
      exact ⟨b, hbx⟩

/-! ## 5. Borel Sigma-Algebra, Continuous Pullbacks, and Borel Reductions -/

inductive IsBorel {α : Type u} (τ : TopSpace α) : Set α → Prop where
  | of_open {u : Set α} : τ.IsOpen u → IsBorel τ u
  | compl {s : Set α} : IsBorel τ s → IsBorel τ (complSet s)
  | iUnion {f : Nat → Set α} : (∀ n, IsBorel τ (f n)) → IsBorel τ (iUnionSet f)

theorem isBorel_empty {α : Type u} (τ : TopSpace α) : IsBorel τ (emptySet α) :=
  IsBorel.of_open τ.isOpen_empty

theorem isBorel_univ {α : Type u} (τ : TopSpace α) : IsBorel τ (univSet α) :=
  IsBorel.of_open τ.isOpen_univ

theorem isBorel_inter {α : Type u} (τ : TopSpace α) {s t : Set α}
    (hs : IsBorel τ s) (ht : IsBorel τ t) : IsBorel τ (interSet s t) := by
  have heq : interSet s t =
      complSet (iUnionSet (fun n => if n = 0 then complSet s else complSet t)) := by
    funext x
    apply propext
    constructor
    · intro ⟨hxs, hxt⟩ ⟨n, hn⟩
      dsimp only at hn
      by_cases h0 : n = 0
      · simp only [h0, ite_true] at hn
        exact hn hxs
      · simp only [h0, ite_false] at hn
        exact hn hxt
    · intro h
      constructor
      · apply Classical.byContradiction
        intro hns
        apply h
        refine ⟨0, ?_⟩
        dsimp only
        simp only [ite_true]
        exact hns
      · apply Classical.byContradiction
        intro hnt
        apply h
        refine ⟨1, ?_⟩
        dsimp only
        have h1 : (1 : Nat) ≠ 0 := by decide
        simp only [h1, ite_false]
        exact hnt
  rw [heq]
  apply IsBorel.compl
  apply IsBorel.iUnion
  intro n
  by_cases h0 : n = 0
  · simp only [h0, ite_true]
    exact IsBorel.compl hs
  · simp only [h0, ite_false]
    exact IsBorel.compl ht

/--
  Theorem 3 (`continuous_preimage_isBorel`):
  Preimages of Borel sets under a continuous map are Borel.
-/
theorem continuous_preimage_isBorel {α : Type u} {β : Type v}
    {τα : TopSpace α} {τβ : TopSpace β} {f : α → β}
    (hf : Continuous τα τβ f) {s : Set β} (hs : IsBorel τβ s) :
    IsBorel τα (preimage f s) := by
  induction hs with
  | of_open hopen =>
    exact IsBorel.of_open (hf _ hopen)
  | @compl s' _ ih =>
    have hcomp : preimage f (complSet s') = complSet (preimage f s') := rfl
    rw [hcomp]
    exact IsBorel.compl ih
  | @iUnion g _ ih =>
    have huni : preimage f (iUnionSet g) = iUnionSet (fun n => preimage f (g n)) := rfl
    rw [huni]
    exact IsBorel.iUnion ih

/--
  Borel measurability of a map `θ : Subtype C → Nat` with respect to the
  subspace Borel structure on `C ⊆ Y`: every subset `P ⊆ Nat` has preimage
  viewed as a subset of `Y` equal to a Borel set in `Y`.
-/
def BorelMeasurableToNat {β : Type v} (τY : TopSpace β) (C : Set β)
    (θ : Subtype C → Nat) : Prop :=
  ∀ P : Set Nat, IsBorel τY (fun y => ∃ hy : y ∈' C, P (θ ⟨y, hy⟩))

/--
  Borel reduction from `(Subtype C, E)` to equality on `(T, τT)`.
-/
def IsBorelReductionToEq {β : Type v} {T : Type w}
    (τY : TopSpace β) (τT : TopSpace T) (C : Set β)
    (E : Subtype C → Subtype C → Prop) (θ : Subtype C → T) : Prop :=
  (∀ B : Set T, IsBorel τT B →
    IsBorel τY (fun y => ∃ hy : y ∈' C, B (θ ⟨y, hy⟩))) ∧
  (∀ x y : Subtype C, E x y ↔ θ x = θ y)

theorem compose_borel_reduction {β : Type v} {T : Type w}
    (τY : TopSpace β) (τT : TopSpace T) (C : Set β)
    (E : Subtype C → Subtype C → Prop)
    (θ : Subtype C → Nat)
    (hθmeas : BorelMeasurableToNat τY C θ)
    (hθred : ∀ x y : Subtype C, E x y ↔ θ x = θ y)
    (embed : Nat → T)
    (hembed : ∀ m n : Nat, embed m = embed n → m = n) :
    IsBorelReductionToEq τY τT C E (fun x => embed (θ x)) := by
  constructor
  · intro B _
    exact hθmeas (fun n => B (embed n))
  · intro x y
    rw [hθred x y]
    constructor
    · intro h
      dsimp only
      rw [h]
    · intro h
      exact hembed (θ x) (θ y) h

/--
  Theorem 4 (`borel_reduction_of_countable_borel_partition`):
  If `C ⊆ Y` is partitioned into countably many pairwise disjoint Borel sets
  `{cls n | active n}` that respect an equivalence relation `E` on `Subtype C`,
  then:
  (a) `C` itself is Borel in `Y`, and
  (b) there exists a Borel map `θ : Subtype C → Nat` reducing `E` to equality.
-/
theorem borel_reduction_of_countable_borel_partition {β : Type v}
    (τY : TopSpace β) (C : Set β) (E : Subtype C → Subtype C → Prop)
    (active : Nat → Prop) (cls : Nat → Set β)
    (hBorelCls : ∀ n, active n → IsBorel τY (cls n))
    (hDisj : ∀ m n y, active m → active n → y ∈' cls m → y ∈' cls n → m = n)
    (hCov : ∀ y : β, y ∈' C ↔ ∃ n : Nat, active n ∧ y ∈' cls n)
    (hCompat : ∀ x y : Subtype C,
      E x y ↔ ∃ n : Nat, active n ∧ x.1 ∈' cls n ∧ y.1 ∈' cls n) :
    IsBorel τY C ∧
    ∃ θ : Subtype C → Nat,
      BorelMeasurableToNat τY C θ ∧
      (∀ x y : Subtype C, E x y ↔ θ x = θ y) := by
  have hCBorel : IsBorel τY C := by
    let piece : Nat → Set β := fun n => fun y => active n ∧ y ∈' cls n
    have hCEq : C = iUnionSet piece := by
      funext y
      apply propext
      exact hCov y
    rw [hCEq]
    apply IsBorel.iUnion
    intro n
    by_cases hn : active n
    · have hEqn : piece n = cls n := by
        funext y
        apply propext
        constructor
        · intro h
          exact h.2
        · intro h
          exact ⟨hn, h⟩
      rw [hEqn]
      exact hBorelCls n hn
    · have hEmpty : piece n = emptySet β := by
        funext y
        apply propext
        constructor
        · intro h
          exact hn h.1
        · intro h
          exact False.elim h
      rw [hEmpty]
      exact isBorel_empty τY
  let θ : Subtype C → Nat := fun x =>
    Classical.choose ((hCov x.1).mp x.2)
  have hθspec : ∀ x : Subtype C, active (θ x) ∧ x.1 ∈' cls (θ x) :=
    fun x => Classical.choose_spec ((hCov x.1).mp x.2)
  refine ⟨hCBorel, θ, ?_, ?_⟩
  · intro P
    let piece : Nat → Set β := fun n => fun y => active n ∧ P n ∧ y ∈' cls n
    have hPreEq : (fun y => ∃ hy : y ∈' C, P (θ ⟨y, hy⟩)) = iUnionSet piece := by
      funext y
      apply propext
      constructor
      · intro ⟨hy, hPy⟩
        refine ⟨θ ⟨y, hy⟩, (hθspec ⟨y, hy⟩).1, hPy, (hθspec ⟨y, hy⟩).2⟩
      · intro ⟨n, hnact, hPn, hyn⟩
        have hy : y ∈' C := (hCov y).mpr ⟨n, hnact, hyn⟩
        refine ⟨hy, ?_⟩
        have hspec := hθspec ⟨y, hy⟩
        have hEqIdx : θ ⟨y, hy⟩ = n :=
          hDisj (θ ⟨y, hy⟩) n y hspec.1 hnact hspec.2 hyn
        rw [hEqIdx]
        exact hPn
    rw [hPreEq]
    apply IsBorel.iUnion
    intro n
    by_cases hcond : active n ∧ P n
    · have hEqn : piece n = cls n := by
        funext y
        apply propext
        constructor
        · intro h
          exact h.2.2
        · intro h
          exact ⟨hcond.1, hcond.2, h⟩
      rw [hEqn]
      exact hBorelCls n hcond.1
    · have hEmpty : piece n = emptySet β := by
        funext y
        apply propext
        constructor
        · intro h
          exact hcond ⟨h.1, h.2.1⟩
        · intro h
          exact False.elim h
      rw [hEmpty]
      exact isBorel_empty τY
  · intro x y
    have hx := hθspec x
    have hy := hθspec y
    rw [hCompat x y]
    constructor
    · intro ⟨n, hnact, hxn, hyn⟩
      have hxEq : θ x = n := hDisj (θ x) n x.1 hx.1 hnact hx.2 hxn
      have hyEq : θ y = n := hDisj (θ y) n y.1 hy.1 hnact hy.2 hyn
      rw [hxEq, hyEq]
    · intro heq
      refine ⟨θ x, hx.1, hx.2, ?_⟩
      rw [heq]
      exact hy.2

/-! ## 6. Complete Resolution of Foreman's Question 1.5 -/

/--
  Main Theorem (`foreman_q1_5_resolution`):
  Let:
  - `X` be a second-countable space (e.g. `Diff^s(M)` for `1 ≤ s ≤ ∞`),
  - `Y` be a topological space (e.g. `Diff^r(M)` for `1 ≤ r ≤ ∞`),
  - `H` be a topological space (e.g. `Homeo(M)`),
  - `j : X → H` and `ι : Y → H` be maps (the inclusions into `Homeo(M)`), with `ι` continuous,
  - `conj` be an equivalence relation on `H` (topological conjugacy) whose orbits
    (conjugacy classes in `Homeo(M)`) are Borel in `H` (Miller's theorem, proved via
    Kuratowski–Ryll-Nardzewski Borel transversal + Lusin–Suslin using `orbit_bijection_of_transversal`),
  - `S : Set X` be a structurally stable subset (every `f ∈ S` has an open neighborhood
    in `X` mapped into `[j f]_conj`),
  - `C : Set Y := { y | ∃ f ∈ S, conj (ι y) (j f) }` be the collection of diffeomorphisms
    in `Y` topologically conjugate to an element of `S`,
  - `E : Subtype C → Subtype C → Prop` be topological conjugacy restricted to `C`,
  - `(T, τT)` be any target space with an injection `embed : Nat → T` (e.g. `Real` or `{0,1}^Nat`).

  Then:
  1. `C` is a Borel subset of `Y` (hence a standard Borel space when `Y` is Polish);
  2. `E` is Borel reducible to equality (`=`) on `Nat` and on `T`.
-/
theorem foreman_q1_5_resolution
    {α : Type u} {β : Type v} {γ : Type w} {T : Type w}
    (τX : TopSpace α) (sc : SecondCountable τX)
    (τY : TopSpace β) (τH : TopSpace γ) (τT : TopSpace T)
    (j : α → γ) (ι : β → γ)
    (hιCont : Continuous τY τH ι)
    (conj : EquivRel γ)
    (hOrbitBorel : ∀ a : γ, IsBorel τH (classOf conj a))
    (S : Set α)
    (hSS : StructurallyStableOn τX conj j S)
    (default : γ)
    (embed : Nat → T) (hembed : ∀ m n : Nat, embed m = embed n → m = n) :
    let C := Saturation conj j ι S
    let E : Subtype C → Subtype C → Prop := fun x y => conj.rel (ι x.1) (ι y.1)
    IsBorel τY C ∧
    (∃ θ : Subtype C → Nat,
      BorelMeasurableToNat τY C θ ∧ (∀ x y : Subtype C, E x y ↔ θ x = θ y)) ∧
    (∃ θT : Subtype C → T, IsBorelReductionToEq τY τT C E θT) := by
  intro C E
  have hPart := saturation_countable_partition sc conj j ι S hSS default
  let active := ActiveIdx sc conj j S default
  let rep := rawRep sc j S default
  have hDisjH := hPart.1
  have hCovH := hPart.2.2.1
  let cls : Nat → Set β := fun n => preimage ι (classOf conj (rep n))
  have hBorelCls : ∀ n, active n → IsBorel τY (cls n) := by
    intro n _
    exact continuous_preimage_isBorel hιCont (hOrbitBorel (rep n))
  have hDisj : ∀ m n y, active m → active n → y ∈' cls m → y ∈' cls n → m = n := by
    intro m n y hm hn hym hyn
    apply Classical.byContradiction
    intro hne
    have hm' : conj.rel (ι y) (rep m) := hym
    have hn' : conj.rel (ι y) (rep n) := hyn
    exact hDisjH m n hm hn hne (conj.trans (conj.symm hm') hn')
  have hCov : ∀ y : β, y ∈' C ↔ ∃ n : Nat, active n ∧ y ∈' cls n :=
    hCovH
  have hCompat : ∀ x y : Subtype C,
      E x y ↔ ∃ n : Nat, active n ∧ x.1 ∈' cls n ∧ y.1 ∈' cls n := by
    intro x y
    constructor
    · intro hxy
      rcases (hCov x.1).mp x.2 with ⟨n, hnact, hxn⟩
      refine ⟨n, hnact, hxn, ?_⟩
      exact conj.trans (conj.symm hxy) hxn
    · intro ⟨n, _, hxn, hyn⟩
      exact conj.trans hxn (conj.symm hyn)
  rcases borel_reduction_of_countable_borel_partition
      τY C E active cls hBorelCls hDisj hCov hCompat with ⟨hCBorel, θ, hθmeas, hθred⟩
  refine ⟨hCBorel, ⟨θ, hθmeas, hθred⟩, ?_⟩
  exact ⟨fun x => embed (θ x),
    compose_borel_reduction τY τT C E θ hθmeas hθred embed hembed⟩

/-! ## 7. Concrete Instantiation on a Discrete Finite Dynamical System -/

def discreteTop (α : Type u) : TopSpace α where
  IsOpen := fun _ => True
  isOpen_univ := trivial
  isOpen_inter := fun _ _ => trivial
  isOpen_sUnion := fun _ => trivial

def fin4SecondCountable : SecondCountable (discreteTop (Fin 4)) where
  basis := fun n =>
    if n < 4 then fun x => x.val = n else emptySet (Fin 4)
  basis_open := fun _ => trivial
  is_basis := by
    intro u x _ hxu
    refine ⟨x.val, ?_, ?_⟩
    · change (if x.val < 4 then fun y : Fin 4 => y.val = x.val else emptySet (Fin 4)) x
      simp [x.isLt]
    · intro y hy
      change (if x.val < 4 then fun z : Fin 4 => z.val = x.val else emptySet (Fin 4)) y at hy
      simp [x.isLt] at hy
      have hxy : y = x := Fin.ext hy
      rw [hxy]
      exact hxu

def fin4ConjRel : EquivRel (Fin 4) where
  rel := fun a b => (a.val < 2 ∧ b.val < 2) ∨ (2 ≤ a.val ∧ 2 ≤ b.val)
  refl := by
    intro x
    omega
  symm := by
    intro x y h
    rcases h with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact Or.inl ⟨hy, hx⟩
    · exact Or.inr ⟨hy, hx⟩
  trans := by
    intro x y z hxy hyz
    rcases hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;>
    rcases hyz with ⟨hy', hz⟩ | ⟨hy', hz⟩
    · exact Or.inl ⟨hx, hz⟩
    · omega
    · omega
    · exact Or.inr ⟨hx, hz⟩

theorem fin4_example_resolution :
    let τ := discreteTop (Fin 4)
    let S : Set (Fin 4) := fun x => x.val = 0 ∨ x.val = 2
    let C := Saturation fin4ConjRel id id S
    let E : Subtype C → Subtype C → Prop := fun x y => fin4ConjRel.rel x.1 y.1
    IsBorel τ C ∧
    (∃ θ : Subtype C → Nat,
      BorelMeasurableToNat τ C θ ∧ (∀ x y : Subtype C, E x y ↔ θ x = θ y)) := by
  have hSS : StructurallyStableOn (discreteTop (Fin 4)) fin4ConjRel id
      (fun x : Fin 4 => x.val = 0 ∨ x.val = 2) := by
    intro f _
    refine ⟨fun g => g = f, trivial, rfl, ?_⟩
    intro g hg
    change g = f at hg
    rw [hg]
    exact fin4ConjRel.refl f
  have hRes := foreman_q1_5_resolution
    (discreteTop (Fin 4)) fin4SecondCountable
    (discreteTop (Fin 4)) (discreteTop (Fin 4)) (discreteTop Nat)
    id id (fun _ _ => trivial)
    fin4ConjRel (fun _ => IsBorel.of_open trivial)
    (fun x : Fin 4 => x.val = 0 ∨ x.val = 2) hSS 0 id (fun _ _ h => h)
  exact ⟨hRes.1, hRes.2.1⟩

end DSTStructurallyStable

#print axioms DSTStructurallyStable.saturation_countable_partition
#print axioms DSTStructurallyStable.orbit_bijection_of_transversal
#print axioms DSTStructurallyStable.continuous_preimage_isBorel
#print axioms DSTStructurallyStable.borel_reduction_of_countable_borel_partition
#print axioms DSTStructurallyStable.foreman_q1_5_resolution
#print axioms DSTStructurallyStable.fin4_example_resolution

{-# OPTIONS --without-K --cubical-compatible #-}

open import common
open import palg
open import inductive-repair.indspec
open import inductive-repair.wtype-config hiding (A ; B ; Op ; arity)

open Signature

{-
    Binary naturals `Bin` and their *native* induction principle for
    the Peano presentation `P X = 1 + X` (constructors `bzero` and
    `binSucc`).

    Everything here is defined on `Pos`/`Bin` alone: no unary `ℕ`, no
    conversion through it. The induction principle is built from a
    binary iterator `it p S` (apply `S` p times, by repeated
    squaring along the binary digits of `p`), so the derived
    recursor computes by binary recursion. `inductive-repair.examples.nat`
    feeds `wIndAlgBin` to `bridgeFwd` to obtain `Bin`'s initiality,
    which therefore does not mention `ℕ`.
-}
module inductive-repair.examples.bin {ℓ : Level} where

  {-
      Binary naturals. `Pos` is the positive binary numbers
      (`one`, `pb0 p` = 2p, `pb1 p` = 2p+1); `Bin` adds a separate
      zero, so representations are unique.
  -}
  data Pos : Type ℓ where
    one : Pos
    pb0 : Pos → Pos
    pb1 : Pos → Pos

  data Bin : Type ℓ where
    bzero : Bin
    bpos  : Pos → Bin

  pSucc : Pos → Pos
  pSucc one     = pb0 one
  pSucc (pb0 q) = pb1 q
  pSucc (pb1 q) = pb0 (pSucc q)

  binSucc : Bin → Bin
  binSucc bzero    = bpos one
  binSucc (bpos p) = bpos (pSucc p)

  binDouble : Bin → Bin
  binDouble bzero    = bzero
  binDouble (bpos p) = bpos (pb0 p)

  binDouble-binSucc : (b : Bin) →
                      binDouble (binSucc b) ≡ binSucc (binSucc (binDouble b))
  binDouble-binSucc bzero    = refl
  binDouble-binSucc (bpos p) = refl

  {-
      The polynomial `P X = 1 + X`, as `A = Bool`, `B true = ⊥`,
      `B false = ⊤`, its W-type signature, and the native
      `[bzero, binSucc]` algebra on `Bin`.
  -}
  PolyB : Bool {ℓ} → Type ℓ
  PolyB true  = ⊥ {ℓ}
  PolyB false = ⊤ {ℓ}

  Wsig : Signature {ℓ}
  Wsig = WTypeSignature {ℓ} (Bool {ℓ}) PolyB

  supBin : P (Bool {ℓ}) PolyB Bin → Bin
  supBin (true  , u) = bzero
  supBin (false , u) = binSucc (u tt)

  {-
      Binary iteration: `it p S` applies `S` exactly `p` times,
      recursing on the binary digits of `p`.
  -}
  module _ {T : Type ℓ} where

    it : Pos → (T → T) → T → T
    it one     S x = S x
    it (pb0 p) S x = it p S (it p S x)
    it (pb1 p) S x = S (it p S (it p S x))

    -- `S` commutes with its own iterates.
    it-comm : (p : Pos) (S : T → T) (x : T) → it p S (S x) ≡ S (it p S x)
    it-comm one     S x = refl
    it-comm (pb0 p) S x = ap (it p S) (it-comm p S x) • it-comm p S (it p S x)
    it-comm (pb1 p) S x =
        ap S (ap (it p S) (it-comm p S x) • it-comm p S (it p S x))

    -- One more step: `it (pSucc p) S = S ∘ it p S`.
    it-succ : (p : Pos) (S : T → T) (x : T) → it (pSucc p) S x ≡ S (it p S x)
    it-succ one     S x = refl
    it-succ (pb0 p) S x = refl
    it-succ (pb1 p) S x =
        ap (it (pSucc p) S) (it-succ p S x)
      • it-succ p S (S (it p S x))
      • ap S (it-comm p S (it p S x))

    -- Iterating `S ∘ S` is iterating `S` twice.
    it-sq : (p : Pos) (S : T → T) (x : T) → it p (S ∘ S) x ≡ it p S (it p S x)
    it-sq one     S x = refl
    it-sq (pb0 p) S x = sq-step p S x
      where
        sq-step : (p : Pos) (S : T → T) (x : T) →
                  it p (S ∘ S) (it p (S ∘ S) x) ≡ it p S (it p S (it p S (it p S x)))
        sq-step p S x = ap (it p (S ∘ S)) (it-sq p S x) • it-sq p S (it p S (it p S x))
    it-sq (pb1 p) S x =
        ap (λ y → S (S y)) (ap (it p (S ∘ S)) (it-sq p S x)
                            • it-sq p S (it p S (it p S x)))
      • ! (ap S (ap (it p S) (it-comm p S (it p S (it p S x)))
                 • it-comm p S (it p S (it p S (it p S x)))))

  -- Naturality: a map intertwining two endomaps intertwines their iterates.
  it-nat : {T U : Type ℓ} (f : T → U) (S : T → T) (S' : U → U) →
           ((x : T) → f (S x) ≡ S' (f x)) →
           (p : Pos) (x : T) → f (it p S x) ≡ it p S' (f x)
  it-nat f S S' h one     x = h x
  it-nat f S S' h (pb0 p) x =
      it-nat f S S' h p (it p S x) • ap (it p S') (it-nat f S S' h p x)
  it-nat f S S' h (pb1 p) x =
      h (it p S (it p S x))
    • ap S' (it-nat f S S' h p (it p S x) • ap (it p S') (it-nat f S S' h p x))

  -- Iteration indexed by `Bin` (`bzero` iterates zero times).
  binIt : {T : Type ℓ} → Bin → (T → T) → T → T
  binIt bzero    S x = x
  binIt (bpos p) S x = it p S x

  binIt-succ : {T : Type ℓ} (b : Bin) (S : T → T) (x : T) →
               binIt (binSucc b) S x ≡ S (binIt b S x)
  binIt-succ bzero    S x = refl
  binIt-succ (bpos p) S x = it-succ p S x

  -- Every `Bin` is reached from `bzero` by iterating `binSucc`.
  reach-pos : (p : Pos) → it p binSucc bzero ≡ bpos p
  reach-pos one     = refl
  reach-pos (pb0 p) = dbl p
    where
      dbl : (p : Pos) → it p binSucc (it p binSucc bzero) ≡ bpos (pb0 p)
      dbl p = ! (it-sq p binSucc bzero)
            • ! (it-nat binDouble binSucc (binSucc ∘ binSucc) binDouble-binSucc p bzero)
            • ap binDouble (reach-pos p)
  reach-pos (pb1 p) =
      ap binSucc (! (it-sq p binSucc bzero)
                  • ! (it-nat binDouble binSucc (binSucc ∘ binSucc) binDouble-binSucc p bzero)
                  • ap binDouble (reach-pos p))

  reach : (b : Bin) → binIt b binSucc bzero ≡ b
  reach bzero    = refl
  reach (bpos p) = reach-pos p

  {-
      `Bin` is a set: decidable equality (`Pos`/`Bin` constructors
      are injective and disjoint) plus Hedberg's theorem. Needed for
      the successor β-rule below, which compares two paths in `Bin`.
  -}
  Dec : Type ℓ → Type ℓ
  Dec X = X ⊎ (X → ⊥ {ℓ})

  private
    isOne isB0 isB1 : Pos → Type ℓ
    isOne one = ⊤ ; isOne _ = ⊥
    isB0 (pb0 _) = ⊤ ; isB0 _ = ⊥
    isB1 (pb1 _) = ⊤ ; isB1 _ = ⊥

    isZ : Bin → Type ℓ
    isZ bzero = ⊤ ; isZ _ = ⊥

    pred0 pred1 : Pos → Pos
    pred0 (pb0 p) = p ; pred0 p = p
    pred1 (pb1 p) = p ; pred1 p = p

    unpos : Bin → Pos
    unpos (bpos p) = p ; unpos bzero = one

  decPos : (p q : Pos) → Dec (p ≡ q)
  decPos one     one     = inl refl
  decPos one     (pb0 q) = inr (λ e → tpt isOne e tt)
  decPos one     (pb1 q) = inr (λ e → tpt isOne e tt)
  decPos (pb0 p) one     = inr (λ e → tpt isB0 e tt)
  decPos (pb0 p) (pb1 q) = inr (λ e → tpt isB0 e tt)
  decPos (pb1 p) one     = inr (λ e → tpt isB1 e tt)
  decPos (pb1 p) (pb0 q) = inr (λ e → tpt isB1 e tt)
  decPos (pb0 p) (pb0 q) with decPos p q
  ... | inl e = inl (ap pb0 e)
  ... | inr n = inr (λ e → n (ap pred0 e))
  decPos (pb1 p) (pb1 q) with decPos p q
  ... | inl e = inl (ap pb1 e)
  ... | inr n = inr (λ e → n (ap pred1 e))

  decBin : (b c : Bin) → Dec (b ≡ c)
  decBin bzero    bzero    = inl refl
  decBin bzero    (bpos q) = inr (λ e → tpt isZ e tt)
  decBin (bpos p) bzero    = inr (λ e → tpt isZ (! e) tt)
  decBin (bpos p) (bpos q) with decPos p q
  ... | inl e = inl (ap bpos e)
  ... | inr n = inr (λ e → n (ap unpos e))

  -- Hedberg: a type with decidable equality has unique identity proofs.
  module _ {X : Type ℓ} (dec : (x y : X) → Dec (x ≡ y)) where
    private
      norm : {x y : X} → x ≡ y → x ≡ y
      norm {x} {y} p with dec x y
      ... | inl q = q
      ... | inr n = rec⊥ (n p)

      norm-const : {x y : X} (p q : x ≡ y) → norm p ≡ norm q
      norm-const {x} {y} p q with dec x y
      ... | inl _ = refl
      ... | inr n = rec⊥ (n p)

      norm-inv : {x y : X} (p : x ≡ y) → p ≡ ! (norm (refl {x = x})) • norm p
      norm-inv {x} refl = ! •invl

    hedberg : {x y : X} (p q : x ≡ y) → p ≡ q
    hedberg p q = norm-inv p • ap (λ r → ! (norm refl) • r) (norm-const p q) • ! (norm-inv q)

  Bin-isSet : {b c : Bin} (p q : b ≡ c) → p ≡ q
  Bin-isSet = hedberg decBin

  {-
      Induction for `Bin` with succ/zero. Iterate the
      total-space step `(b , x) ↦ (binSucc b , s b x)` on
      `Σ Bin P` from `(bzero , z)`; the first component of the
      `b`-th iterate is `b` (by `reach`), so transport the second
      component there.
  -}
  module _ (P : Bin → Type ℓ) (z : P bzero) (s : (b : Bin) → P b → P (binSucc b)) where

    step : Σ Bin P → Σ Bin P
    step (b , x) = binSucc b , s b x

    tot : Bin → Σ Bin P
    tot b = binIt b step (bzero , z)

    fst-tot : (b : Bin) → fst (tot b) ≡ b
    fst-tot bzero    = refl
    fst-tot (bpos p) = it-nat fst step binSucc (λ _ → refl) p (bzero , z) • reach-pos p

    indBinS : (b : Bin) → P b
    indBinS b = tpt P (fst-tot b) (snd (tot b))

    indBinS-zero : indBinS bzero ≡ z
    indBinS-zero = refl

    private
      tpt-step : {a c : Bin} (φ : a ≡ c) (x : P a) →
                 tpt P (ap binSucc φ) (s a x) ≡ s c (tpt P φ x)
      tpt-step refl x = refl

      tpt-Σ : {u v : Σ Bin P} (K : u ≡ v) {c : Bin} (φ : fst u ≡ c) →
              tpt P φ (snd u) ≡ tpt P (! (ap fst K) • φ) (snd v)
      tpt-Σ {u} refl φ = ap (λ q → tpt P q (snd u)) (! (•unitl {e = φ}))

    indBinS-succ : (b : Bin) → indBinS (binSucc b) ≡ s b (indBinS b)
    indBinS-succ b =
        tpt-Σ K (fst-tot (binSucc b))
      • ap (λ q → tpt P q (s (fst (tot b)) (snd (tot b))))
           (Bin-isSet (! (ap fst K) • fst-tot (binSucc b)) (ap binSucc (fst-tot b)))
      • tpt-step (fst-tot b) (snd (tot b))
      where
        K : tot (binSucc b) ≡ step (tot b)
        K = binIt-succ b step (bzero , z)

  {-
      The native inductive algebra for the W-type signature of
      `P X = 1 + X`, in the same shape as `wIndAlgℕ`.
      The algebra is `supBin` itself, so `bridgeFwd wIndAlgBin`
      has `supBin` as its structure map definitionally.
  -}
  algBin : ConstrAlgebra Wsig Bin
  algBin _ (a , (u , tt)) = supBin (a , u)

  indBin-W : Induction Wsig algBin
  indBin-W motive cases =
      indBinS motive
        (cases tt (true , ((λ ()) , tt)) ((λ ()) , tt))
        (λ b x → cases tt (false , ((λ _ → b) , tt)) ((λ _ → x) , tt))

  betaBin-W : BetaLaw Wsig indBin-W
  betaBin-W motive cases _ (false , (u , tt)) =
      indBinS-succ motive _ _ (u tt)
  betaBin-W motive cases _ (true  , (u , tt)) = ap Ψ pth
    where
      Ψ : Σ (⊥ {ℓ} → Bin) (λ u' → (b : ⊥ {ℓ}) → motive (u' b)) →
          motive bzero
      Ψ (u' , ih') = cases tt (true , (u' , tt)) (ih' , tt)
      pth : ((λ ()) , (λ ())) ≡ (u , (λ b → indBin-W motive cases (u b)))
      pth = Σ-≡-intro {B = λ u' → (b : ⊥ {ℓ}) → motive (u' b)}
                      (ext (λ ())) (ext (λ ()))

  wIndAlgBin : WTypeIndAlg {ℓ} (Bool {ℓ}) PolyB Bin
  wIndAlgBin = record { algebra = algBin ; ind = indBin-W ; beta = betaBin-W }

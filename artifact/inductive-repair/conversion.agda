{-# OPTIONS --without-K --cubical-compatible #-}

open import common
open import inductive-repair.indspec
open import inductive-repair.config
open import inductive-repair.palg-config
open import inductive-repair.wtype-config hiding (A ; B)

{-
    Conversions between configurations over some signature
    (`SigConfig`) and algebra configurations over some polynomial
    (`PAlgConfig`), in both directions.
-}
module inductive-repair.conversion {l : Level} where

    private variable
      C D : Type l

    {-
        A `SigConfig C D` is a `Config` on `C` and `D` for some
        signature.
    -}
    record SigConfig (C D : Type l) : Type (lsuc l) where
        field
            sig : Signature
            config : Config sig C D

    {-
        A `PAlgConfig C D` is an `AlgConfig` on `C` and `D` for some
        choice of polynomial functor `P`.
    -}
    record PAlgConfig (C D : Type l) : Type (lsuc l) where
        field
            A : Type l
            B : A → Type l
            algConfig : AlgConfig A B C D

    

    {-
        Proposition 3.14 (Algebra Config iff Configuration), (→)
        Given a `SigConfig C D`, we can construct a `PAlgConfig C D`.
    -}
    configToPalg : SigConfig C D → PAlgConfig C D
    configToPalg record { sig = sig ; config = config } =
        record {A = A; B = B; algConfig = algConfig}
        where
            wtypeConfig = allConfigWTypeConfig config
            A = wtypeConfig .fst
            B = wtypeConfig .snd .fst
            algConfig = wToAlg A B (wtypeConfig .snd .snd)


    {-
        Proposition 3.14 (Algebra Config iff Configuration), (←)
        Given a `PAlgConfig C D`, we can construct a `WTypeConfig` on
        its packaged `A` and `B`.
    -}
    palgConfigToConfig : (pcfg : PAlgConfig C D)
                       → WTypeConfig (PAlgConfig.A pcfg) (PAlgConfig.B pcfg) C D
    palgConfigToConfig record { A = A ; B = B ; algConfig = algConfig } =
        record
        { indAlgC = initToHalf.initAlgToIndAlg A B (AlgConfig.initAlgC algConfig)
        ; indAlgD = initToHalf.initAlgToIndAlg A B (AlgConfig.initAlgD algConfig)
        }

    {-
        Proposition 3.14 (Algebra Config iff Configuration), (←),
        stated exactly as in the paper: repackage the W-type
        configuration from `palgConfigToConfig` as a `SigConfig`
        over `WTypeSignature A B`.
    -}
    palgConfigToSigConfig : PAlgConfig C D → SigConfig C D
    palgConfigToSigConfig pcfg = record
        { sig    = WTypeSignature (PAlgConfig.A pcfg) (PAlgConfig.B pcfg)
        ; config = palgConfigToConfig pcfg
        }

# Artifact: Proof Repair and (Co)algebra Equivalences

This artifact is the Agda formalization accompanying the paper. Every
numbered definition, example, proposition, lemma, and theorem in the
paper is mapped below to the Agda declaration that formalizes it, with
its file and line number. Formalization claims made in the prose (outside
numbered environments) are listed as well. The same references are the
blue checkmarks in the paper, which link to rendered HTML at
<https://prt-ema.pages.dev/agda/>.

In the Agda sources, each declaration listed in the tables carries a
comment directly above it naming the paper item, e.g.
`-- Theorem 3.11 (W-type Configurations are Unique Algebra Equivalences)`.

The artifact is released under the BSD 3-Clause license (see `LICENSE`).

## Contents

1. [Getting started](#getting-started)
2. [Axioms and trusted base](#axioms-and-trusted-base)
3. [Layout](#layout)
4. [Checking a claim](#checking-a-claim)
5. [Section 1: Introduction](#section-1-introduction)
6. [Section 2: Configurations](#section-2-proof-repair-via-configurations)
7. [Section 3: Inductive types and initial algebras](#section-3-algebraic-foundations-for-proof-repair)
8. [Section 4: Coinductive types and final coalgebras](#section-4-coinductive-types-and-final-coalgebras)
9. [What is not formalized, and other notes](#what-is-not-formalized-and-other-notes)
10. [Names in the paper's listings vs. Agda names](#names-in-the-papers-listings-vs-agda-names)

## Getting started

**Requirements.** Agda **2.7.0.1**.

### Installing Agda

Installing Agda 2.7.0.1 is all that is needed.

The quickest route is the **pre-built Agda 2.7.0.1 release** from
GitHub (described under Option 1 https://agda.readthedocs.io/en/latest/getting-started/installation.html), available for Windows (x86-64), macOS (Apple Silicon) and Linux
(x86-64). There is no pre-built 2.7.0.1 for Intel Macs or arm64 Linux; on
those, [build from source](#building-from-source-macos-and-linux) instead.

Each block below downloads and unpacks Agda into the current directory
and makes it available **in the current terminal**. The 2.7.0.1 binaries
need two settings: `bin/` on the `PATH`, and the environment variable
`Agda_datadir` pointing at the unpacked `data/` directory (without it,
`agda` stops with "The lib directory ... does not exist").

#### Pre-built binary: macOS (Apple Silicon)

```
curl -LO https://github.com/agda/agda/releases/download/v2.7.0.1/Agda-v2.7.0.1-macOS.tar.xz
tar xJf Agda-v2.7.0.1-macOS.tar.xz
chmod -R u+w Agda-v2.7.0.1/lib
xattr -rc Agda-v2.7.0.1/bin Agda-v2.7.0.1/lib
export PATH="$PWD/Agda-v2.7.0.1/bin:$PATH"
export Agda_datadir="$PWD/Agda-v2.7.0.1/data"
agda --version
```

The `xattr -rc` line removes macOS's download quarantine. The binary is
not notarized, so if the archive was downloaded with a web browser, macOS
otherwise refuses to run it.

#### Pre-built binary: Linux (x86-64)

```
curl -LO https://github.com/agda/agda/releases/download/v2.7.0.1/Agda-v2.7.0.1-linux.tar.xz
tar xJf Agda-v2.7.0.1-linux.tar.xz
export PATH="$PWD/Agda-v2.7.0.1/bin:$PATH"
export Agda_datadir="$PWD/Agda-v2.7.0.1/data"
agda --version
```

The binary is statically linked and needs no other libraries
(`xz-utils` is needed to unpack the archive).

#### Pre-built binary: Windows (x86-64)

In PowerShell:

```
Invoke-WebRequest https://github.com/agda/agda/releases/download/v2.7.0.1/Agda-v2.7.0.1-win64.zip -OutFile Agda-v2.7.0.1-win64.zip
Expand-Archive Agda-v2.7.0.1-win64.zip -DestinationPath .
$env:Path = "$PWD\Agda-v2.7.0.1\bin;$env:Path"
$env:Agda_datadir = "$PWD\Agda-v2.7.0.1\data"
chcp 65001
agda --version
```

`chcp 65001` switches the console to UTF-8, since Agda's messages contain
Unicode (`≃`, `Σ`, `ℓ`, …); run it in every new PowerShell window.

Each block should end by printing `Agda version 2.7.0.1` (on macOS and
Windows followed by a commit hash and build flags).

**In a new terminal**, the two settings are gone. Either repeat the two
`export` (or `$env:`) lines, using the absolute path of the unpacked
`Agda-v2.7.0.1` directory, or add them to your shell profile
(`~/.zshrc`, `~/.bashrc`, or your PowerShell `$PROFILE`).

#### Building from source: macOS and Linux

Use this if no pre-built binary fits your machine (Intel Macs, arm64
Linux), or if the binary does not run. It compiles Agda, which takes
roughly 10–30 minutes. We tested these steps, exactly as written, on
macOS 15 (Apple Silicon) and on clean Ubuntu 24.04 (x86-64 and arm64).

1. **Install GHC and cabal** with [GHCup](https://www.haskell.org/ghcup/):

   ```
   curl --proto '=https' --tlsv1.2 -sSf https://get-ghcup.haskell.org | sh
   source ~/.ghcup/env
   ghcup install ghc 9.6.7
   ghcup set ghc 9.6.7
   ghcup install cabal 3.12.1.0
   ghcup set cabal 3.12.1.0
   ```

   On Linux, GHC needs a few system libraries first (on Debian/Ubuntu:
   `sudo apt install build-essential curl libffi-dev libgmp-dev
   libncurses-dev zlib1g-dev`). On macOS you need the Xcode command-line
   tools (`xcode-select --install`).

2. **Build and install Agda 2.7.0.1** from Hackage. This compiles Agda
   from source:

   ```
   cabal update
   cabal install Agda-2.7.0.1
   ```

   The `agda` executable is installed into `~/.cabal/bin`, which
   `source ~/.ghcup/env` (step 1) puts on your `PATH`. In a new terminal,
   run `source ~/.ghcup/env` again (or accept the installer's offer to add
   it to your shell profile).

3. **Check the installation:**

   ```
   agda --version
   ```

   should print `Agda version 2.7.0.1`.

#### Building from source: Windows

These steps use GHCup's Windows installer from PowerShell. We tested them
on a clean GitHub Actions `windows-latest` runner (Windows Server).

1. **Install GHCup.** Open PowerShell as a normal user (not as
   Administrator) and run the installer command given on the
   [GHCup install page](https://www.haskell.org/ghcup/install/):

   ```
   Set-ExecutionPolicy Bypass -Scope Process -Force;[System.Net.ServicePointManager]::SecurityProtocol = [System.Net.ServicePointManager]::SecurityProtocol -bor 3072; try { & ([ScriptBlock]::Create((Invoke-WebRequest https://www.haskell.org/ghcup/sh/bootstrap-haskell.ps1 -UseBasicParsing))) -Interactive -DisableCurl } catch { Write-Error $_ }
   ```

   Accept the defaults. This installs GHCup (by default under `C:\ghcup`)
   together with an MSYS2 environment that GHC and cabal use to compile C
   code, and adds the necessary directories to your user `PATH`. When it
   finishes, **close PowerShell and open a new window** so the new `PATH`
   takes effect.

2. **Install GHC and cabal** (in the new PowerShell window):

   ```
   ghcup install ghc 9.6.7
   ghcup set ghc 9.6.7
   ghcup install cabal 3.12.1.0
   ghcup set cabal 3.12.1.0
   ```

3. **Build and install Agda 2.7.0.1:**

   ```
   cabal update
   cabal install Agda-2.7.0.1
   ```

   With GHCup's defaults, `agda.exe` is installed into `C:\cabal\bin`,
   which the GHCup installer already put on your `PATH`. Open a new
   PowerShell window and run `agda --version`; it should print
   `Agda version 2.7.0.1`. If the command is not found, add the directory
   named in the last lines of the `cabal install` output to your user
   `PATH` (Start → "Edit environment variables for your account" →
   `Path` → New), then open a new window.

4. **Use a UTF-8 console.** Agda's messages for this artifact contain
   Unicode (`≃`, `Σ`, `ℓ`, …). Windows consoles often default to a legacy
   code page, in which GHC programs can fail when printing such
   characters, with an error like `hPutChar: invalid argument`. As a
   precaution, switch the console to UTF-8 before running Agda:

   ```
   chcp 65001
   ```

Then type-check the artifact as below (`agda everything.agda` from inside
this directory works the same in PowerShell).

If the Agda build fails with errors about file paths being too long,
enable long path support in Windows (search for "Enable Win32 long
paths" / the `LongPathsEnabled` registry setting) and run the
`cabal install` command again.

#### Notes for all platforms

Pre-built packages (Homebrew, apt, Nix) are also fine **if** they provide
exactly version 2.7.0.1; check with `agda --version`. Distribution
packages are often a different version.

An existing `~/.agda/libraries` or `~/.agda/defaults` (for example one
registering the standard library) does no harm: `prt-artifact.agda-lib`
declares no dependencies.

### Evaluating/Type-checking the artifact

**Type-check everything.** From inside this directory:

```
agda everything.agda
```

`everything.agda` imports every module. A clean check (no `_build/`
cache) took about 20 seconds on our machine and finishes with no errors
and no warnings. Run it from inside this directory, so that
`prt-artifact.agda-lib` is the library file in scope.

**Browse.** To regenerate the HTML rendering locally:

```
agda --html --html-dir=html everything.agda
```

then open `html/everything.html`.

## Axioms and trusted base

* **Inductive development** (`common.agda`, `palg.agda`,
  `inductive-repair/`). Checked with `--without-K --cubical-compatible`,
  i.e. intensional Martin-Löf type theory with no K and no univalence. Its
  only postulates are function extensionality and its two coherence
  rules, the computation rule on `happly` and the uniqueness rule, in
  [common.agda:185-190](common.agda#L185).
  These are the axioms named in the paper's "Type Theory, Notation, and
  Conventions" paragraph (Section 1) and in Section 3.4 ("Repair without
  Univalence").
* **Coinductive development** (`coinductive-repair/`). Every file is
  checked with `--cubical --guardedness --safe`.
* There are no `TERMINATING`, `NO_POSITIVITY_CHECK`, `REWRITE`, or other
  unsafe pragmas anywhere.
* The two example files `inductive-repair/examples/{nat,finvec}.agda`
  pass `-WnoUnsupportedIndexedMatch`, which only silences a warning
  about cubical-compatible matching on `Fin`/`Vec` indices.

### Soundness checks

Run these from inside this directory. The expected output is shown
below each command.

1. **Everything type-checks.** `agda everything.agda` (see
   [Evaluating/Type-checking the artifact](#evaluatingtype-checking-the-artifact))
   finishes with exit code 0. This also rules out unfinished proofs:
   Agda refuses to import a module that still contains an open hole
   (`{! !}` or `?`) or an unsolved metavariable.

2. **The only postulates are the three funext axioms.**

   ```
   grep -rnw 'postulate' --include='*.agda' .
   ```

   ```
   ./common.agda:185:postulate
   ./coinductive-repair/coherence.agda:308:            postulate — the head-cell wall and the
   ```

   (The two lines may appear in either order.) The first is the block declaring `ext`, `happlyExt` and
   `extHapply` ([common.agda:185-190](common.agda#L185)); the second is
   inside a comment (`{- … -}`), not a declaration.

3. **No unsafe pragmas or options** (termination/positivity checking
   switched off, rewrite rules, `--type-in-type`, unsolved metas
   allowed, …). This prints nothing:

   ```
   grep -rnE 'TERMINATING|NO_POSITIVITY_CHECK|NO_UNIVERSE_CHECK|POLARITY|INJECTIVE|REWRITE|type-in-type|allow-unsolved-metas|allow-incomplete-matches|no-termination-check|no-positivity-check|rewriting|omega-in-omega' --include='*.agda' .
   ```

4. **No open holes.** This prints nothing:

   ```
   grep -rn '{!' --include='*.agda' .
   ```

5. **The coinductive development is `--safe`.** Agda's `--safe` flag
   itself rejects postulates and unsafe pragmas, so these eight files are
   checked by Agda, not only by `grep`:

   ```
   grep -rlE 'OPTIONS.*--safe' --include='*.agda' .
   ```

   lists all eight files in `coinductive-repair/` (including
   `examples/stream.agda`). The inductive files cannot use `--safe`
   because they import the funext postulates from `common.agda`.

On Windows (PowerShell), the same checks can be run with `Select-String`
(we have not tested these PowerShell versions):

```
Get-ChildItem -Recurse -Filter *.agda | Select-String -Pattern '\bpostulate\b'
Get-ChildItem -Recurse -Filter *.agda | Select-String -Pattern 'TERMINATING|NO_POSITIVITY_CHECK|NO_UNIVERSE_CHECK|POLARITY|INJECTIVE|REWRITE|type-in-type|allow-unsolved-metas|allow-incomplete-matches|no-termination-check|no-positivity-check|rewriting|omega-in-omega'
Get-ChildItem -Recurse -Filter *.agda | Select-String -SimpleMatch '{!'
Get-ChildItem -Recurse -Filter *.agda | Select-String -Pattern 'OPTIONS.*--safe' -List
```

## Layout

| Path | Contents |
|------|----------|
| `LICENSE` | BSD 3-Clause license. |
| `everything.agda` | Imports every module; the type-checking entry point. |
| `common.agda` | Base types, path algebra, transport lemmas, funext postulates, bi-invertible equivalences `_≃_`. |
| `palg.agda` | Polynomial functors, P-algebras, homomorphisms, algebra equivalences, homotopy-initiality (§3.1). |
| `inductive-repair/indspec.agda` | Constructor arities, signatures, constructor algebras, induction principles, `IndAlg` (§2). |
| `inductive-repair/config.agda` | Configurations and Proposition 2.4. |
| `inductive-repair/coherence.agda` | PUMPKIN Pi correctness conditions (Proposition 2.3). |
| `inductive-repair/indalg-prop.agda` | Uniqueness of the induction structure on a fixed algebra (used by `config.agda`). |
| `inductive-repair/repair-ops.agda` | `repair-Π`: transferring a theorem across a configuration. |
| `inductive-repair/wtype-config.agda` | W-type configurations (Definition 3.9, Lemma 3.10). |
| `inductive-repair/palg-config.agda` | Algebra configurations, `foldSwap` (Definition 3.13, Proposition 3.15). |
| `inductive-repair/palg-coherence.agda` | Correctness conditions derived from initiality alone (§3.3). |
| `inductive-repair/bridge.agda` | Carrier-level bridge `WTypeIndAlg A B C ≃ InitAlgOn A B C` (Awodey–Gambino–Sojakova). |
| `inductive-repair/alg-iso.agda` | Algebra-equivalence lemmas, uniqueness of repair. |
| `inductive-repair/conversion.agda` | Proposition 3.14. |
| `inductive-repair/config-alg-equiv.agda` | Theorem 3.11. |
| `inductive-repair/examples/bin.agda` | `Bin`/`Pos`, the polynomial `1 + X`, and `Bin`'s native induction principle (binary iteration, no `ℕ`), used for `BinInit`. |
| `inductive-repair/examples/nat.agda` | Running example `Nat`/`Bin` (Introduction, Examples 3.3, 3.5, 3.8, 3.12). |
| `inductive-repair/examples/finvec.agda` | `Vec A n` vs. `Fin n → A` case study (§2). |
| `coinductive-repair/cubical-common.agda` | Cubical basics: paths, h-levels, `_≃_`, `_↔_`. |
| `coinductive-repair/mtype.agda` | The coinductive record `M A B` and its corecursor. |
| `coinductive-repair/coalg.agda` | Coalgebras, finality, bisimulation, M-rules, Theorem 4.21 (§4.1, §4.3–4.4). |
| `coinductive-repair/config.agda` | Destructor algebras, coinductive configurations, derived (2-D) coinduction (§4.3). |
| `coinductive-repair/coherence.agda` | Coinductive correctness conditions (Proposition 4.19). |
| `coinductive-repair/mtype-config.agda` | M-type configurations (Lemma 4.23). |
| `coinductive-repair/coconfig-coalg-equiv.agda` | Coalgebra configurations, coalgebra equivalences, Theorem 4.24. |
| `coinductive-repair/examples/stream.agda` | Running example `Stream`/`Stream'` (Examples 4.2–4.20). |

In the tables below, paths are relative to this directory and line
numbers point at the line holding the declaration's name.

## Checking a claim

The tables in the next four sections list, for each claim in the paper,
the Agda declaration that formalizes it. To check a claim:

1. Type-check the artifact as described in
   [Evaluating/Type-checking the artifact](#evaluatingtype-checking-the-artifact).
   A successful run means every declaration below is proven: Agda
   rejects any module with an unfinished proof (an open `{! !}` hole or
   unsolved metavariable), and the only assumptions are those listed in
   [Axioms and trusted base](#axioms-and-trusted-base).
2. Open the listed `file:line` (or follow the link) and compare the
   declaration's type with the statement in the paper. The comment
   directly above it names the paper item, e.g. `-- Theorem 3.11 (...)`.
   Where the Agda statement differs in form from the paper, the table
   says how (for example, heterogeneous equality in Proposition 2.3, or
   the Agda name of an object written differently in the paper).

## Section 1: Introduction

| Paper | Agda | Location |
|-------|------|----------|
| Motivating example `Nat`/`Bin` | module `inductive-repair.examples.nat` | [inductive-repair/examples/nat.agda](inductive-repair/examples/nat.agda) |
| | `Bin` (with `Pos`) | [inductive-repair/examples/bin.agda:35](inductive-repair/examples/bin.agda#L35) |
| | `isZeroN`, `isZeroB` (pattern-matching versions) | [inductive-repair/examples/nat.agda:442](inductive-repair/examples/nat.agda#L442), [:446](inductive-repair/examples/nat.agda#L446) |
| | `zUnit` (named `zero-is-unit`) | [inductive-repair/examples/nat.agda:471](inductive-repair/examples/nat.agda#L471) |
| | `zUnitB-nat b = zUnit (toNat b)` (named `zero-is-unit-Bin`, via `repair-Π`) | [inductive-repair/examples/nat.agda:478](inductive-repair/examples/nat.agda#L478), [inductive-repair/repair-ops.agda:22](inductive-repair/repair-ops.agda#L22) |
| Conventions: only axioms are funext + its two rules | see [Axioms](#axioms-and-trusted-base) | [common.agda:185](common.agda#L185) |

## Section 2: Proof Repair via Configurations

| Paper | Agda | Location |
|-------|------|----------|
| **Definition 2.1** (Constructor Algebra) | `ConstrArity` (`Done`/`Nonrec`/`Rec`) | [inductive-repair/indspec.agda:30](inductive-repair/indspec.agda#L30) |
| | `Signature` (record with `Op`, `arity`) | [inductive-repair/indspec.agda:40](inductive-repair/indspec.agda#L40) |
| | `Args` | [inductive-repair/indspec.agda:52](inductive-repair/indspec.agda#L52) |
| | `ConstrAlgebra` | [inductive-repair/indspec.agda:62](inductive-repair/indspec.agda#L62) |
| `mapArgs` and its functoriality (text after Def. 2.1) | `mapArgs` | [inductive-repair/indspec.agda:69](inductive-repair/indspec.agda#L69) |
| | preserves composition: `mapArgs-∘` | [inductive-repair/indspec.agda:78](inductive-repair/indspec.agda#L78) |
| | preserves identities: `mapArgs-id` | [inductive-repair/indspec.agda:286](inductive-repair/indspec.agda#L286) |
| | carries `X ≃ Y` to `Args cs X ≃ Args cs Y`: `mapArgs-eqv` | [inductive-repair/indspec.agda:261](inductive-repair/indspec.agda#L261) |
| **Definition 2.2** (Configuration) | `IH` (named `IHs`) | [inductive-repair/indspec.agda:90](inductive-repair/indspec.agda#L90) |
| | cases of an eliminator: `Cases` | [inductive-repair/indspec.agda:102](inductive-repair/indspec.agda#L102) |
| | `Ind` (named `Induction`) | [inductive-repair/indspec.agda:113](inductive-repair/indspec.agda#L113) |
| | canonical IHs `ih̄`: `mkIHs` | [inductive-repair/indspec.agda:124](inductive-repair/indspec.agda#L124) |
| | β law (named `BetaLaw`) | [inductive-repair/indspec.agda:137](inductive-repair/indspec.agda#L137) |
| | `IndAlg` (fields `algebra`, `ind`, `beta`) | [inductive-repair/indspec.agda:189](inductive-repair/indspec.agda#L189) |
| | `Config` (fields `indAlgC`, `indAlgD`) | [inductive-repair/config.agda:28](inductive-repair/config.agda#L28) |
| **Proposition 2.3** (Correctness Conditions) | module `Coherence cfg` | [inductive-repair/coherence.agda:27](inductive-repair/coherence.agda#L27) |
| | (1) `constr_ok`: `constr-ok` (the heterogeneous form noted in the paper) | [inductive-repair/coherence.agda:44](inductive-repair/coherence.agda#L44) |
| | (2) `iota_ok`: `beta-ok-C`, `beta-ok-D` | [inductive-repair/coherence.agda:57](inductive-repair/coherence.agda#L57), [:60](inductive-repair/coherence.agda#L60) |
| | (3) `elim_ok`: `elim-ok`; the transported cases `φ* cs_D` are `deriveCasesC` | [inductive-repair/coherence.agda:93](inductive-repair/coherence.agda#L93), [:80](inductive-repair/coherence.agda#L80) |
| **Proposition 2.4** (Configurations and Inductive Equivalences are Equivalent) | `configEquiv : (IndAlg sig C × (C ≃ D)) ≃ Config sig C D` | [inductive-repair/config.agda:336](inductive-repair/config.agda#L336) |
| | the two maps: `equivToConfig`, `configToEquiv` | [inductive-repair/config.agda:203](inductive-repair/config.agda#L203), [:214](inductive-repair/config.agda#L214) |
| | proof sketch: `fold`, its β rule `fold-β`, uniqueness `fold-unique` | [inductive-repair/indspec.agda:200](inductive-repair/indspec.agda#L200), [:209](inductive-repair/indspec.agda#L209), [:320](inductive-repair/indspec.agda#L320) |
| `Eta` data of prior work is redundant (footnote; conjecture of Viola et al.) | `IndAlg.eta` derives `EtaLaw` from the other fields | [inductive-repair/indspec.agda:223](inductive-repair/indspec.agda#L223), [:150](inductive-repair/indspec.agda#L150) |
| `Vec A n` vs. `Fin n → A` case study, repaired index by index | `finVecConfig : (n : ℕ) → Config (sig n) (Vec A n) (FinSet n A)` | [inductive-repair/examples/finvec.agda:136](inductive-repair/examples/finvec.agda#L136) |
| | correctness conditions at each `n`: `CoherenceFV` | [inductive-repair/examples/finvec.agda:147](inductive-repair/examples/finvec.agda#L147) |

## Section 3: Algebraic Foundations for Proof Repair

| Paper | Agda | Location |
|-------|------|----------|
| **Definition 3.1** (Polynomial Endofunctor) | `P` | [palg.agda:17](palg.agda#L17) |
| | `P-map`, functor laws `P-∘`, `P-id` | [palg.agda:22](palg.agda#L22), [:28](palg.agda#L28), [:37](palg.agda#L37) |
| **Definition 3.2** (P-algebra) | `P-Alg` | [palg.agda:70](palg.agda#L70) |
| **Example 3.3** (Nat Algebra) | `1 + X` is the polynomial `(Bool, PolyB)` | [inductive-repair/examples/bin.agda:62](inductive-repair/examples/bin.agda#L62) |
| | `Nat` algebra: `supℕ` (W-type form) / `pointEndo zero succ` | [inductive-repair/examples/nat.agda:136](inductive-repair/examples/nat.agda#L136), [:238](inductive-repair/examples/nat.agda#L238) |
| | `Bin` algebra `[bzero, binSucc]`: `supBin` | [inductive-repair/examples/bin.agda:69](inductive-repair/examples/bin.agda#L69) |
| **Definition 3.4** (Algebra Homomorphism) | `isAlgHom` | [palg.agda:85](palg.agda#L85) |
| | `AlgHom` | [palg.agda:96](palg.agda#L96) |
| | composition `AlgHom-∘`, identity `id-hom` | [palg.agda:103](palg.agda#L103), [:148](palg.agda#L148) |
| **Example 3.5** (Nat Homomorphism) | `fromNat-hom` | [inductive-repair/examples/nat.agda:268](inductive-repair/examples/nat.agda#L268) |
| **Definition 3.6** (Algebra Equivalence) | `isAlgEquiv` | [palg.agda:157](palg.agda#L157) |
| | `AlgEquiv` | [palg.agda:166](palg.agda#L166) |
| | "the carrier maps form a type equivalence": `algEquivToTypeEquiv` | [inductive-repair/config-alg-equiv.agda:45](inductive-repair/config-alg-equiv.agda#L45) |
| **Definition 3.7** (Homotopy-initial Algebra) | `isInitAlg` | [palg.agda:123](palg.agda#L123) |
| **Example 3.8** (Motivating Example with Initial Algebras) | `NatInit`: `ℕ-InitAlgOn` | [inductive-repair/examples/nat.agda:164](inductive-repair/examples/nat.agda#L164) |
| | `BinInit`: `Bin-InitAlgOn`, `Bin-InitAlg` | [inductive-repair/examples/nat.agda:179](inductive-repair/examples/nat.agda#L179), [:183](inductive-repair/examples/nat.agda#L183) |
| | `BinInit` is proved natively, not transported from `Nat`: `Bin-InitAlgOn = bridgeFwd wIndAlgBin`, where `wIndAlgBin` is `Bin`'s own induction principle (`indBinS`, by binary iteration `it`; the β rule uses `Bin-isSet`, via Hedberg) | [inductive-repair/examples/bin.agda:293](inductive-repair/examples/bin.agda#L293), [:241](inductive-repair/examples/bin.agda#L241), [:79](inductive-repair/examples/bin.agda#L79), [:219](inductive-repair/examples/bin.agda#L219) |
| | the repaired programs compute natively, by `refl` on closed inputs: `recBin-five`, `isZeroBinAlg-five`, `+B-five` | [inductive-repair/examples/nat.agda:405](inductive-repair/examples/nat.agda#L405) |
| | `recNat`, `recNat-zero`, `recNat-succ` | [inductive-repair/examples/nat.agda:243](inductive-repair/examples/nat.agda#L243), [:248](inductive-repair/examples/nat.agda#L248), [:254](inductive-repair/examples/nat.agda#L254) |
| | `indNat` (named `indNatIndAlg`), `indNat-zero`, `indNat-succ` | [inductive-repair/examples/nat.agda:286](inductive-repair/examples/nat.agda#L286), [:291](inductive-repair/examples/nat.agda#L291), [:297](inductive-repair/examples/nat.agda#L297) |
| | `isZeroN` (named `isZeroNAlg`), `+` (named `_+N_`), `zUnit` (named `zero-is-unitAlg`) | [inductive-repair/examples/nat.agda:305](inductive-repair/examples/nat.agda#L305), [:308](inductive-repair/examples/nat.agda#L308), [:313](inductive-repair/examples/nat.agda#L313) |
| | repaired: `recBin`, `recBin-zero`, `recBin-succ` | [inductive-repair/examples/nat.agda:355](inductive-repair/examples/nat.agda#L355), [:358](inductive-repair/examples/nat.agda#L358), [:364](inductive-repair/examples/nat.agda#L364) |
| | repaired: `indBin`, `isZeroB` (named `isZeroBinAlg`), `zUnitB` | [inductive-repair/examples/nat.agda:370](inductive-repair/examples/nat.agda#L370), [:379](inductive-repair/examples/nat.agda#L379), [:385](inductive-repair/examples/nat.agda#L385) |
| **Definition 3.9** (W-type Configurations) | `WTypeArity` | [inductive-repair/wtype-config.agda:20](inductive-repair/wtype-config.agda#L20) |
| | `WTypeSignature`, `WTypeIndAlg` | [inductive-repair/wtype-config.agda:23](inductive-repair/wtype-config.agda#L23), [:27](inductive-repair/wtype-config.agda#L27) |
| | `WTypeConfig` | [inductive-repair/wtype-config.agda:31](inductive-repair/wtype-config.agda#L31) |
| **Lemma 3.10** (Configurations Faithfully Embed into W-type Configurations) | the polynomial: `A`, `B` (using `recPos`) | [inductive-repair/wtype-config.agda:277](inductive-repair/wtype-config.agda#L277), [:280](inductive-repair/wtype-config.agda#L280), [:44](inductive-repair/wtype-config.agda#L44) |
| | the embedding `Config sig C D → Σ A Σ B WTypeConfig A B C D`: `allConfigWTypeConfig` | [inductive-repair/wtype-config.agda:421](inductive-repair/wtype-config.agda#L421) |
| | faithfulness `φ_W = φ`, `ψ_W = ψ`: `wtypeConfigEquivAgree-f`, `wtypeConfigEquivAgree-g` | [inductive-repair/wtype-config.agda:433](inductive-repair/wtype-config.agda#L433), [:438](inductive-repair/wtype-config.agda#L438) |
| **Theorem 3.11** (W-type Configurations are Unique Algebra Equivalences) | `wtypeConfigEqv : WTypeConfig A B C D ≃ AlgInitEquiv A B C D` | [inductive-repair/config-alg-equiv.agda:257](inductive-repair/config-alg-equiv.agda#L257) |
| | right-hand side `Σ σ_C Σ σ_D (AlgEquiv … × isInitAlg …)`: `AlgInitEquiv` | [inductive-repair/config-alg-equiv.agda:118](inductive-repair/config-alg-equiv.agda#L118) |
| | proof sketch: carrier-level bridge `bridgeEqv`; pairs of initial algebras vs. one initial algebra plus an iso, `fullAlgIso` | [inductive-repair/bridge.agda:470](inductive-repair/bridge.agda#L470), [inductive-repair/config-alg-equiv.agda:168](inductive-repair/config-alg-equiv.agda#L168) |
| | uniqueness: `isContr-AlgEquiv` (via `isProp-AlgEquiv`) | [inductive-repair/alg-iso.agda:304](inductive-repair/alg-iso.agda#L304), [:258](inductive-repair/alg-iso.agda#L258) |
| **Example 3.12** (Motivating Example with Algebra Equivalence) | `toNat/fromNat : Nat ≃ Bin`: `nat-bin-eqv` (homomorphism: `fromNat-hom`) | [inductive-repair/examples/nat.agda:115](inductive-repair/examples/nat.agda#L115) |
| | `recNatSwap` | [inductive-repair/examples/nat.agda:422](inductive-repair/examples/nat.agda#L422) |
| | `isZeroCoh` | [inductive-repair/examples/nat.agda:435](inductive-repair/examples/nat.agda#L435) |
| | `zUnitB-nat : (b : Bin) → toNat b + zero ≡ toNat b` (named `zero-is-unit-Bin`) | [inductive-repair/examples/nat.agda:478](inductive-repair/examples/nat.agda#L478) |
| | `zUnitCoh` (named `zero-is-unit-Bin-coh`) | [inductive-repair/examples/nat.agda:488](inductive-repair/examples/nat.agda#L488) |
| **Definition 3.13** (Algebra Configuration) | `InitAlgOn` (record with `sup`, `isInit`) | [palg.agda:141](palg.agda#L141) |
| | `AlgConfig` | [inductive-repair/palg-config.agda:23](inductive-repair/palg-config.agda#L23) |
| The repair map of an algebra configuration is an algebra isomorphism (§3.3) | `algConfigToAlgEquiv` | [inductive-repair/palg-config.agda:234](inductive-repair/palg-config.agda#L234) |
| All three correctness conditions follow from the two initial algebras alone (§3.3) | module `AlgCoherence`; `constr_ok` is `constr-ok-init` | [inductive-repair/palg-coherence.agda:41](inductive-repair/palg-coherence.agda#L41), [:64](inductive-repair/palg-coherence.agda#L64) |
| **Proposition 3.14** (Algebra Config iff Configuration) | (→) `configToPalg` | [inductive-repair/conversion.agda:44](inductive-repair/conversion.agda#L44) |
| | (←) `palgConfigToConfig`, which lands on a W-type signature as the proof sketch says | [inductive-repair/conversion.agda:59](inductive-repair/conversion.agda#L59) |
| | (←) packaged as a `SigConfig` over `WTypeSignature A B`: `palgConfigToSigConfig` | [inductive-repair/conversion.agda:73](inductive-repair/conversion.agda#L73) |
| **Proposition 3.15** (Repair by Instantiation) | `foldSwap` | [inductive-repair/palg-config.agda:272](inductive-repair/palg-config.agda#L272) |
| Induction is a fold into the total-space algebra (§3.3, after Prop. 3.15) | `bridgeBwd` (= `initToHalf.initAlgToIndAlg`) | [inductive-repair/bridge.agda:40](inductive-repair/bridge.agda#L40) |
| §3.4 Repair without Univalence | the whole inductive development; see [Axioms](#axioms-and-trusted-base) | [common.agda:185](common.agda#L185) |

## Section 4: Coinductive Types and Final Coalgebras

The coinductive files redefine `P` and its action (`P-mor`, the paper's
`P-map`) at [coinductive-repair/coalg.agda:48](coinductive-repair/coalg.agda#L48)
and [:51](coinductive-repair/coalg.agda#L51), for Cubical Agda.

| Paper | Agda | Location |
|-------|------|----------|
| `Stream`, `cons`, `streamComp`, `Stream'` (§4 opening listings) | `Stream`, `cons`, `streamComp`, `Stream'` | [coinductive-repair/examples/stream.agda:49](coinductive-repair/examples/stream.agda#L49), [:72](coinductive-repair/examples/stream.agda#L72), [:79](coinductive-repair/examples/stream.agda#L79), [:56](coinductive-repair/examples/stream.agda#L56) |
| **Definition 4.1** (Coalgebra) | `P-Coalg` | [coinductive-repair/coalg.agda:55](coinductive-repair/coalg.agda#L55) |
| **Example 4.2** (Stream Coalgebra) | `outStream`, `StreamCoalg` (positions `Obs = λ _ → ⊤`) | [coinductive-repair/examples/stream.agda:91](coinductive-repair/examples/stream.agda#L91), [:97](coinductive-repair/examples/stream.agda#L97), [:69](coinductive-repair/examples/stream.agda#L69) |
| **Remark 4.3** | stated and proven in the paper (immediate from `P A B X = Σ A (λ a → B a → X)`) | — |
| **Definition 4.4** (Coalgebra Homomorphism) | `isCoalgHom` | [coinductive-repair/coalg.agda:65](coinductive-repair/coalg.agda#L65) |
| | `CoalgHom` | [coinductive-repair/coalg.agda:72](coinductive-repair/coalg.agda#L72) |
| **Example 4.5** (Stream Homomorphism) | `Stream-corec-isHom`, `toStream'-hom` | [coinductive-repair/examples/stream.agda:192](coinductive-repair/examples/stream.agda#L192), [:326](coinductive-repair/examples/stream.agda#L326) |
| **Definition 4.6** (Final Coalgebra) | `isFinal` | [coinductive-repair/coalg.agda:146](coinductive-repair/coalg.agda#L146) |
| **Definition 4.7** (Homotopy-Final Coalgebra) | `isHFinal` | [coinductive-repair/coalg.agda:516](coinductive-repair/coalg.agda#L516) |
| **Example 4.8** (Final Stream Coalgebra) | `outStream`, `Stream-corec` | [coinductive-repair/examples/stream.agda:91](coinductive-repair/examples/stream.agda#L91), [:107](coinductive-repair/examples/stream.agda#L107) |
| | "a homomorphism definitionally": `Stream-corec-isHom` (`= refl`) | [coinductive-repair/examples/stream.agda:192](coinductive-repair/examples/stream.agda#L192) |
| | "the unique such function": `Stream-isFinal` | [coinductive-repair/examples/stream.agda:233](coinductive-repair/examples/stream.agda#L233) |
| **Definition 4.9** (Bisimulation) | `Bisim` (fields `b-shape`, `b-pos`; positions related over a `PathP` along `b-shape`) | [coinductive-repair/coalg.agda:174](coinductive-repair/coalg.agda#L174) |
| | `isBisim` | [coinductive-repair/coalg.agda:188](coinductive-repair/coalg.agda#L188) |
| **Proposition 4.10** (Coinduction Principle for Final Coalgebra) | `coind-from-isFinal` | [coinductive-repair/coalg.agda:326](coinductive-repair/coalg.agda#L326) |
| Bisimulation is the weakest one-step condition supporting Rutten's construction (text after Prop. 4.10) | `Bisim-weakest` | [coinductive-repair/coalg.agda:313](coinductive-repair/coalg.agda#L313) |
| | `Bisim` supports the construction: `isBisim→isRuttenBisim` | [coinductive-repair/coalg.agda:241](coinductive-repair/coalg.agda#L241) |
| | any condition supporting it implies `Bisim`: `isRuttenBisim→isBisim` | [coinductive-repair/coalg.agda:298](coinductive-repair/coalg.agda#L298) |
| **Example 4.11** (Bisimulation on Streams) | `StreamBis`, `Stream-coind` | [coinductive-repair/examples/stream.agda:142](coinductive-repair/examples/stream.agda#L142), [:150](coinductive-repair/examples/stream.agda#L150) |
| **Definition 4.12** ((Homotopy) Coalgebra Configuration) | `FinalCoalgOn` | [coinductive-repair/coconfig-coalg-equiv.agda:122](coinductive-repair/coconfig-coalg-equiv.agda#L122) |
| | `CoalgConfig A B C D = FinalCoalgOn A B C × FinalCoalgOn A B D` | [coinductive-repair/coconfig-coalg-equiv.agda:126](coinductive-repair/coconfig-coalg-equiv.agda#L126) |
| | homotopy version: `FinalCoalgOnˢ`, `HCoalgConfig` | [coinductive-repair/coconfig-coalg-equiv.agda:521](coinductive-repair/coconfig-coalg-equiv.agda#L521), [:525](coinductive-repair/coconfig-coalg-equiv.agda#L525) |
| | "determines a coalgebra isomorphism": `coalgConfigToCoalgEquiv` (via `coalgEquivFromFinals`) | [coinductive-repair/coconfig-coalg-equiv.agda:318](coinductive-repair/coconfig-coalg-equiv.agda#L318), [:250](coinductive-repair/coconfig-coalg-equiv.agda#L250) |
| | homotopy version: `coalgEquivˢFromFinals` | [coinductive-repair/coconfig-coalg-equiv.agda:470](coinductive-repair/coconfig-coalg-equiv.agda#L470) |
| **Example 4.13** (Coalgebraic Repair with Stream and Stream') | `consSeed`, `cons-M`, `cons'-M` | [coinductive-repair/examples/stream.agda:123](coinductive-repair/examples/stream.agda#L123), [:130](coinductive-repair/examples/stream.agda#L130), [:133](coinductive-repair/examples/stream.agda#L133) |
| | `etaR`, `etaStep`, `streamComp-M`, `streamComp'-M` | [coinductive-repair/examples/stream.agda:173](coinductive-repair/examples/stream.agda#L173), [:176](coinductive-repair/examples/stream.agda#L176), [:297](coinductive-repair/examples/stream.agda#L297), [:308](coinductive-repair/examples/stream.agda#L308) |
| | the tail of `cons-M x s` replays `s`; finality makes replay the identity: `replay-M`, `replay'-M` (used as the bisimulation seed) | [coinductive-repair/examples/stream.agda:289](coinductive-repair/examples/stream.agda#L289), [:300](coinductive-repair/examples/stream.agda#L300) |
| **Definition 4.14** (M-Types) | `HasMRules` (fields `rec` = paper's `corec`, `β-shape`, `β-pos`, `η`) | [coinductive-repair/coalg.agda:204](coinductive-repair/coalg.agda#L204) |
| | `coind` is derivable, not a rule: `HasMRules-coind` | [coinductive-repair/coalg.agda:400](coinductive-repair/coalg.agda#L400) |
| Native M-types satisfy the rules (§4.3 listing) | record `M`, `corec` | [coinductive-repair/mtype.agda:24](coinductive-repair/mtype.agda#L24), [:38](coinductive-repair/mtype.agda#L38) |
| | `M-isFinal`, `M-HasMRules` | [coinductive-repair/coalg.agda:154](coinductive-repair/coalg.agda#L154), [:393](coinductive-repair/coalg.agda#L393) |
| **Definition 4.15** (Homotopy M-Types) | `HasHMRules` (field `η-Σ`) | [coinductive-repair/coalg.agda:1088](coinductive-repair/coalg.agda#L1088) |
| `Stream` is a set when its element type is (§4.3, after Def. 4.15) | `isSet-Stream`, `isSet-Stream'` | [coinductive-repair/examples/stream.agda:584](coinductive-repair/examples/stream.agda#L584), [:619](coinductive-repair/examples/stream.agda#L619) |
| | hence homotopy-final: `Stream-isHFinal`, `Stream'-isHFinal` | [coinductive-repair/examples/stream.agda:598](coinductive-repair/examples/stream.agda#L598), [:630](coinductive-repair/examples/stream.agda#L630) |
| **Definition 4.16** (Destructor Algebra) | `DestrArity`, `Outputs` | [coinductive-repair/config.agda:43](coinductive-repair/config.agda#L43), [:53](coinductive-repair/config.agda#L53) |
| | functoriality: `mapOutputs`, `mapOutputs-id`, `mapOutputs-∘` | [coinductive-repair/config.agda:62](coinductive-repair/config.agda#L62), [:69](coinductive-repair/config.agda#L69), [:76](coinductive-repair/config.agda#L76) |
| | `CoSignature`, `DestrAlgebra` | [coinductive-repair/config.agda:95](coinductive-repair/config.agda#L95), [:112](coinductive-repair/config.agda#L112) |
| **Definition 4.17** (Coinductive Configuration) | `CoindCoalg` (fields `destr`, `corec`, `corec-β`, `corec-η`) | [coinductive-repair/config.agda:139](coinductive-repair/config.agda#L139) |
| | `coind` derivable from the fields: `deriveCoind` | [coinductive-repair/config.agda:309](coinductive-repair/config.agda#L309) |
| | `CoConfig` | [coinductive-repair/config.agda:1035](coinductive-repair/config.agda#L1035) |
| **Definition 4.18** (Homotopy Coinductive Configuration) | `HCoindCoalg` (field `corec-uniq-Σ`) | [coinductive-repair/config.agda:671](coinductive-repair/config.agda#L671) |
| | `HCoConfig` | [coinductive-repair/config.agda:1047](coinductive-repair/config.agda#L1047) |
| **Proposition 4.19** (Correctness Conditions) | module `CoCoherence cfg` (parts 1–3) | [coinductive-repair/coherence.agda:86](coinductive-repair/coherence.agda#L86) |
| | (1) `destr_ok`: `destr-ok` | [coinductive-repair/coherence.agda:105](coinductive-repair/coherence.agda#L105) |
| | (2) `iota_ok`: `beta-ok-C`, `beta-ok-D` | [coinductive-repair/coherence.agda:113](coinductive-repair/coherence.agda#L113), [:118](coinductive-repair/coherence.agda#L118) |
| | (3) `corec_ok`: `corec-ok` | [coinductive-repair/coherence.agda:145](coinductive-repair/coherence.agda#L145) |
| | (4) `coind_ok`, over `HCoConfig`: module `HCoCoherence`, `coind-ok-strict` | [coinductive-repair/coherence.agda:224](coinductive-repair/coherence.agda#L224), [:577](coinductive-repair/coherence.agda#L577) |
| | proof sketch: 2-D coinduction derived from `corec-uniq-Σ`, `deriveCoind2D` | [coinductive-repair/config.agda:1019](coinductive-repair/config.agda#L1019) |
| | (also: `coind_ok` directly when `D` is a set, `coind-ok-strict-isSet`) | [coinductive-repair/coherence.agda:595](coinductive-repair/coherence.agda#L595) |
| `corec_ok` for streams (text after Prop. 4.19) | `corecSwap'` | [coinductive-repair/examples/stream.agda:361](coinductive-repair/examples/stream.agda#L361) |
| Streams over an h-set form an `HCoConfig` (text after Prop. 4.19) | `streamHCoConfig` | [coinductive-repair/examples/stream.agda:652](coinductive-repair/examples/stream.agda#L652) |
| **Example 4.20** (Stream and Stream' Repair via Configurations) | `StreamSig` | [coinductive-repair/examples/stream.agda:393](coinductive-repair/examples/stream.agda#L393) |
| | `streamCoindCoalg`, `stream'CoindCoalg`, `streamCoConfig` | [coinductive-repair/examples/stream.agda:398](coinductive-repair/examples/stream.agda#L398), [:401](coinductive-repair/examples/stream.agda#L401), [:405](coinductive-repair/examples/stream.agda#L405) |
| | `unfold` | [coinductive-repair/examples/stream.agda:415](coinductive-repair/examples/stream.agda#L415) |
| | `consVia`, `consCfg`, `consCfg'` | [coinductive-repair/examples/stream.agda:456](coinductive-repair/examples/stream.agda#L456), [:482](coinductive-repair/examples/stream.agda#L482), [:484](coinductive-repair/examples/stream.agda#L484) |
| | the seed's destructor `consDestr`; replaying is the identity by the component's own `corec-β`/`corec-η`: `replayVia`, `replay-id` | [coinductive-repair/examples/stream.agda:450](coinductive-repair/examples/stream.agda#L450), [:465](coinductive-repair/examples/stream.agda#L465), [:468](coinductive-repair/examples/stream.agda#L468) |
| | `streamCompCfg : consCfg (hd s) (tl s) ≡ s`, `streamCompCfg'` (about the repaired programs) | [coinductive-repair/examples/stream.agda:505](coinductive-repair/examples/stream.agda#L505), [:518](coinductive-repair/examples/stream.agda#L518) |
| | "each equation holds definitionally": `consCfg'-head`, `consCfg'-next` (both `= refl`) | [coinductive-repair/examples/stream.agda:534](coinductive-repair/examples/stream.agda#L534), [:538](coinductive-repair/examples/stream.agda#L538) |
| **Theorem 4.21** ((Homotopy) M-Types are (Homotopy) Final Coalgebras) | (1) `HasMRules-≃-isFinal` | [coinductive-repair/coalg.agda:413](coinductive-repair/coalg.agda#L413) |
| | (2) `HasHMRules-≃-isHFinal` | [coinductive-repair/coalg.agda:1200](coinductive-repair/coalg.agda#L1200) |
| **Definition 4.22** (M-type Configuration) | `MTypeArity` | [coinductive-repair/coconfig-coalg-equiv.agda:31](coinductive-repair/coconfig-coalg-equiv.agda#L31) |
| | `MTypeSignature` | [coinductive-repair/coconfig-coalg-equiv.agda:35](coinductive-repair/coconfig-coalg-equiv.agda#L35) |
| | `MTypeCoindCoalg A B C = CoindCoalg (MTypeSignature A B) C` | [coinductive-repair/coconfig-coalg-equiv.agda:40](coinductive-repair/coconfig-coalg-equiv.agda#L40) |
| | `MTypeCoConfig A B C D = CoConfig (MTypeSignature A B) C D` | [coinductive-repair/coconfig-coalg-equiv.agda:44](coinductive-repair/coconfig-coalg-equiv.agda#L44) |
| Coalgebra equivalence `CoalgEquiv` (§4.4, before Lemma 4.23) | `CoalgEquiv` | [coinductive-repair/coconfig-coalg-equiv.agda:108](coinductive-repair/coconfig-coalg-equiv.agda#L108) |
| Homotopy version `CoalgEquiv^H` | `CoalgEquivˢ` | [coinductive-repair/coconfig-coalg-equiv.agda:436](coinductive-repair/coconfig-coalg-equiv.agda#L436) |
| **Lemma 4.23** (Coinductive Configurations Faithfully Embed into M-type Configurations) | the polynomial: `A`, `B` (using `recPos`) | [coinductive-repair/mtype-config.agda:178](coinductive-repair/mtype-config.agda#L178), [:181](coinductive-repair/mtype-config.agda#L181), [:69](coinductive-repair/mtype-config.agda#L69) |
| | the embedding `CoConfig sig C D → Σ A Σ B MTypeCoConfig A B C D`: `allCoConfigMTypeCoConfig` | [coinductive-repair/mtype-config.agda:296](coinductive-repair/mtype-config.agda#L296) |
| | faithfulness: `mtypeCoConfigEquivAgree-f`, `mtypeCoConfigEquivAgree-g` | [coinductive-repair/mtype-config.agda:311](coinductive-repair/mtype-config.agda#L311), [:320](coinductive-repair/mtype-config.agda#L320) |
| **Theorem 4.24** (Coinductive Configurations are Coalgebra Isomorphisms) | (1) `mtypeCoConfig↔ : MTypeCoConfig A B C D ↔ CoCoalgIsoData A B C D` | [coinductive-repair/coconfig-coalg-equiv.agda:372](coinductive-repair/coconfig-coalg-equiv.agda#L372) |
| | right-hand side of (1): `CoCoalgIsoData` | [coinductive-repair/coconfig-coalg-equiv.agda:345](coinductive-repair/coconfig-coalg-equiv.agda#L345) |
| | (2) `hcoConfigEqvˢ : HCoConfig (MTypeSignature A B) C D ≃ CoCoalgIsoDataˢ A B C D` | [coinductive-repair/coconfig-coalg-equiv.agda:729](coinductive-repair/coconfig-coalg-equiv.agda#L729) |
| | right-hand side of (2): `CoCoalgIsoDataˢ` | [coinductive-repair/coconfig-coalg-equiv.agda:670](coinductive-repair/coconfig-coalg-equiv.agda#L670) |
| | proof sketch: carrier-level bridges `coalgBridgeFwd`/`coalgBridgeBwd` (final) and `bridgeˢ` (homotopy-final); `fullCoalgIsoˢ : HCoalgConfig A B C D ≃ CoCoalgIsoDataˢ A B C D` | [coinductive-repair/coconfig-coalg-equiv.agda:133](coinductive-repair/coconfig-coalg-equiv.agda#L133), [:162](coinductive-repair/coconfig-coalg-equiv.agda#L162), [:659](coinductive-repair/coconfig-coalg-equiv.agda#L659), [:679](coinductive-repair/coconfig-coalg-equiv.agda#L679) |
| | the final-tier bridge is a genuine equivalence: `coalgBridge : MTypeCoindCoalg A B X ≃ FinalCoalgOn A B X` (the obstruction to `≃` in (1) is the second step, `coalgEquivFromFinals`/`finalTransfer`) | [coinductive-repair/coconfig-coalg-equiv.agda:214](coinductive-repair/coconfig-coalg-equiv.agda#L214) |
| Uniqueness of coinductive repair (text after Thm. 4.24) | `isProp-CoalgEquivˢ` | [coinductive-repair/coconfig-coalg-equiv.agda:491](coinductive-repair/coconfig-coalg-equiv.agda#L491) |

## What is not formalized, and other notes

* **Remark 4.3** is proven in the paper only. It is immediate from the
  definition of `P` as a Σ-type.
* "The bisimulation and the path type are equivalent in Cubical Agda"
  (§4.2) is cited from Vezzosi et al., not proved here.
* As the paper says (§4.3), the artifact does not prove that the
  native `M` record is a homotopy M-type (`HasHMRules`) in general. It
  proves `HasMRules` for `M` (`M-HasMRules`), homotopy-finality for
  streams over an h-set (`Stream-isHFinal`), and one direction relating
  `isHFinal` for `M` to 2-D coinduction (`isHFinal→M-Coind-2D`,
  [coinductive-repair/coalg.agda:1005](coinductive-repair/coalg.agda#L1005)).
* Theorem 4.24 (1) and Proposition 3.14 are logical equivalences
  (`_↔_` and a pair of maps), exactly as stated in the paper. All other
  "≃" results are genuine bi-invertible equivalences (`_≃_`).
* The paper leaves the polynomial `(A, B)` implicit in `MTypeCoindCoalg C`
  and `MTypeCoConfig C D`. In Agda they take it explicitly:
  `MTypeCoindCoalg A B C`, `MTypeCoConfig A B C D`.


## Names in the paper's listings vs. Agda names

The paper's code listings use short names. Where the Agda name differs:

| Paper | Agda | Location |
|-------|------|----------|
| `Nat`, `zero`, `succ`, `+` | `ℕ`, `zero`, `succ`, `_+_` | [common.agda](common.agda) |
| `NatInit`, `BinInit` | `ℕ-InitAlgOn`, `Bin-InitAlgOn` | [inductive-repair/examples/nat.agda:164](inductive-repair/examples/nat.agda#L164), [:179](inductive-repair/examples/nat.agda#L179) |
| `indNat` (Ex. 3.8) | `indNatIndAlg` | [inductive-repair/examples/nat.agda:286](inductive-repair/examples/nat.agda#L286) |
| `isZeroN`, `isZeroB` (Ex. 3.8) | `isZeroNAlg`, `isZeroBinAlg` | [inductive-repair/examples/nat.agda:305](inductive-repair/examples/nat.agda#L305), [:379](inductive-repair/examples/nat.agda#L379) |
| `zUnit` (Ex. 3.8) | `zero-is-unitAlg` | [inductive-repair/examples/nat.agda:313](inductive-repair/examples/nat.agda#L313) |
| `zUnitB` (Ex. 3.8, native on `Bin`) | `zUnitB` | [inductive-repair/examples/nat.agda:385](inductive-repair/examples/nat.agda#L385) |
| `zUnitB-nat` (Ex. 3.12 and Intro, over `toNat b`) | `zero-is-unit-Bin` | [inductive-repair/examples/nat.agda:478](inductive-repair/examples/nat.agda#L478) |
| `zUnitCoh` (Ex. 3.12) | `zero-is-unit-Bin-coh` | [inductive-repair/examples/nat.agda:488](inductive-repair/examples/nat.agda#L488) |
| `toNatFromNat` (Ex. 3.12) | `toNat-fromNat` (the `η` of `nat-bin-eqv`) | [inductive-repair/examples/nat.agda](inductive-repair/examples/nat.agda) |
| `IH`, `Ind`, `Beta` (Def. 2.2) | `IHs`, `Induction`, `BetaLaw` | [inductive-repair/indspec.agda](inductive-repair/indspec.agda) |
| `corec` of an M-type (Def. 4.14, Fig. 1) | field `rec` of `HasMRules` / `HasHMRules` | [coinductive-repair/coalg.agda:209](coinductive-repair/coalg.agda#L209) |
| `P-map` (§4) | `P-mor` | [coinductive-repair/coalg.agda:51](coinductive-repair/coalg.agda#L51) |
| `isFinal→HasMRules M-isFinal` (§4.3 listing) | `isFinal→HasMRules`, `M-isFinal` | [coinductive-repair/coalg.agda](coinductive-repair/coalg.agda) |
| `CoalgEquiv^H` | `CoalgEquivˢ` | [coinductive-repair/coconfig-coalg-equiv.agda:436](coinductive-repair/coconfig-coalg-equiv.agda#L436) |
| `P X ⊤` positions in stream listings | `P X Obs`, with `Obs _ = ⊤` | [coinductive-repair/examples/stream.agda:69](coinductive-repair/examples/stream.agda#L69) |

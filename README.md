# e-star-compiler-frontend

> *Bringing memory into E*: a front-end compiler for an imperative language with **pointers**, whose concrete syntax is inspired by the [E language](http://erights.org/elang/). The compiler is written in **Haskell** and outputs an intermediate representation called **Three Address Code (TAC)**.

---

## Table of contents

1. [Overview](#overview)
2. [Requirements and tools](#requirements-and-tools)
3. [Building and running](#building-and-running)
4. [The language](#the-language)
5. [Compiler architecture](#compiler-architecture)
6. [Repository structure](#repository-structure)
7. [Static analysis: errors and warnings](#static-analysis-errors-and-warnings)
8. [Three Address Code](#three-address-code)
9. [Tests](#tests)
10. [Development tools](#development-tools)
11. [License](#license)

---

## Overview

The project implements the *front-end* stages of a compiler, from source code down to intermediate code:

```
source ──► Lexer/Parser ──► AST ──► Constant Solver ──► Type Checker ──► Error Collector ──► TAC generator
            (Alex/Happy)                                (+ Totality)
```

Main features:

- grammar defined with **BNFC** (`grammar.cf`, `--functor` option), from which the lexer (Alex) and parser (Happy) are generated;
- a parametric, **annotated AST** (`Instruction a`, `Expr a`, …): each stage enriches the node annotations without changing the tree structure;
- **compile-time constant resolution**, with bounded-depth substitution;
- **type checking** with automatic type promotion (coercion), scope handling, parameter-passing mode checks and function *totality* verification;
- ordered collection of **errors and warnings** with source position (line, column);
- **TAC generation** with short-circuit booleans, fall-through optimization for loops, nested function support, array and pointer access, function/procedure calls and exceptions.

---

## Requirements and tools

Versions the project was developed with:

| Tool  | Version  |
| ----- | -------- |
| BNFC  | 2.9.5    |
| Alex  | 3.5.1.0  |
| Happy | 2.0.2    |
| GHC   | 9.8.2    |
| cabal | 3.14.1.1 |

Haskell dependencies (declared in `bleh.cabal`): `array`, `base >= 4.19.1.0`, `containers`, `extra >= 1.8`, `lattices == 2.2.1`, `pretty-simple == 4.1.3.0`, `transformers`.

> Alex and Happy are declared as `build-tool-depends`, so `cabal` automatically uses them to generate `Parser/Lex.hs` and `Parser/Par.hs` from `Parser/Lex.x` and `Parser/Par.y`. **BNFC is only needed if you modify `grammar.cf`** and want to regenerate the parser.

---

## Building and running

The `Makefile` is a thin wrapper around `cabal`:

| Command      | Effect                                                                             |
| ------------ | ---------------------------------------------------------------------------------- |
| `make`       | builds the `main` executable (`cabal build main`)                                  |
| `make demo`  | runs `main`, which compiles `tests/demo.txt` and prints its TAC (`cabal run main`) |
| `make test`  | builds and runs the `test` executable (`cabal run test`)                           |
| `make itest` | opens a REPL on `main` with formatted output via `pretty-simple`                   |
| `make clean` | removes `build/` and the generated parser files (`Parser.cf`, `Par.hs`, `Lex.hs`)  |

Always run commands from the **repository root**: `main` reads `tests/demo.txt` through a relative path.

### Compiling an arbitrary file

The `test` executable takes the path of a source file as an argument:

```bash
cabal run test -- tests/test8_funzioni.txt
```

The output shows the source program followed by the generated TAC (or the list of errors found).

Alternatively, from the REPL:

```bash
cabal repl main
ghci> testFile "tests/test8_funzioni.txt"
```

---

## The language

The syntax is *E-like*, but it distinguishes between **statements** and **expressions**.

### Design choices and known constraints

- The language is *almost* eager: all expressions are evaluated eagerly, **except boolean ones** (`&&`, `||`), which are evaluated lazily (short-circuit) everywhere (guards, parameter passing, assignments).
- *Full* visibility within a block (i.e. usable before the point of definition) applies to **functions and procedures** (supporting recursion and mutual recursion without forward declarations/prototypes). **Variables** are visible only from their point of declaration onward; **compile-time constants** can reference other constants declared later in the same block, though mutually recursive definitions are disallowed.
- Expressions and actual parameters are evaluated **left to right**; in assignments the left-hand side (l-value) is evaluated before the right-hand side (r-value).
- A program is a **sequence of instructions** (a `Block1`): there is no explicit entry point (`main()`).
- Variables and constants share the same namespace; functions and procedures have a separate one.
- Declarations and statements are separated by `;` (newline-based statement separation was intentionally omitted to avoid lexer/parser conflicts). Comments start with `#` (single line) or are enclosed between `#<` and `>#` (multiline, non-nestable).
- All declarations require simultaneous initialization. Functions **cannot return arrays or strings**, and composite literals (arrays and strings) are only allowed in initializations.

### Supported constructs

| Category                 | Syntax / notes                                                                                                            |
| ------------------------ | ------------------------------------------------------------------------------------------------------------------------- |
| Constants                | `def PI := 3;` — evaluated at compile time (should be uppercase; otherwise a warning is emitted)                          |
| Variables                | `var x :int := 5;`                                                                                                        |
| Functions and procedures | `def f(ref a :int, b :float) :float { ... };` (return type `void` for procedures; explicit `return void;` is optional)    |
| Assignment               | `:=` and the compound forms `+=`, `-=`, `*=`, `/=`, `^=`, `&=`, `\|=`                                                     |
| Increment/decrement      | `x++`, `++x`, `x--`, `--x`                                                                                                |
| Basic types              | `bool`, `char`, `int`, `float`, `string`, `void`                                                                          |
| Arrays                   | statically sized or inferred at compile time: `[3] int`, `[2] [3] int`; `checked [n] T` variant for runtime bounds checks |
| Pointers                 | `@int`, `@@int` (concrete syntax); reference `&x` and dereference `$p`                                                    |
| Selection                | `if (...) {...}`, `if (...) {...} else {...}`                                                                             |
| Iteration                | `while`, `do ... while`, `for i in from, to, step { ... }` — `break` and `continue` allowed inside indeterminate loops    |
| Conditional expression   | `(cond) ? a : b`                                                                                                          |
| Exceptions               | `try { ... } catch { ... }` and `throw "message"` (`throw` is only allowed inside a `try` block)                          |
| Literals                 | integers, floats (e.g. `4.123e2`), characters (`'c'`), strings (`"hello"`), booleans (`True`/`False`), arrays (`[1,2,3]`) |

### Parameter-passing modes

Each parameter can declare a mode (if omitted, it is passed by value):

| Mode     | Meaning         |
| -------- | --------------- |
| `val`    | by value        |
| `ref`    | by reference    |
| `res`    | by result       |
| `valres` | by value-result |

Array passing is supported by `val`, `res`, and `valres`.

### Operators

|              Operator              | Precedence | Associativity |
| :--------------------------------: | :--------: | :-----------: |
|               `\|\|`               |     1      |     left      |
|                `&&`                |     2      |     left      |
|                `!`                 |     3      |   non-assoc   |
|  `==`, `!=`, `<`, `<=`, `>`, `>=`  |     4      |   non-assoc   |
|         `+`, `-` (binary)          |     5      |     left      |
|           `*`, `/`, `%`            |     6      |     left      |
|            `**` (power)            |     7      |     right     |
|            `-` (unary)             |     8      |   non-assoc   |
|     `++`, `--` (pre and post)      |     9      |   non-assoc   |
| `&` (reference), `$` (dereference) |     10     |   non-assoc   |

### Type system

- **Numeric promotion** (upward implicit coercion automatically inserted in the AST): `bool` → `char` → `int` → `float`. An `int` is therefore compatible with a `float`, a `char` with an `int`, and so on.
- **Strings**: only equality (`==`) and inequality (`!=`) comparisons are supported on `string`.
- **Arrays**: dimensions must be constant expressions compatible with `int` (or omitted and inferred during static analysis). For multidimensional arrays, `checked` must be specified on each dimension you want bounds-checked at runtime (e.g. `checked [2] checked [3] int`). Two arrays with the same shape but different `checked` annotations are **not** compatible. Assignments (normal and compound) are allowed between array identifiers, array accesses yielding an array, and dereferences of pointers to arrays.
- A function's type is `[(mode, type)] -> return type`; functions **cannot return arrays or strings**.
- **Pointer syntax note**: the concrete grammar uses `@` for pointer types (`@int`), `&` for reference, and `$` for dereference.

### Built-in functions (intrinsics)

Declared in `TypeChecker/Intrinsics.hs` and available in every program:

```
writeInt(x :int)      writeFloat(x :float)    writeChar(x :char)    writeString(x :string)
readInt() :int        readFloat() :float      readChar() :char      readString() :string
```

### Example

```
var w :int := 2;
var x :int := 1024;
var y :@int := &x;      # pointer to x
var z :@@int := &y;     # pointer to pointer

for i in ++w, 2, (20*w) {
    --x;
    x /= 2;
};

var c1 :checked [2] checked [3] int := [[1,2,3],[4,5,6]];
var c3 :checked [3] int := [9,8,5];
c1[1] := c3;

def f4(val x :@@int) :int {
    var y :int := $$x;
    $$x := y;
    return y;
};
```

---

## Compiler architecture

The full pipeline is orchestrated by the function `f` in `Main.hs` / `Test.hs`:

```haskell
case pBlock1 (myLexer src) of          -- 1. lexing + parsing
  Right pt -> do
    let t  = buildTree pt              -- 2. AST construction
        t1 = solveConstants 3 t        -- 3. constant resolution
        t2 = staticAnalizer t1         -- 4. static analysis (types, totality)
    case collectErrors True t2 of      -- 5. error/warning collection
      Left msgs -> prp msgs            --    errors: print them and stop
      Right t3  -> printOutput (tacProgram t3)   -- 6. TAC generation
```

### 1. Parsing (`Parser/`)

The LBNF grammar in `grammar.cf` is converted by **BNFC** (`--functor`) into `Lex.x` (Alex), `Par.y` (Happy), `Abs.hs` and `Print.hs`. Minor manual adjustments were made to the generated Alex/Happy files to recognize character-code integers and preserve declaration positions for function parameters. The grammar has 3 shift/reduce conflicts (states 74, 75, and 193), all resolved correctly in favor of *shift* (e.g. recognizing `[` for array access).

`ASTBuilder.hs` then translates the parse tree into a simplified **AST** (`AST.hs`), removing precedence levels and annotating nodes with their source position. Some stylistic warnings (e.g. constants whose name is not all uppercase) are already emitted at this stage.

### 2. Annotated AST (`AST.hs`)

The types `Instruction a`, `Expr a`, `Parameter a` and `DeclType a` are parametric in the **annotation** `a` and derive `Functor`/`Foldable`/`Traversable`. Each stage uses its own annotation, which includes the previous one:

| Stage           | Annotation                                                           |
| --------------- | -------------------------------------------------------------------- |
| Parser          | `ParserOutput` (warnings)                                            |
| Constant Solver | `ConstantSolverOutput` (errors, warnings, substituted constant)      |
| Type Checker    | `TypeCheckerOutput` (errors, warnings, type, lvalue/rvalue, binding) |
| Error Collector | `ErrorCollectorOutput` (type, lvalue/rvalue, modality, declaration)  |

The module also defines the classes `EndoFunctor`, `Annotated`, `StatusCollector` and `PrettyPrinter` (the latter in `Utils.hs`), used to traverse the tree, read/update annotations and accumulate errors and warnings through the `|<` operator.

### 3. Constant Solver (`ConstantSolver/Solver.hs`)

Keeps a constant table for each block (allowing forward references to constants within the block) and **replaces every use of a constant with its expression**, up to a maximum depth (here `3`). When the limit is exceeded the `MaxRecursion` error is reported; a constant redefined in the same block raises the `ConstantAlreadyDefined` warning.

### 4. Type Checker (`TypeChecker/`)

Run by `staticAnalizer` in three passes (`Step1 → Step2 → Step3`):

| Module               | Role                                                                                                                                                                                                                                                                                     |
| -------------------- | ---------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| `ConstExprSolver.hs` | *constant folding* of expressions over literals (arithmetic, relational, boolean) and typing of literals; reports e.g. `DivisionBy0` and `LiteralOutOfRange`                                                                                                                             |
| `Checker.hs`         | type checking with a **stack of symbol tables** (variables and functions kept separate), coercion insertion, checks on declarations, assignments, calls (argument count and types), `break`/`continue` inside loops, `throw` inside `try`, and returns consistent with the function type |
| `Totality.hs`        | checks that every non-`void` function **returns on all paths** (`NonTotalFunction`), flags **unreachable code** and appends an implicit `return` to procedures                                                                                                                           |
| `TypeUtils.hs`       | support types (`Step`), operator/assignment compatibility predicates, type utilities                                                                                                                                                                                                     |
| `Intrinsics.hs`      | declarations of the built-in functions                                                                                                                                                                                                                                                   |

Compatibility between numeric types is modelled as a **lattice** (`lattices` library): the join of two types gives the common type to promote them to, or `ErrorType`.

### 5. Error Collector (`ErrorCollector/`)

- `Collector.hs` walks the annotated AST and collects errors and warnings (with line and column). If there is at least one error, compilation stops and the list is printed.
- `ConvertForTAC.hs` prepares the tree for code generation: it marks array accesses as *lvalue* or *rvalue* depending on context and reduces annotations to those the backend needs.

### 6. TAC generation (`TAC/`)

| Module              | Role                                                                                                                                                |
| ------------------- | --------------------------------------------------------------------------------------------------------------------------------------------------- |
| `TAC.hs`            | definition of addresses, literals, labels and TAC instructions, with a pretty-printer                                                               |
| `TACutils.hs`       | `StateT` state monad for generation (temporary/label/string counters, pending labels for fall-through, `break`/`continue` stack, static string map) |
| `TACInstruction.hs` | code generation for statements (declarations, `if`, loops, `for`, `return`, assignments, `try/catch`, `throw`, functions)                           |
| `TACexpr.hs`        | code generation for expressions (arithmetic, short-circuit booleans, arrays, pointers, calls)                                                       |

**Nested functions** are handled by pushing the enclosing function's generation state onto a stack, resetting to an empty state for the inner body, and merging the two states upon exit. **Strings** are deduplicated and stored in static memory as `\0`-terminated character sequences; string equality calls the runtime helper `Fun_stringEq@(0,0)` emitted at the top of the TAC output.

---

## Repository structure

```
.
├── grammar.cf               # LBNF grammar (BNFC input)
├── AST.hs                   # annotated AST, types, errors, warnings, operators
├── Utils.hs                 # generic classes and utilities (EndoFunctor, PrettyPrinter, ...)
├── Main.hs                  # `main` executable: compiles tests/demo.txt
├── Test.hs                  # `test` executable: compiles the file given as argument
├── bleh.cabal               # cabal package description
├── Makefile                 # build shortcuts
├── Parser/
│   ├── Lex.x, Par.y         # lexer and parser (BNFC-generated, with minor tweaks)
│   ├── Abs.hs, Print.hs     # abstract syntax and printer (BNFC-generated)
│   ├── ASTBuilder.hs        # parse tree → AST
│   └── Doc.txt, Par.info    # generated documentation / info
├── ConstantSolver/
│   └── Solver.hs            # constant resolution
├── TypeChecker/
│   ├── Main.hs              # `staticAnalizer`
│   ├── ConstExprSolver.hs   # constant folding
│   ├── Checker.hs           # type checking and scopes
│   ├── Totality.hs          # totality checking
│   ├── TypeUtils.hs         # type utilities
│   └── Intrinsics.hs        # built-in functions
├── ErrorCollector/
│   ├── Main.hs              # `collectErrors`
│   ├── Collector.hs         # error and warning collection
│   └── ConvertForTAC.hs     # tree preparation for the backend
├── TAC/
│   ├── TAC.hs               # TAC definition
│   ├── TACutils.hs          # generation state and printing
│   ├── TACInstruction.hs    # statement codegen
│   └── TACexpr.hs           # expression codegen
├── tests/                   # example programs (see below)
├── fourmolu.yaml, .hlint.yaml, .stan.toml   # formatter and linter configuration
└── LICENSE
```

The files `Parser/Lex.hs`, `Parser/Par.hs` and `Parser/Parser.cf` are generated and **ignored by git** (`.gitignore`).

---

## Static analysis: errors and warnings

### Errors (they prevent TAC generation)

| Error                                               | Meaning                                               |
| --------------------------------------------------- | ----------------------------------------------------- |
| `MaxRecursion`                                      | maximum constant-substitution depth exceeded          |
| `TypeMismatch`                                      | found type is incompatible with the expected one      |
| `UnsolvableType`                                    | the type of a declaration cannot be determined        |
| `UnknownSymbol`                                     | undeclared symbol (variable, constant or function)    |
| `ArgCount`                                          | wrong number of arguments in a call                   |
| `EmptyArray`                                        | empty array literal                                   |
| `VariableAlreadyDefined` / `FunctionAlreadyDefined` | redefinition in the same scope                        |
| `JumpOutsideLoop`                                   | `break`/`continue` outside a loop                     |
| `NonConstExpr`                                      | non-constant expression where a constant is required  |
| `NonTotalFunction`                                  | non-`void` function that does not return on all paths |
| `DisallowedLiteral`                                 | composite literal in a disallowed context             |
| `DisallowedType`                                    | disallowed type (e.g. returning arrays or strings)    |
| `ThrowOutsideTry`                                   | `throw` outside a `try` block                         |

### Warnings

| Warning                  | Meaning                                                                     |
| ------------------------ | --------------------------------------------------------------------------- |
| `LowercaseConstant`      | constant declared with a name that is not entirely uppercase                |
| `UpperCaseSymbol`        | variable whose name starts with an uppercase letter                         |
| `ConstantAlreadyDefined` | constant redefined in the same block                                        |
| `LiteralOutOfRange`      | literal outside the range of its type                                       |
| `DivisionBy0`            | division by zero detected at compile time                                   |
| `UnreachableCode`        | code after a `return` (or after an `if`/`try` that returns in every branch) |

Messages are printed in the form `error: at (line,column) <error>`.

---

## Three Address Code

The generated TAC is printed in two sections: `### STATIC DATA ###` (deduplicated `\0`-terminated strings with their label) and `### PROGRAM ###` (the instructions, each with its optional label). The supported instructions are:

| Instruction                | Form                                                            |
| -------------------------- | --------------------------------------------------------------- |
| Binary operation           | `l =T r1 op r2`                                                 |
| Pointer arithmetic         | `l =T r1 AddrPlusInt r2`                                        |
| Unary operation / coercion | `l =T op r`, `l =(T) r`                                         |
| Copy                       | `l =T r`                                                        |
| Indexed store/load         | `a[i] =T x`, `x =T a[i]`                                        |
| Indirect store/load        | `$x =T y`, `x =T $y`                                            |
| Reference                  | `x =T &y`                                                       |
| Call parameter             | `param_T x`                                                     |
| Call                       | `t =T f /n` (function), `pcall f /n` (procedure)                |
| Return                     | `return x`, `return void`                                       |
| Jumps                      | `goto L`, `if True/False x jump to L`, `if x relop y jump to L` |
| Exception                  | `throw exception <message>`                                     |

Program variables are printed as `name@line`, temporaries as `t0`, `t1`, … Accesses to `checked` arrays generate a call to `arrayOutOfBoundAcc_procedure` on out-of-bounds access. String equality invokes the predefined `Fun_stringEq@(0,0)` function.

---

## Tests

The `tests/` folder contains 14 example programs covering the main features:

| File                        | Topic                               |
| --------------------------- | ----------------------------------- |
| `demo.txt`                  | overall example used by `make demo` |
| `test1_incr_decr.txt`       | increment and decrement             |
| `test2_if.txt`              | selection                           |
| `test3_booleani.txt`        | boolean expressions                 |
| `test4_pointers.txt`        | pointers                            |
| `test5_array.txt`           | arrays                              |
| `test6_ref_deref.txt`       | reference and dereference           |
| `test7_blocchi.txt`         | blocks and scopes                   |
| `test8_funzioni.txt`        | functions and procedures            |
| `test9_iterazione.txt`      | loops                               |
| `test10_break-continue.txt` | `break` and `continue`              |
| `test11_compat_tipi.txt`    | type compatibility and promotion    |
| `test12_funzRic.txt`        | recursive functions                 |
| `test13_constants.txt`      | compile-time constants              |

Running a single test:

```bash
cabal run test -- tests/test12_funzRic.txt
```

---

## Development tools

- **fourmolu** (`fourmolu.yaml`) for Haskell code formatting;
- **HLint** (`.hlint.yaml`) and **Stan** (`.stan.toml`) for static code analysis;
- `.vscode/` holds the editor configuration (build tasks);
- `ConstantSolver/Solver.old.hs` is an earlier version of the solver, not part of the build.

### Regenerating the parser

If you modify `grammar.cf`, the parser must be regenerated with BNFC. The `Makefile` guards this operation by requiring the `RUN_BNFC` variable to be set explicitly:

```bash
make RUN_BNFC=1 Parser/Par.y
```

Note: `bnfc` overwrites the files in `Parser/`; `ASTBuilder.hs` (and any manual adjustments in `Lex.x`/`Par.y`) must be updated by hand after grammar changes.
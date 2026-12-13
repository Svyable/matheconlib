/-
Copyright (c) 2026 Arthur Freitas Ramos, David Barros Hulak,
  Ruy Jose Guerra Barretto de Queiroz, Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy Jose Guerra Barretto de Queiroz,
  Sven Benson
-/
module  -- shake: keep-all

public import MathEconLib.ComparativeStatics.MilgromShannon
public import MathEconLib.ComparativeStatics.Topkis

/-!
# Monotone comparative statics

`MilgromShannon` characterizes when the maximizers of a parameterized preference rise in the
strong set order as the parameter and the feasible set rise (Milgrom and Shannon, 1994,
Theorem 4). `Topkis` bridges the older cardinal hypotheses — supermodularity and increasing
differences (Topkis, 1978) — to the ordinal Milgrom–Shannon conditions.
-/

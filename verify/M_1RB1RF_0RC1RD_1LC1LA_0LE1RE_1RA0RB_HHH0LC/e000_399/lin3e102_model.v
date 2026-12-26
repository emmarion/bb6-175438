From Coq Require Import List ZArith Bool.
Import ListNotations.
Local Open Scope Z_scope.
Definition mL (n : Z) : Z := (4 ^ (n + 1) - 1) / 3.
Definition mK (n : Z) : Z := 24 * mL n - 9 * n - 4.
Definition mCw (n : Z) : Z := - 12 * mL n - 3 * n - 16.
Definition mcK (n : Z) : Z := (8 * 16 ^ (n + 1) - 30 * 4 ^ (n + 1) - 8) / 15.
Definition mPE (n : Z) : Z := - 32 * (4 ^ n * (mK n + mCw n) - mcK n) + 2048 * 4 ^ (2 * n - 1) + 12 - 4 * (2 * n + 4) - 8.
Definition mpsiE0 (n : Z) : Z := - (14 * n + 36).

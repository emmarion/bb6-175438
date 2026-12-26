From BusyCoq Require BB62 Helper.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3d25_train lin3d28_dd lin3e50_btrain lin3e51_wakef.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
Local Open Scope N_scope.
Unset Lia Cache.
Unset Nia Cache.
Inductive sobj := OA (gs : list N) (g : N) | OB (p : nat) (g2 : N) | OT (hs : list N) (g : N).
Fixpoint objsV (os : list sobj) (rr : side) : side :=
  match os with
  | [] => rr
  | OA gs g :: t => trainR (map N.to_nat gs) (Dd *> [S0]^^(N.to_nat g) *> objsV t rr)
  | OB p g2 :: t => fzB p ([S0]^^(N.to_nat g2) *> objsV t rr)
  | OT hs g :: t => trainR (map N.to_nat hs) (Db *> [S0]^^(N.to_nat g) *> objsV t rr)
  end.

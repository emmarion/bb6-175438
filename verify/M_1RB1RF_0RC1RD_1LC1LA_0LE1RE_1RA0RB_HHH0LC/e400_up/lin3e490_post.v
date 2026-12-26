From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_round lin3w_wipe.
Import ListNotations.
From L3 Require Import lin3e9_inv lin3e360_open lin3e366_join lin3e486_cross lin3e203_ret.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition post_saved m Fb R y f :=
 let ka:=S m+2 in
 lin3w_wipe.CHr (ls (from_index m Fb 12) (btoks (kept_at ka 10))) [2;y] [Tp] (end_train (depthD ka) f R).

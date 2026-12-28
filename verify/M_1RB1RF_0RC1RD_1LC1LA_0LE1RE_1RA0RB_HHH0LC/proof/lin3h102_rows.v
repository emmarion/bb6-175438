From L3 Require Import b2_to_s3_walk e137_to_e293_walk e50_to_e87_run.
From BusyCoq Require Helper.
From Coq Require Import Bool List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
Import lin3e197_span lin3c3_marker lin3e52_even.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition iceRear j e rho : nat*side :=
 let y:=j+S e in
 if Nat.eqb rho 1 then (S (S (S j)),lin3e52_even.fzV (3+y) 0inf)
 else (S (S (S y)),lin3c3_marker.mk6 *> lin3e197_span.behind (S (S y)) 0 0inf).

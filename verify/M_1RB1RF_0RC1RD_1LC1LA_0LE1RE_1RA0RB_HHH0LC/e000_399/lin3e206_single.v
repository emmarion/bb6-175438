From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e35_kap lin3e94_trunc lin3e63_step lin3e36_res lin3e16_res lin3e21_res lin3e35_hcr lin3e36_resK lin3e72_ind lin3e76_res.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition single m Fb0 n Gx objs R cf :=
  let m0 := S m in let l := seqL m in
  let ka := (m0 + 2)%nat in let nn := (lin3e63_step.kOf l - i0K ka - 1)%nat in
  let na := nk (P0K ka) (dK ka) (G0K ka) nn in let Wa := Wk (P0K ka) (dK ka) (G0K ka) nn in
  (1 <= n)%nat /\ TrS ka nn n Gx objs R (resN (LOd m0 l Fb0) [(na, Wa)]) cf.

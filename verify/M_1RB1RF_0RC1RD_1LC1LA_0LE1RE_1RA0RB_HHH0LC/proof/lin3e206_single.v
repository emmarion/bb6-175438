From L3 Require Import d0_to_e12_ret e19_to_e21_chk e26_to_e485_digits e36_to_e78_old e55_to_e63_step e72_to_e76_stop.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require lin3e35_kap lin3e94_trunc lin3e36_res lin3e76_res.
Import lin3e35_kap lin3e94_trunc lin3e63_step lin3e36_res lin3e16_res lin3e21_res lin3e35_hcr lin3e36_resK lin3e72_ind lin3e76_res.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition single m Fb0 n Gx objs R cf :=
  let m0 := S m in let l := seqL m in
  let ka := (m0 + 2)%nat in let nn := (lin3e63_step.kOf l - i0K ka - 1)%nat in
  let na := nk (P0K ka) (dK ka) (G0K ka) nn in let Wa := Wk (P0K ka) (dK ka) (G0K ka) nn in
  (1 <= n)%nat /\ TrS ka nn n Gx objs R (resN (LOd m0 l Fb0) [(na, Wa)]) cf.

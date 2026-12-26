From L3 Require lin3e17_law lin3e20_zone lin3e213_pair lin3e213_train lin3e216_five lin3e216_room lin3e218_return lin3e219_cost lin3e221_place lin3e35_kap lin3e92_inv lin3e93_sweep.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
Import ListNotations.
From L3 Require Import lin3e17_law lin3e216_room lin3e213_train lin3e35_kap lin3e20_zone lin3e213_pair lin3e216_five lin3e218_return lin3e221_place lin3e92_inv lin3e219_cost lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma placed_gap n i m :
 let ka:=S (S n)+2 in
 (3*p4 (lin3e218_return.depth n)<=Z.of_nat m)%Z -> (0<=remT ka i 2)%Z ->
 (2*p4 (lin3e218_return.depth n)<=Z.of_nat (gapAfter ka i 0 m))%Z.
Proof.
 intros ka M T. pose proof (kr_max ka ltac:(unfold ka;lia)).
 pose proof (lin3e17_law.LpN_Z (PK ka)) as U.
 rewrite <-p4_eq,fourS in U.
 pose proof (compare_p4 (S (S (S (PK ka)))) (lin3e218_return.depth n)
   ltac:(unfold lin3e218_return.depth,lin3e216_five.height,sizeM,PEof,ka;lia)) as C.
 rewrite !fourS in C.
 pose proof (four_pos (PK ka)).
 unfold gapAfter,expense,fixedCost. change (2+0) with 2. lia.
Qed.
Local Opaque lin3e203_ret.power lin3e93_sweep.p4 lin3e137_cnt.cntA P0K PK.

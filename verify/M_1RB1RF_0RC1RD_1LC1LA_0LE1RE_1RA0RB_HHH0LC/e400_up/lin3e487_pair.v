From BusyCoq Require TM.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3k_phi lin3e35_kap lin3b1_jump.
Import ListNotations.
From L3 Require Import lin3e212_merge lin3e484_place lin3e486_front lin3e486_cross lin3e487_merge lin3e220_merge lin3e35_size.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem merge_pair ka i l w r :
 6<=ka -> 8<=i -> i+2<=2*ka -> 4100<=w ->
 exists rho m, paidM ka (i+2) 3 rho m /\
 pair_paid ka i (two_in ka i l) w r -[tm]->+
 mergedM ka l (kept_at ka (i+2)) w r rho m.
Proof.
 intros K I J W. set (P:=PK ka).
 assert (V:4096<=6*Lp P).
 { pose proof (hl_K ka ltac:(lia)) as T. fold P in T. rewrite LpN_eq in T. lia. }
 destruct (cross_two ka i l (6*Lp P) (trainS P (N.of_nat w) r) K I J V)
   as (B & S1 & E & D & Run).
 destruct (merge_all ka (i+2) l (kept_at ka (i+2)) w r _ _ K ltac:(lia) W B S1 E D)
   as (rho & m & A & Path).
 exists rho,m. split;[exact A|]. eapply progress_trans;[exact Run|].
 unfold crossed_at. fold P in Path |- *.
 replace (N.of_nat (6*Lp P)) with (6*LpN P)%N by (rewrite LpN_eq;lia). exact Path.
Qed.

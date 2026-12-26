From BusyCoq Require TM.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e213_contact lin3e213_train lin3e218_return lin3e9_inv lin3e220_boundary lin3e221_loop lin3e224_guard lin3e224_cross lin3e224_merge lin3e225_short lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition highLeft l Xs X := ls (ls l (btoks Xs)) (btoks [X]).
Definition highContact ka d y l Xs X r :=
 point (qHigh ka) (upperDebt ka d y) (upperMass ka d y) (highLeft l Xs X) r.
Theorem high_contact n d y rho m l Xs X r :
 let ka:=level n in let q:=qHigh ka in
 let D:=upperDebt ka d y in let B:=upperMass ka d y in
 upperOK ka d -> highPaid ka d rho m ->
 4<=y -> (Z.of_nat y<=120*p4 (depth n))%Z ->
 (p4 q<=2*D /\ 2*D<3*p4 q)%Z /\
 ready q D B /\
 highState ka l Xs X y r rho m -[tm]->* highContact ka d y l Xs X r.
Proof.
 intros ka q D B A H Y L.
 pose proof (higher_short n d y A Y L) as R. fold ka q D in R.
 destruct (high_values _ _ _ _ _ H Y) as (J & E & M).
 fold q D B in J,E,M.
 pose proof (signed_contact q rho (N.to_nat m) (y-4) 0 (highLeft l Xs X) r J) as P.
 cbv zeta in P. rewrite E,M in P.
 destruct P as (Run & V).
 destruct (select_contact _ _ _ _ _ _ _ V) as (_ & _ & _ & U).
 pose proof (four_pos q).
 split;[exact R|]. split;[apply U;clear - R H0;lia|exact Run].
Qed.

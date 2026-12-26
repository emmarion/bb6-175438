From BusyCoq Require TM.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e20_zone lin3e212_merge lin3e216_room lin3e214_ceiling lin3e104_cst lin3e212_cost lin3e220_boundary lin3e223_place lin3e224_guard lin3e224_cross lin3e224_merge lin3e38_fin lin3e225_short lin3e225_contact lin3e213_train lin3e213_contact lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma short_train ka z d y :
 let q:=qHigh ka in
 (3<=ka)%nat -> (z+5<=q)%nat -> upperOK ka d -> (4<=y)%nat -> Z.of_nat y<=120*p4 z ->
 let D:=upperDebt ka d y in
 p4 q<=2*D /\ 2*D<3*p4 q.
Proof.
 intros q K F (_ & L & B & _) Y U D.
 assert (S1:SzOK (upperP ka)) by exact (szPL ka 1 K).
 assert (P:0<=d) by (unfold lo2K in L;lia).
 pose proof (merge_floor _ S1 d P) as A.
 pose proof (ceiling _ S1 d ltac:(unfold upperP,Pnx;lia)
   ltac:(unfold D02K in B;lia)) as C.
 replace (z+5)%nat with (S (S (S (S (S z))))) in F by lia.
 pose proof (compare_p4 _ _ F) as T. rewrite !fourS in T.
 pose proof (four_pos z).
 unfold D,upperDebt,lin3e212_merge.debit,q. unfold q in T.
 rewrite high_eq in T |- *. rewrite !p4_eq in T,U,H |- *. clear - T U H A C Y. rewrite p4_eq in T. lia.
Qed.
Local Open Scope nat_scope.
Theorem contact_train ka z d y rho m l Xs X r :
 let q:=qHigh ka in
 let D:=upperDebt ka d y in let B:=upperMass ka d y in
 3<=ka -> z+5<=q -> upperOK ka d -> highPaid ka d rho m ->
 4<=y -> (Z.of_nat y<=120*p4 z)%Z ->
 (p4 q<=2*D /\ 2*D<3*p4 q)%Z /\
 ready q D B /\
 highState ka l Xs X y r rho m -[tm]->* highContact ka d y l Xs X r.
Proof.
 intros q D B K Scale A H Y L.
 pose proof (short_train ka z d y K Scale A Y L) as R. fold q D in R.
 destruct (high_values _ _ _ _ _ H Y) as (J & E & M).
 fold q D B in J,E,M.
 pose proof (signed_contact q rho (N.to_nat m) (y-4) 0 (highLeft l Xs X) r J) as P.
 cbv zeta in P. rewrite E,M in P.
 destruct P as (Run & V).
 destruct (select_contact _ _ _ _ _ _ _ V) as (_ & _ & _ & U).
 pose proof (four_pos q).
 split;[exact R|]. split;[apply U;clear - R H0;lia|exact Run].
Qed.

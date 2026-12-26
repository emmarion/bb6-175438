From BusyCoq Require TM.
From L3 Require lin3d31_orbit lin3e0_fastphi.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3k_phi lin3b1_jump.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e212_merge lin3e9_unit lin3e9_inv lin3e222_child lin3e223_place lin3e223_lower.
From Coq Require Import Znumtheory Zpow_facts.
From L3 Require Import lin3e17_valb lin3e224_cross lin3e498_band lin3e498_cross lin3e224_merge.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem moving_merge ka l Xs s n g y r h k c :
 3<=ka -> (s<=2*LpN (above ka))%N -> 4100<=y ->
 let d:=(Z.of_nat (afterChild ka g)-Z.of_N (bOf (above ka) s))%Z in
 highBand ka d -> (d mod mZ h=c)%Z -> highWindow ka h k c ->
 exists rho m, highPaid ka d rho m /\
 ascent ka l Xs s n g (nextRear ka y r) -[tm]->+
 highState ka l Xs (bigToken s n) y r rho m.
Proof.
 intros K T Y d A C HW. unfold d in A,C |- *. rewrite upperSize in T,A,C |- *.
 set (G:=N.of_nat (afterChild ka g)).
 replace (Z.of_nat (afterChild ka g)) with (Z.of_N G) in A,C |- * by (unfold G;lia).
 destruct (window_cross ka s n G h k c K T A C HW) as (s1 & n1 & rho & m & (_ & _ & X) & M & H).
 exists rho,m. split;[exact H|].
 set (L:=ls l (btoks Xs)).
 specialize (X L (trainS (upperP ka) (N.of_nat y) r)).
 destruct (lin3e17_valb.mergeB_ok _ _ _ _ _ _ _ _ (N.of_nat y)
    (ls L (btoks [bigToken s n])) r M ltac:(clear - Y;lia)) as (_ & _ & Run).
 replace (N.to_nat (N.of_nat y-4)) with (y-4) in Run by lia.
 assert (E:N.to_nat (bigSix ka)=6*Lp (upperP ka)).
 { unfold bigSix. rewrite lin3e0_fastphi.LpF_eq,LpN_eq. lia. }
 cbn [trailR] in X. rewrite E in X.
 unfold G in X. rewrite Nat2N.id,lin3d31_orbit.phiO_N in X.
 unfold ascent,nextRear. rewrite upperSize.
 exact (evstep_progress_trans _ _ _ _ X Run).
Qed.

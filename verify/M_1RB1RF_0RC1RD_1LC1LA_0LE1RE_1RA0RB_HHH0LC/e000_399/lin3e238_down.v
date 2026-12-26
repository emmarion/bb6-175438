From BusyCoq Require BB62 Helper TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3e9_unit lin3e9_inv lin3e17_valb lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e223_place lin3e230_fire lin3e236_deposit lin3e236_back lin3e238_guard lin3e238_cross lin3e230_enter.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition down4 ka l rho m h Rt :=
 cfgR l (N.to_nat m) (enc (fst (phiFN (FE (even4 ka) tE) rho)))
   (tc tE *> [S0]^^(h-4) *> den Rt 0inf).
Theorem descend3 ka r s n G h Rt l :
 3<=ka -> (s<=2*LpN (third ka))%N ->
 (Z.of_N G-Z.of_N (bOf (third ka) s)=r)%Z ->
 allows3 ka r -> 4100<=h ->
 exists rho m,
 (rho<LpN (even4 ka))%N /\ merged4 ka r rho m /\
 upAt (front3 ka) l s n G (den (stored3 ka h Rt) 0inf) -[tm]->+
 down4 ka (ls l (btoks [bigToken s n])) rho m h Rt.
Proof.
 intros K T E F H.
 destruct (cross3 ka r s n G K T E F) as (a & b & rho & m & (_ & _ & Walk0) & M & A).
 destruct (mergeB_ok _ _ _ _ _ _ _ _ (N.of_nat h) (ls l (btoks [bigToken s n]))
   (den Rt 0inf) M ltac:(lia)) as (_ & R & Run).
 exists rho,m. split;[exact R|]. split;[exact A|].
 assert (P:1<=front3 ka) by (unfold front3,Pnx;lia).
 unfold upAt,stored3,down4. rewrite six3. cbn [runsZ].
 rewrite trailRuns_den,denA_some by exact P. cbn [runsB].
 replace (N.to_nat (N.of_nat h-4)) with (h-4) in Run by lia. rewrite Nat2N.id in Run |- *.
 eapply evstep_progress_trans;[apply Walk0|exact Run].
Qed.

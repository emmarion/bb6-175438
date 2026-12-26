From BusyCoq Require BB62 Helper TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3e9_unit lin3e9_inv lin3e17_valb.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e223_place lin3e41_tow lin3e230_enter lin3e20_zone.
Import ListNotations.
From L3 Require Import lin3e306_cross lin3e227_upper lin3e299_loose.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition loose_down P l rho m h Rt :=
 cfgR l (N.to_nat m) (enc (fst (phiFN (FE (PEof P) tE) rho)))
   (tc tE *> [S0]^^(h-4) *> den Rt 0inf).
Definition left_gap P u := Z.to_nat (u-tollL P).
Theorem loose_descend d r s n G u Rt l :
 let P:=dP d in let h:=left_gap P u in
 LvD d -> (s<=2*LpN (S P))%N ->
 (Z.of_N G-Z.of_N (bOf (S P) s)=r)%Z ->
 admissible_input d r -> 4100<=h ->
 exists rho m,
 (rho<LpN (PEof P))%N /\ merge_values P r rho m /\
 upAt P l s n G (den (runsZ P [loose P u] Rt) 0inf) -[tm]->+
 loose_down P (ls l (btoks [bigToken s n])) rho m h Rt.
Proof.
 intros P h K T E F H.
 destruct (loose_cross d r s n G K T E F) as (a & b & rho & m & (_ & _ & Walk0) & M & A).
 destruct (mergeB_ok _ _ _ _ _ _ _ _ (Z.to_N (u-tollL P)) (ls l (btoks [bigToken s n]))
   (den Rt 0inf) M ltac:(unfold h,left_gap in H;lia)) as (_ & R & Run).
 exists rho,m. split;[exact R|]. split;[exact A|].
 assert (P1:1<=P) by (unfold P;pose proof (proj1 K);lia).
 unfold upAt,loose,loose_down. cbn [runsZ].
 rewrite trailRuns_den,denA_some by exact P1. cbn [runsB].
 replace (N.to_nat (Z.to_N (u-tollL P)-4)) with (h-4) in Run by (unfold h,left_gap;lia).
 replace (N.to_nat (Z.to_N (u-tollL P))) with h in Run |- * by (unfold h,left_gap;lia).
 eapply evstep_progress_trans;[apply Walk0|exact Run].
Qed.

From BusyCoq Require TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3b1_jump lin3b2_rle lin3e9_unit lin3e9_inv lin3e17_valb.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e223_place lin3e41_tow lin3e213_train lin3e230_enter lin3e212_merge lin3e220_boundary lin3e212_cost lin3e214_ceiling lin3e20_zone.
Import ListNotations.
From L3 Require Import lin3e306_cross lin3e227_upper lin3e299_loose lin3e306_descend lin3e42_fast lin3e306_gap lin3e306_contact lin3e537_cross lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem lone_descend d r s n G u Rt l :
 let P:=dP d in let h:=left_gap P u in
 (s<=2*LpN (S P))%N ->
 (Z.of_N G-Z.of_N (bOf (S P) s)=r)%Z ->
 loneAdmission d r -> 4100<=h ->
 exists rho m,
 (rho<LpN (PEof P))%N /\ merge_values P r rho m /\
 upAt P l s n G (den (runsZ P [loose P u] Rt) 0inf) -[tm]->+
 loose_down P (ls l (btoks [bigToken s n])) rho m h Rt.
Proof.
 intros P h T E F H. pose proof (proj1 (proj1 F)) as K.
 destruct (lone_cross d r s n G T E F) as (a & b & rho & m & (_ & _ & Walk0) & M & A).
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
Local Open Scope Z_scope.
Lemma lone_band d r h : RegA (dP d) -> loneAdmission d r ->
 2*Z.of_nat h<=p4 (PEof (dP d)) ->
 let P:=dP d in let q:=PEof P in
 p4 q<=2*deficit P r h /\ 2*deficit P r h<3*p4 q.
Proof.
 intros S0 R W P q. destruct (proj2 (lone_range _ _ R)) as [A B].
 pose proof (lin3e212_cost.merge_floor P S0 r A).
 pose proof (lin3e214_ceiling.ceiling P S0 r ltac:(pose proof (proj1 (proj1 S0));unfold P;lia) B).
 unfold deficit,lin3e212_merge.debit,q,P in *. rewrite p4_eq in W |- *. lia.
Qed.
Local Open Scope nat_scope.
Theorem lone_contact d r s n G u Rt l :
 let P:=dP d in
 RegA P -> loneAdmission d r -> short_gap P u ->
 (s<=2*LpN (S P))%N -> (Z.of_N G-Z.of_N (bOf (S P) s)=r)%Z ->
 contact_info P r u /\
 upAt P l s n G (den (runsZ P [loose P u] Rt) 0inf) -[tm]->+
 contact_at P r u (ls l (btoks [bigToken s n])) (den Rt 0inf).
Proof.
 intros P R F B L E. destruct (exact_gap P u B) as [A W].
 destruct (lone_descend d r s n G u Rt l L E F A) as (rho & m & X & M & Path).
 set (h:=left_gap P u) in *. set (q:=PEof P) in *.
 pose proof (lone_band d r h R F W) as T. cbv zeta in T. fold P q in T.
 destruct (merged_data _ _ _ _ h X M ltac:(lia)) as (C & Y & Z0).
 pose proof (signed_contact q rho (N.to_nat m) (h-4) 0 (ls l (btoks [bigToken s n])) (den Rt 0inf) C) as D.
 cbv zeta in D. fold P q in Y,Z0. rewrite Y,Z0 in D.
 destruct D as [Run Cut].
 destruct (select_contact _ _ _ _ _ _ _ Cut) as (_ & _ & _ & Ready).
 pose proof (four_pos q) as Pos.
 split.
 - split;[exact T|]. apply Ready. cbv zeta in T. clear - T Pos. lia.
 - eapply progress_evstep_trans;[exact Path|exact Run].
Qed.

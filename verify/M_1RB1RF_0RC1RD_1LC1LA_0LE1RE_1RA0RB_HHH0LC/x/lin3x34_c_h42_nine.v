From L3 Require lin3e27_geo lin3e288_reserve lin3e415_floor lin3e41_tow lin3e525_tick lin3e549_weight lin3h32_line lin3h41_mass lin3x17_row lin3x34_c_h42_mass.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e41_tow.
Import ListNotations.
From L3 Require Import lin3e288_reserve lin3e27_geo lin3e525_tick lin3e549_weight lin3h32_line.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e38_k2.kap2K lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e39_inst.kapT lin3e39_inst.lamT.
From L3 Require Import lin3h41_mass lin3e549_weight.
Local Open Scope Z_scope.
Lemma born_floor e W x U K u rs G :
 let P:=dP e in
 lin3x17_row.rowRect e W x U K -> 0<=dkap e -> 1<=dlo e ->
 ladderG e W u 0 rs -> (1<=length rs /\ 3*length rs<=2*u+3)%nat -> (u+8<=U)%nat -> (length rs+4<=K)%nat -> rich P G -> readyGap e (rs,G,None,None) ->
 4^Z.of_nat P<=xinR e x u rs G 0.
Proof.
 intros P RG Y2 Lo1 L Hn HU HK Ri G0.
 pose proof RG as (HD & HA & H4 & Hl & HW & Hin & Htest & _).
 assert (Nr:rs<>[]) by (intro Z0;rewrite Z0 in Hn;cbn in Hn;lia).
 pose proof (ladder_lastG e W H4 u rs 0 Nr L) as Mx. change (0+length rs-1)%nat with (length rs-1)%nat in Mx.
 set (xc:=last rs 0) in *.
 destruct (Htest u (length rs-1)%nat xc ltac:(lia) ltac:(lia) ltac:(lia) Mx) as ((Lox & _) & _).
 assert (X1:1<=xc) by lia.
 unfold massG in Mx.
 pose proof (lin3x34_c_h42_mass.massQ e W x U K RG 0 u rs G L Hn ltac:(lia) ltac:(lia) Ri G0) as M0.
 change (Z.of_nat 0) with 0 in M0. rewrite Z.pow_0_r,Z.mul_1_l in M0. unfold upMass in M0.
 apply (lin3e415_floor.link_floor P (dlam e) (dkap e) xc _ HA ltac:(lia));[unfold vL;nia|unfold vL;nia|].
 rewrite Mx. exact M0.
Qed.

From L3 Require lin3e127_toti lin3e227_upper lin3e230_cost lin3e230_tight lin3e288_reserve lin3e34_tr lin3e35_hcr lin3e42_fast lin3e93_sweep lin3e9_inv lin3e9_unit.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e9_unit lin3e9_inv.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e227_upper lin3e230_tight.
Import ListNotations.
From L3 Require Import lin3e42_fast lin3e288_reserve lin3e230_cost lin3e34_tr lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque thirdGap save.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e39_inst.lamT lin3e39_inst.kapT.
From L3 Require Import lin3e42_fast lin3e9_unit lin3e227_upper lin3e34_tr lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e223_place.upperP.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Transparent lin3e223_place.upperP.
From L3 Require Import lin3e9_inv lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e108_end.UKg tollL KR AP.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Transparent tollL.
From L3 Require Import lin3e34_tr lin3e230_cost lin3e9_inv.
Import ListNotations.
From L3 Require Import lin3e35_hcr lin3e127_toti lin3e288_reserve lin3e93_sweep.
Local Open Scope nat_scope.
Lemma large_any P x G a :
 RegA P -> rich P G -> (0<=a)%Z -> (x<=AP P)%Z ->
 (MRof P x<=Z.of_N (hold P G a)-4)%Z.
Proof.
 intros R H L B.
 pose proof (cost_merge P 0 R ltac:(pose proof (Z.pow_pos_nonneg 4 (Z.of_nat P) ltac:(lia) ltac:(lia));lia)) as M.
 unfold rich in H. rewrite p4_eq in H,M.
 assert (Eq:(MRof P x=MRof P 0+128*4^Z.of_nat P*x)%Z).
 { unfold MRof. ring. }
 rewrite Eq. unfold hold,gz.
 pose proof (no_loss (Z.of_N G-4+4*a-KR P-tollL P)).
 pose proof (Z.pow_pos_nonneg 4 (Z.of_nat P) ltac:(lia) ltac:(lia)).
 rewrite (AP_R P (proj1 R)) in B. pose proof (pow4_L P) as E.
 rewrite Nat2Z.inj_succ,Z.pow_succ_r in E by lia.
 set (X:=(4^Z.of_nat P)%Z) in *. nia.
Qed.
Local Transparent thirdGap save.
Local Opaque thirdGap save.

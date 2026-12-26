From L3 Require lin3e213_train lin3e27_geo lin3e288_reserve lin3e39_inst lin3e39_link lin3e41_tow lin3e549_error lin3e549_fee lin3e549_field lin3e549_weight lin3e93_sweep.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e41_tow lin3e288_reserve lin3e213_train.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e27_geo lin3e39_link.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e39_inst lin3e549_fee lin3e549_weight lin3e549_error lin3e549_field lin3e93_sweep.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e257_div.token lin3e230_cost.thirdGap lin3e257_div.bill save lin3e271_full.train_cost.
Definition rowCore d r h := cycleCore d r (4+4*h) (1+2*h).
Definition rowGap d r h := paidGap d (rowCore d r h).
Definition rowSend d r h := toRow d (rowCore d r (S h)) (rowGap d r h).
Definition rowReady d r h := cycleReady d (rowCore d r h) (rowGap d r h).
Lemma step_core d r h : 2<=dlam d ->
 rowCore d r (S h)=nextCore d (rowCore d r h).
Proof.
 intro L. unfold rowCore.
 replace (4+4*S h)%nat with (S (S (S (S (4+4*h))))) by lia.
 replace (1+2*S h)%nat with (S (S (1+2*h))) by lia.
 exact (proj2 (proj2 (proj2 (fields_cycle d r (4+4*h) (1+2*h) 0%N L ltac:(lia))))).
Qed.
Lemma restored d x :
 rich (dP d) (paidGap d x) -> Z.of_N (paidGap d x)=fromRow d x-2.
Proof.
 unfold rich,paidGap. pose proof (four_pos (dP d)) as B.
 assert (U:0<4096*(p4 (dP d)*p4 (dP d))) by nia. lia.
Qed.
Theorem row_mass d r h :
 rowReady d r h -> upMass d (rowSend d r h)=projected d (rowCore d r h).
Proof.
 intro H. unfold rowSend. rewrite step_core by exact (proj1 (proj2 (proj1 H))).
 apply ordinary_mass;[exact H|]. apply restored. exact (proj2 (proj2 (proj2 (proj2 H)))).
Qed.
Theorem row_step d r h :
 rowReady d r h -> rowReady d r (S h) ->
 rowSend d r (S h)=sendNext d (rowSend d r h).
Proof.
 intros H B. pose proof (proj1 (proj2 (proj1 H))) as L.
 pose proof (lamNext_ge _ L) as M.
 apply (Z.mul_reg_l _ _ (lamNext (dlam d)-1));[lia|].
 apply (proj1 (Z.add_cancel_r _ _ (kapLv (dlam d) (dkap d) (dP d)))).
 change (upMass d (rowSend d r (S h))=upMass d (sendNext d (rowSend d r h))).
 rewrite (row_mass _ _ _ B),step_core by exact L.
 unfold upMass,sendNext. rewrite vL_scG. fold (upMass d (rowSend d r h)).
 rewrite (row_mass _ _ _ H). unfold projected,nextCore. rewrite vL_T4G. ring.
Qed.

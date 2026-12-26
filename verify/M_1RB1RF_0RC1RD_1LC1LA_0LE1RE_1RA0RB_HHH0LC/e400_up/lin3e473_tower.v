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
From L3 Require Import lin3e35_kap lin3e36_res lin3e36_resK lin3e216_room lin3e83_law lin3e221_loop lin3e221_next lin3e203_ret lin3e368_origin lin3e224_class lin3e224_margin lin3e228_loop lin3e25_body lin3e371_drain lin3e366_join lin3e359_end lin3e359_scale lin3e96_ind lin3e371_tower lin3e472_m4 lin3e472_room lin3e358_entry lin3e368_regular lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition ready_regular n Fb m a nn k r :=
 let ka:=level n in
 regularTests ka a nn k 11 0 /\
 fitsK ka (pairBase ka false 6+18) /\ window ka 12 1 2 /\
 throughD ka (depthD ka)+3<=m /\ Fin r /\
 exists gd, c0 -[tm]->+ DthAt (S n) Fb false gd r /\ room_after n gd (3*p4 m).
Lemma enough_depth ka m : throughD ka (depthD ka)+3<=m ->
 regularBudget ka (3*p4 m) /\ towerBudget ka (3*p4 m).
Proof.
 intro H. pose proof (tower_formula ka). pose proof (lin3e366_join.depth_formula ka).
 unfold regularBudget,towerBudget,power. rewrite <-!p4_eq.
 pose proof (compare_p4 (next_size (P0K ka)+3) m ltac:(lia)).
 pose proof (compare_p4 (depthD ka+3) m ltac:(lia)).
 pose proof (compare_p4 (throughD ka (depthD ka)+3) m H). split;lia.
Qed.
Lemma early_seven : fitsK 7 (pairBase 7 false 6+18) /\ window 7 12 1 2.
Proof.
 change (pairBase 7 false 6+18) with 23.
 unfold fitsK,window,largeExp,lin3e224_margin.margin,smallIndex,lin3e83_law.pK,PbK. change (i0K 7) with 5.
 pose proof (PZ 7 ltac:(lia)). pose proof (lZ 7 ltac:(lia)). lia.
Qed.
Lemma train7 : Z.of_nat (throughD 7 (depthD 7))=3642670%Z.
Proof.
 pose proof (f_equal Z.of_nat (tower_formula 7)) as E.
 pose proof (f_equal Z.of_nat (regular_size _ _ seven_size)) as A.
 rewrite !Nat2Z.inj_add,!Nat2Z.inj_mul in E,A. rewrite N_nat_Z in A. lia.
Qed.
Definition height7 := finalQ-17.
Local Opaque p4 depthD throughD PK P0K.

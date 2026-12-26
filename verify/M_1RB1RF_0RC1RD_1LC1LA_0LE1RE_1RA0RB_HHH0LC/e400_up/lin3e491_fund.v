From BusyCoq Require Helper TM.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e35_kap lin3e137_cnt lin3e35_cst.
Import ListNotations.
From L3 Require Import lin3e17_law lin3c3_marker lin3e216_room lin3e213_train lin3e359_end lin3e92_inv lin3e92_crossz lin3e480_prices lin3e134_tok lin3e480_early lin3e360_open lin3e358_entry lin3e366_join lin3e371_drain lin3e221_loop lin3e91_chain lin3e486_front lin3e20_zone lin3e490_post lin3e490_return lin3e490_place lin3e223_token lin3e223_place lin3e203_ret lin3e473_tower lin3e491_bounds lin3e370_initial lin3e367_join lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma paid_range ka y z :
 (6<=ka)%nat -> (upperP ka+5<=z)%nat ->
 p4 (S z)<=Z.of_nat y<=120*p4 z ->
 let w:=lowerGap ka 12 1 (N.of_nat y) in 2*p4 z<=Z.of_nat w<=120*p4 z.
Proof.
 intros K H (L & U) w.
 pose proof (compare_p4 (upperP ka) z ltac:(lia)).
 pose proof (four_pos (upperP ka)). rewrite fourS in L.
 pose proof (early_price ka 12 3 K ltac:(lia) ltac:(lia) ltac:(unfold expZ;lia)) as (C & _).
 pose proof (capK_big ka ltac:(lia)).
 destruct (remT_range ka ltac:(lia) 12 3 ltac:(lia) ltac:(unfold expOK;lia) C) as (G & _).
 pose proof (compare_p4 (S (S (S (PK ka)))) z ltac:(unfold upperP,Pnx in H;lia)) as A.
 rewrite !fourS in A. pose proof (lin3e17_law.LpN_Z (PK ka)) as T.
 rewrite <-p4_eq,fourS in T.
 pose proof (tok_div3 ka ltac:(lia) 12 3 ltac:(lia) ltac:(unfold expOK;lia)) as D.
 rewrite KR_K in D by lia.
 unfold w,lowerGap. change (2+1)%nat with 3%nat. lia.
Qed.
Local Open Scope nat_scope.
Definition funded14 n Fb R d src :=
 let ka:=level n in let z:=depthD ka in
 exists f w, (d-power (next_size (P0K ka))-power z<=Z.of_nat f /\
  2*p4 z<=Z.of_nat w<=120*p4 z)%Z /\
 src -[tm]->+ three_paid ka 12 (from_index (S n) Fb 14) w (mk6 *> end_train z f R).
Theorem funded_open n gd R e :
 let ka:=level n in
 6<=ka -> throughD ka (depthD ka)+3<=e -> room_after n gd (3*p4 e)%Z ->
 funded14 n (Fb1R (S n)) R (3*p4 e)%Z (start_regular n gd R).
Proof.
 intros ka K M D.
 destruct (saved_bounds (S n) (Fb1R (S n)) R (3*p4 e)%Z (start_regular n gd R)
   K (proj1 (enough_depth ka e M)) (regular_odd n gd R e K M D)) as (y & f & (B & F) & Run).
 fold ka in B,F.
 pose proof (paid_range ka y _ K (proj1 (wideD ka)) B) as Y.
 pose proof (return_room ka y (proj1 B)) as U.
 pose proof (compare_p4 6 (upperP ka) ltac:(unfold upperP,Pnx;lia)) as O.
 change (4096<=p4 (upperP ka))%Z in O.
 set (k:=y-2). assert (A:y=k+2) by (unfold k;lia).
 exists f,(lowerGap ka 12 1 (N.of_nat y)). split;[exact (conj F Y)|].
 rewrite A in U,Run |- *.
 destruct (place_three ka 10 (from_index (S n) (Fb1R (S n)) 14) k (end_train (depthD ka) f R)
   K ltac:(lia) ltac:(lia) ltac:(lia)) as (_ & Path).
 assert (J:from_index (S n) (Fb1R (S n)) 12=two_in ka 10 (from_index (S n) (Fb1R (S n)) 14)).
 { unfold from_index. replace (cntA (S n) false-12) with (S (S (cntA (S n) false-14)))
   by (pose proof (kL_ge (S n));unfold cntA;destruct (Nat.even (S n));lia). reflexivity. }
 unfold post_saved in Run. rewrite J in Run. eapply progress_trans;[exact Run|exact Path].
Qed.

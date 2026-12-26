From L3 Require lin3e221_loop lin3e223_place lin3e226_space lin3e230_fire lin3e38_fin lin3e503_direct lin3e508_dist lin3e93_sweep lin3ex6u_c_x06_w_h16_open lin3h14_open lin3h15_base lin3h15_e505_pay lin3h15_e505_turn lin3h15_e525_plan lin3h16_base lin3h16_e512_range lin3h16_e513_gap lin3h16_e526_test lin3h16_open lin3h16_stop lin3x03_pay lin3x03_u_e525_root.
From Coq Require Import List Arith Lia NArith ZArith Bool.
From L3 Require Import lin3e223_place lin3e221_loop lin3e226_space lin3e230_fire lin3e38_fin lin3e503_direct lin3e508_dist lin3e93_sweep lin3h14_open lin3h15_base lin3h15_e505_pay lin3h15_e505_turn lin3h15_e525_plan lin3h16_base lin3h16_e512_range lin3h16_e513_gap lin3h16_e526_test lin3h16_open.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e227_relay.balanceAt.
From L3 Require Import lin3h16_stop.
Local Notation matureLine := lin3x03_pay.anyLevel.
Lemma origin_checks ka :
 9<=ka<=ka ->
 @canLand true ka 3 2 /\ merge_test (upperP ka) (D02K ka) (@payout true ka 0).
Proof.
 intro K.
 destruct (@lin3x03_u_e525_root.root_legacy true ka 3 (2,0%N,Some 0%N,Some 0%N) ltac:(lia) I (conj eq_refl eq_refl)) as [A X].
 split.
 - intros j J. destruct (le_dec (@first_date true ka+j) 3) as [D|D].
   + exact (proj1 (@paid_since true ka 3 j ltac:(lia) ltac:(lia) D)).
   + apply A;lia.
 - destruct (le_dec (@first_date true ka+2) 3) as [D|D].
   + exact (proj2 (@paid_since true ka 3 2 ltac:(lia) ltac:(lia) D)).
   + apply X;lia.
Qed.
Lemma origin_limits n y :
 let ka:=level n in let e:=exitSize n in
 9<=ka<=ka -> (p4 e<=Z.of_nat y<=16*p4 e)%Z ->
 (Z.of_nat y<=2*@saved true ka 0 y /\ 2*@saved true ka 0 y<p4 (third ka))%Z.
Proof.
 intros ka e K [Y1 Y2]. destruct (open_sizes n) as [S1 S2]. fold ka e in S1,S2.
 pose proof (quad_le _ _ S1) as H1. rewrite (quad_plus 7),quad_plus in H1. change (p4 7) with 16384%Z in H1.
 pose proof (quad_le _ _ S2) as H2. rewrite quad_plus in H2. change (p4 3) with 64%Z in H2.
 pose proof (quad_pos (upperP ka)) as P0.
 assert (A:(p4 (upperP ka)<=p4 (upperP ka)*p4 (upperP ka))%Z) by nia.
 destruct (@saved_limits true ka 0 y ltac:(unfold spanW;lia) ltac:(lia)) as [B C].
 split;[exact B|lia].
Qed.
Theorem origin_stops n y :
 let ka:=level n in let e:=exitSize n in
 9<=ka<=ka -> (p4 e<=Z.of_nat y<=16*p4 e)%Z ->
 stopsAt ka y (@descriptor true ka).
Proof.
 intros ka e K Y. split;[reflexivity|].
 destruct (lin3ex6u_c_x06_w_h16_open.open_rises ka y ltac:(lia) (entry_funds n y (proj1 Y))) as [_ F].
 pose proof (@request_stops true n y ltac:(unfold spanW;fold ka;lia) (origin_checks ka K)
   (origin_limits n y K Y) F) as S.
 cbv zeta in S. fold ka in S. rewrite (@amount_at true ka 3) in S. exact S.
Qed.

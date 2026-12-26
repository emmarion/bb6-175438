From L3 Require lin3e20_zone lin3e223_place lin3e224_cross lin3e27_geo lin3e35_hcr lin3e35_kap lin3e508_dist lin3e510_size lin3e511_price lin3e83_law lin3e92_crossz lin3e93_sweep lin3h15_base lin3h16_base lin3h16_e511_scale lin3h16_e512_hit.
From Coq Require Import Arith Lia NArith ZArith.
From L3 Require Import lin3e35_kap lin3e27_geo lin3e508_dist lin3e510_size lin3e35_hcr lin3e83_law lin3e92_crossz lin3e93_sweep.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e38_k2.kap2K.
From L3 Require Import lin3e20_zone lin3e223_place lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K.
From L3 Require Import lin3e511_price lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K.
From L3 Require Import lin3e224_cross lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K.
From L3 Require Import lin3h15_base lin3h16_base lin3h16_e511_scale lin3h16_e512_hit.
Section Line.
Context {LINE_ : Line}.
Local Notation weight_bound := (@lin3h16_e511_scale.weight_bound LINE_).
Local Notation weight_shape := (@lin3h16_e511_scale.weight_shape LINE_).
Lemma carry_room d :
 3185<=carryA d /\ 32*carryA d<=p4 (height d) /\
 16000<=carryB d /\ 32*carryB d<=p4 (height d).
Proof.
 destruct (weight_bound d (S d) ltac:(lia)).
 unfold height,carryA,carryB,raised,lam2. rewrite quad_plus. change (p4 24) with 281474976710656. lia.
Qed.
Lemma carry_amount ka d : spanW ka d ->
 exists y:N, 15*Z.of_N y=carryA d+p4 ka*carryB d /\
 4*Z.of_nat (qHigh ka)+7<=Z.of_N y /\ 8*Z.of_N y<p4 (ka+height d).
Proof.
 unfold spanW,spanT. intro K. pose proof (lK_Z ka ltac:(lia)) as L. rewrite <-p4_eq in L.
 destruct (weight_shape d (S d)) as [[b E] _].
 set (x:=1279+3200*Z.of_N (lK ka)+(1+4*lam2)*b*(87+30*p4 ka)).
 assert (A:15*x=carryA d+p4 ka*carryB d).
 { unfold x,carryA,carryB,raised. rewrite E. ring_simplify. lia. }
 destruct (carry_room d) as (C & D & F & G).
 pose proof (quad_pos ka).
 pose proof (upper_level ka ltac:(lia)) as P.
 assert (B:4*Z.of_nat (qHigh ka)+7<=x) by (unfold qHigh;nia).
 exists (Z.to_N x). rewrite Z2N.id by lia. rewrite (quad_plus ka). repeat split;try assumption;nia.
Qed.
Lemma height_space ka d : spanW ka d ->
 (2*(ka+height d)<=P0K ka /\ 3*(ka+height d-1)+2<=qHigh ka)%nat.
Proof.
 unfold spanW,spanT. intro K. pose proof (pK_big ka ltac:(lia)).
 unfold qHigh,upperP,Pnx,PK,height,widthR,spanT,pK in *. lia.
Qed.
End Line.

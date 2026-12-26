From L3 Require lin3e123_tg lin3e20_zone lin3e714_train lin3e93_sweep.
From Coq Require Import List Arith Lia NArith ZArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone lin3e123_tg lin3e714_train lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque p4 lin3e111_marg.BQ.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque p4 lin3e111_marg.BQ lin3e107_sweep.vfrzX vmk vend.
Definition upRoom r P q :=
 (1<=r<=Z.of_nat P)%Z /\ 128<=P /\ Pnx P<=q /\ q+P+1<=limit P.
Lemma lift_price r P q :
 upRoom r P q ->
 (r*(r+1)*(256*p4 (Pnx P))<=2*p4 (q+P+1))%Z.
Proof.
 intros (D & L & Q & _).
 assert (A:(r*(r+1)*256<=2*p4 P)%Z).
 { pose proof (pow4_grow P ltac:(lia)) as H.
   change (2^43)%Z with 8796093022208%Z in H.
   assert (B:((Z.of_nat P+2)^2<=(Z.of_nat P+2)^4)%Z) by (apply Z.pow_le_mono_r;lia).
   nia. }
 assert (B:(0<=p4 (Pnx P))%Z) by (pose proof (big_price (Pnx P) ltac:(unfold Pnx;lia));lia).
 pose proof (Z.mul_le_mono_nonneg_r _ _ _ B A) as U.
 rewrite Z.mul_assoc. refine (Z.le_trans _ _ _ U _).
 rewrite <-Z.mul_assoc,!p4_eq,<-Z.pow_add_r by lia.
 apply Z.mul_le_mono_nonneg_l;[lia|apply Z.pow_le_mono_r;lia].
Qed.

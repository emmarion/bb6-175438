From L3 Require lin3e105_skel lin3e123_tg lin3e714_train lin3e93_sweep.
From Coq Require Import List Arith Lia NArith ZArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e105_skel lin3e123_tg lin3e714_train lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque p4 lin3e111_marg.BQ.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque p4 lin3e111_marg.BQ lin3e107_sweep.vfrzX vmk vend.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Definition halfP P := 2*P+6.
Definition stagedRoom r P q :=
 (1<=r /\ r+1<=Z.of_nat P)%Z /\ 128<=P /\ halfP P<=q /\ q+P+1<=limit P.
Definition smallFee P g :=
 (p4 P<=Z.of_N g<=p4 (halfP P))%Z /\ rN g=1.
Lemma raise_bound r P M q :
 (1<=r<=Z.of_nat P)%Z -> 128<=P -> P<=M -> P+M<=q ->
 (r*(r+1)*(256*p4 M)<=2*p4 q)%Z.
Proof.
 intros D L Y Q.
 assert (A:(r*(r+1)*256<=2*p4 P)%Z).
 { pose proof (pow4_grow P ltac:(lia)) as H.
   change (2^43)%Z with 8796093022208%Z in H.
   assert (B:((Z.of_nat P+2)^2<=(Z.of_nat P+2)^4)%Z) by (apply Z.pow_le_mono_r;lia).
   nia. }
 assert (B:(0<=p4 M)%Z) by (pose proof (big_price M ltac:(lia));lia).
 pose proof (Z.mul_le_mono_nonneg_r _ _ _ B A) as U.
 rewrite Z.mul_assoc. refine (Z.le_trans _ _ _ U _).
 rewrite <-Z.mul_assoc,!p4_eq,<-Z.pow_add_r by lia.
 apply Z.mul_le_mono_nonneg_l;[lia|apply Z.pow_le_mono_r;lia].
Qed.

From L3 Require lin3e20_zone lin3e223_place lin3e224_cross lin3e27_geo lin3e35_kap lin3e481_width lin3e482_checkwin lin3e493_match lin3e507_bill lin3e507_bit lin3e508_dist lin3e511_price lin3e511_rem lin3e511_scale lin3e512_cert lin3e512_guard lin3e512_hit lin3e557_earlyguard lin3e557_words lin3e83_law lin3e92_crossz lin3e93_sweep lin3e9_inv.
From Coq Require Import Arith Lia NArith ZArith.
From L3 Require Import lin3e35_kap lin3e27_geo lin3e508_dist lin3e511_scale lin3e83_law lin3e92_crossz lin3e93_sweep.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e38_k2.kap2K.
From L3 Require Import lin3e9_inv lin3e20_zone lin3e223_place lin3e481_width lin3e493_match lin3e511_rem lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K.
From L3 Require Import lin3e511_price lin3e507_bit lin3e507_bill lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K.
From L3 Require Import lin3e512_hit lin3e224_cross lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K.
From L3 Require Import lin3e512_cert lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K.
From L3 Require Import lin3e512_cert lin3e557_words lin3e482_checkwin lin3e93_sweep.
Local Open Scope Z_scope.
Theorem regular_test ka :
 (7<=ka)%nat ->
 let h:=fixedWidth ka in
 wquick (N.of_nat (qHigh ka)) h h 3 (fixedHit ka)=true.
Proof.
 intros K h. destruct (fixed_words ka ltac:(lia)) as (B & C & D & E & F & G).
 pose proof (fixed_amount ka ltac:(lia)) as A.
 pose proof (upper_level ka ltac:(lia)) as V.
 pose proof (quad_pos ka) as U.
 assert (J:Z.of_nat ka<=p4 ka).
 { clear - K. clear K. induction ka as [|ka IH];[change (p4 0) with 1;lia|].
   rewrite quad_step. pose proof (quad_pos ka). lia. }
 assert (Q:Z.of_N (N.of_nat (qHigh ka))=2*Z.of_nat (upperP ka)+4).
 { unfold qHigh. lia. }
 apply higher_prices;try assumption.
 - unfold h,fixedWidth;lia.
 - unfold h,fixedWidth;lia.
 - unfold qHigh;lia.
 - unfold qHigh,h,fixedWidth. lia.
 - apply N2Z.inj_le. rewrite radix_Z,N2Z.inj_add,N2Z.inj_mul,Q.
   replace h with (ka+6)%nat by (unfold h,fixedWidth;lia).
   rewrite quad_plus. change (p4 6) with 4096. lia.
 - apply N2Z.inj_le. rewrite N2Z.inj_add,N2Z.inj_mul,Q. lia.
Qed.
Lemma regular_residue ka d :
 (7<=ka)%nat -> (ka+7<=spanT d)%nat ->
 charge ka d (ka+7)=Z.of_N (fixedHit ka).
Proof.
 intros K D. assert (L:(6<=ka)%nat) by lia.
 assert (W:(2*(ka+7)<=P0K ka)%nat) by (pose proof (pK_big ka ltac:(lia));unfold PK,pK in *;lia).
 destruct (paid_low ka d (S d) (ka+7) L W) as [z B].
 destruct (paid_low ka (S d) (S d) (ka+7) L W) as [t C]. rewrite comp_next in C.
 destruct (proj2 (weight_shape d (S d))) as [v V].
 replace (spanT d) with ((ka+7)+(spanT d-(ka+7)))%nat in V by lia.
 rewrite quad_plus in V. set (w:=v*p4 (spanT d-(ka+7))) in *.
 assert (E:weight d (S d)=p4 (ka+7)*w) by (unfold w;rewrite V;ring).
 pose proof (combine_hit _ _ (weight d (S d)) _ _ _ _ _ (upper_level ka ltac:(lia)) B C) as H.
 rewrite E in H.
 pose proof (fixed_amount ka ltac:(lia)) as A.
 rewrite <-(charge_value ka d _ 0 L W). unfold realHit.
 rewrite hit_low by (unfold upperP,Pnx,PK;lia).
 pose proof (proj1 (fixed_words ka ltac:(lia))) as S0. apply N2Z.inj_lt in S0.
 rewrite radix_Z,N2Z.inj_mul in S0.
 replace (S (fixedWidth ka)) with (ka+7)%nat in S0 by (unfold fixedWidth;lia).
 symmetry. rewrite <-(Z.mod_small (Z.of_N (fixedHit ka)) (p4 (ka+7)) ltac:(lia)) at 1.
 symmetry. replace (ka+7)%nat with (S (ka+6)) by lia.
 rewrite p4_eq. apply (cancel15 _ _ _
   (z+4*t-(1+4*lam2)*w*(87+30*p4 ka))).
 unfold mZ. rewrite <-p4_eq. replace (S (ka+6)) with (ka+7)%nat by lia.
 ring_simplify in H. ring_simplify. lia.
Qed.
Theorem regular_accepts ka d :
 (7<=ka)%nat -> (ka+7<=spanT d)%nat ->
 accepts ka d (fixedWidth ka) (fixedWidth ka) 3=true.
Proof.
 intros K D. unfold accepts.
 replace (S (fixedWidth ka)) with (ka+7)%nat by (unfold fixedWidth;lia).
 rewrite regular_residue,N2Z.id by assumption.
 replace (Z.to_N (2*sizeZ ka+4)) with (N.of_nat (qHigh ka)) by
   (rewrite <-size_value by lia;unfold qHigh;lia).
 apply regular_test,K.
Qed.
From L3 Require Import lin3e557_earlyguard lin3e512_guard lin3e93_sweep.
Local Open Scope Z_scope.
Definition paymentWidth ka d :=
 if Nat.leb (ka+7) (spanT d) then fixedWidth ka else witness ka d.
Theorem regular_payment ka d :
 (7<=ka)%nat ->
 let h:=paymentWidth ka d in (2*S h<=P0K ka)%nat /\ accepts ka d h h 3=true.
Proof.
 intro K. unfold paymentWidth. destruct (Nat.leb_spec (ka+7) (spanT d)) as [D|D].
 - split;[|exact (regular_accepts _ _ K D)].
   pose proof (pK_big ka ltac:(lia)). unfold fixedWidth,pK in *. lia.
 - exact (low_accepts ka d ltac:(lia)).
Qed.

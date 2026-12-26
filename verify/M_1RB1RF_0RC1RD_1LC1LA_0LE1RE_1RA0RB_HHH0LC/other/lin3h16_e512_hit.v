From L3 Require lin3e20_zone lin3e223_place lin3e27_geo lin3e35_kap lin3e493_match lin3e507_bill lin3e508_dist lin3e508_size lin3e510_size lin3e511_price lin3e512_hit lin3e93_sweep lin3e9_inv lin3h15_base lin3h16_e507_bill lin3h16_e511_rem lin3h16_e511_scale.
From Coq Require Import Arith Lia NArith ZArith.
From L3 Require Import lin3e35_kap lin3e27_geo lin3e508_dist lin3e508_size lin3e510_size lin3e93_sweep.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e38_k2.kap2K.
From L3 Require Import lin3e9_inv lin3e20_zone lin3e223_place lin3e493_match lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K.
From L3 Require Import lin3e511_price lin3e507_bill lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K.
From L3 Require Import lin3e512_hit lin3h15_base lin3h16_e507_bill lin3h16_e511_scale lin3h16_e511_rem.
Section Line.
Context {LINE_ : Line}.
Local Notation origin_range := (@lin3h15_base.origin_range LINE_).
Local Notation charge_value := (@lin3h16_e507_bill.charge_value LINE_).
Local Notation paid_low := (@lin3h16_e511_rem.paid_low LINE_).
Definition raised d := (1+4*lam2)*weight d (S d).
Definition carryA d := 3185+87*raised d.
Definition carryB d := 16000+30*raised d.
Definition height d := (widthR (spanT d)+24)%nat.
Lemma factor_next d :
 factorY (10-lineOg+4*S d) (5-lineOg+2*S d)=lam2*factorY (10-lineOg+4*d) (5-lineOg+2*d).
Proof.
 pose proof origin_range as OR_.
 unfold factorY.
 replace (5-lineOg+2*S d-2)%nat with (2+(5-lineOg+2*d-2))%nat by lia.
 replace (2*(10-lineOg+4*S d)+5)%nat with (8+(2*(10-lineOg+4*d)+5))%nat by lia.
 rewrite (quad_plus 8),Nat2Z.inj_add,Z.pow_add_r by lia.
 change (1021^Z.of_nat 2) with 1042441. change (p4 8) with 65536. unfold lam2. ring.
Qed.
Lemma comp_next ka d j : comp ka (S d) j=lam2*comp ka d j.
Proof. unfold comp,weight. rewrite factor_next. ring. Qed.
Theorem carry_residue ka d w y :
 (6<=ka)%nat -> (2*w<=P0K ka)%nat ->
 15*y=carryA d+p4 ka*carryB d ->
 charge ka d w=y mod p4 w.
Proof.
 intros K W Y.
 destruct (paid_low ka d (S d) w K W) as [z B].
 destruct (paid_low ka (S d) (S d) w K W) as [t C]. rewrite comp_next in C.
 pose proof (combine_hit _ _ (weight d (S d)) _ _ _ _ _ (upper_level ka ltac:(lia)) B C) as H.
 fold (raised d) (carryA d) (carryB d) in H.
 rewrite <-Y in H. rewrite <-(charge_value ka d w 0 K W).
 unfold realHit. rewrite hit_low by (unfold upperP,Pnx,PK;lia).
 destruct w as [|w].
 - change (p4 0) with 1. rewrite !Z.mod_1_r. reflexivity.
 - rewrite p4_eq. apply (cancel15 _ _ _ (z+4*t)).
   rewrite p4_eq in H. unfold mZ. ring_simplify in H. ring_simplify. lia.
Qed.
End Line.

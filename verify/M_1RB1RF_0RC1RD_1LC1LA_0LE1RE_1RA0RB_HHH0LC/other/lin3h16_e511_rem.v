From Coq Require Import Arith Lia NArith ZArith.
From L3 Require Import lin3e35_kap lin3e27_geo lin3e38_k2 lin3e508_size lin3e495_res lin3e495_class lin3e227_relay lin3e374_dates lin3e504_age lin3e93_sweep.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque kap2K.
From L3 Require Import lin3e511_rem lin3h15_base lin3h15_e504_hist lin3h16_e511_scale.
Section Line.
Context {LINE_ : Line}.
Local Notation origin_range := (@lin3h15_base.origin_range LINE_).
Local Notation dated_indices := (@lin3h15_base.dated_indices LINE_).
Local Notation due_step := (@lin3h15_e504_hist.due_step LINE_).
Definition comp ka d j := (87+30*p4 ka)*weight d j.
Lemma pay_base ka d w :
 (6<=ka)%nat -> (2*w<=P0K ka)%nat ->
 exists z,15*due ka d= -fixedFee ka-comp ka d 0+p4 w*z.
Proof.
 pose proof origin_range as OR_.
 intros K B. unfold due,remB,balanceAt. destruct (dated_indices d) as [I J].
 replace (indexB irr 2 d) with (20-3*lineOg+8*d)%nat by lia.
 replace (waitB irr 2 d) with (3-lineOg+2*d)%nat by lia.
 destruct (upper_low ka (20-3*lineOg+8*d) (3-lineOg+2*d) w ltac:(lia) B ltac:(unfold shift_exp;lia)) as [z E].
 rewrite (splitY ka (20-3*lineOg+8*d) (10-lineOg+4*d) (2+(3-lineOg+2*d)) ltac:(lia) ltac:(lia)) in E.
 exists z. unfold fixedFee,comp,weight. change (muL lam2^Z.of_nat 0) with 1.
 replace (2+(3-lineOg+2*d))%nat with (5-lineOg+2*d)%nat in * by lia.
 rewrite E. ring.
Qed.
Lemma double_rate ka : comp ka 1 0=lam2*comp ka 0 0.
Proof.
 pose proof origin_range as [OR1 _]. unfold comp,weight. assert (C:(lineOg=0 \/ lineOg=1)%nat) by lia. destruct C as [C|C];rewrite C;[change (factorY (10-0+4*1) (5-0+2*1)) with (lam2*factorY (10-0+4*0) (5-0+2*0))|change (factorY (10-1+4*1) (5-1+2*1)) with (lam2*factorY (10-1+4*0) (5-1+2*0))];ring.
Qed.
Lemma fee_mod ka w : (6<=ka)%nat -> (2*w<=P0K ka)%nat ->
 exists z, 15*kap2K ka=(lam2-1)*fixedFee ka+p4 w*z.
Proof.
 intros K B. destruct (pay_base ka 0 w K B) as [a A].
 destruct (pay_base ka 1 w K B) as [b F].
 rewrite double_rate,(due_step ka 0 K) in F. exists (b-lam2*a).
 exact (subtraction _ _ _ _ _ _ _ A F).
Qed.
Theorem paid_low ka d j w :
 (6<=ka)%nat -> (2*w<=P0K ka)%nat ->
 exists z,15*aged ka j (due ka d)= -fixedFee ka-comp ka d j+p4 w*z.
Proof.
 intros K B. destruct (fee_mod ka w K B) as [a A].
 induction j as [|j IH];[exact (pay_base ka d w K B)|].
 destruct IH as [z E]. exists (muL lam2*z+4*a).
 change (15*(muL lam2*aged ka j (due ka d)+4*kap2K ka)=
    -fixedFee ka-comp ka d (S j)+p4 w*(muL lam2*z+4*a)).
 assert (H:comp ka d (S j)=muL lam2*comp ka d j)
   by (unfold comp,weight;rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia;ring).
 rewrite H. unfold muL,lam2 in *. ring_simplify in A. ring_simplify. lia.
Qed.
End Line.

From Coq Require Import Arith Lia NArith ZArith.
From L3 Require Import lin3e35_kap lin3e27_geo lin3e38_k2 lin3e508_size lin3e511_scale lin3e495_res lin3e495_class lin3e227_relay lin3e374_dates lin3e502_date lin3e504_age lin3e504_hist lin3e93_sweep.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque kap2K.
Definition fixedFee ka := 5960*p4 ka+115.
Definition comp ka d j := (87+30*p4 ka)*weight d j.
Lemma pay_base ka d w :
 (6<=ka)%nat -> (2*w<=P0K ka)%nat ->
 exists z,15*due ka d= -fixedFee ka-comp ka d 0+p4 w*z.
Proof.
 intros K B. unfold due,remB,balanceAt. destruct (dated_indices d) as [I J].
 replace (indexB false 2 d) with (20+8*d)%nat by lia.
 replace (waitB false 2 d) with (3+2*d)%nat by lia.
 destruct (upper_low ka (20+8*d) (3+2*d) w ltac:(lia) B ltac:(unfold shift_exp;lia)) as [z E].
 rewrite (splitY ka (20+8*d) (10+4*d) (2+(3+2*d)) ltac:(lia) ltac:(lia)) in E.
 exists z. unfold fixedFee,comp,weight. change (muL lam2^Z.of_nat 0) with 1.
 replace (2+(3+2*d))%nat with (5+2*d)%nat in * by lia.
 rewrite E. ring.
Qed.
Lemma double_rate ka : comp ka 1 0=lam2*comp ka 0 0.
Proof.
 unfold comp. change (weight 1 0) with (lam2*weight 0 0). ring.
Qed.
Lemma subtraction u v f g a b p :
 15*u= -f-g+p*a -> 15*(lam2*u+v)= -f-lam2*g+p*b ->
 15*v=(lam2-1)*f+p*(b-lam2*a).
Proof. unfold lam2. intros A B. ring_simplify in B. ring_simplify. lia. Qed.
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

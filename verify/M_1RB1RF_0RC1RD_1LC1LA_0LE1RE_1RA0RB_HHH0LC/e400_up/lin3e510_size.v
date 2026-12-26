From Coq Require Import Arith List Lia NArith ZArith Bool.
From L3 Require Import lin3e35_kap lin3e35_hcr lin3e508_dist lin3e508_size lin3e93_sweep.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition smallA m j := 275+1021*1025*87*factorY m j.
Definition smallB m j := 1600+1021*1025*30*factorY m j.
Definition widthR m := (8*m+24)%nat.
Definition childN ka := 92*((p4 ka-1)/3)+24.
Lemma room_t m : (18<=m)%nat -> 240*Z.of_nat (widthR m)<=p4 m.
Proof.
 intro M. unfold widthR. induction M;[change (p4 18) with 68719476736;lia|rewrite quad_step;lia].
Qed.
Lemma room_a m j : (2<=j<=m)%nat ->
 275<=smallA m j /\ 32*smallA m j<=p4 (widthR m) /\
 3200<=smallB m j /\ 32*smallB m j<=p4 (widthR m).
Proof.
 intro J. destruct (factor_size m j J) as [F B].
 unfold widthR,smallA,smallB. replace (8*m+24)%nat with (8*m+12+12)%nat by lia.
 rewrite (quad_plus (8*m+12)). change (p4 12) with 16777216. lia.
Qed.
Lemma amount_child ka m j : (1<=ka)%nat -> (2<=j<=m)%nat ->
 exists y:N, 15*Z.of_N y=smallA m j+p4 ka*smallB m j /\
 4*childN ka+7<=Z.of_N y /\ 8*Z.of_N y<p4 (ka+widthR m).
Proof.
 intros K J.
 pose proof (lK_Z ka K) as R. rewrite <-p4_eq in R.
 set (f:=factorY m j).
 assert (F:(3|f)).
 { exists (493*1021^Z.of_nat (j-2)*p4 (2*m+5)). unfold f,factorY. ring. }
 destruct F as [u E].
 set (y:=125+320*Z.of_N (lK ka)+1021*205*87*u+1021*205*10*f*p4 ka).
 assert (A:15*y=smallA m j+p4 ka*smallB m j).
 { unfold smallA,smallB. fold f. unfold y. rewrite E. ring_simplify. lia. }
 destruct (room_a m j J) as (L & B & D & H).
 pose proof (quad_pos ka).
 assert (P:4*childN ka+7<=y).
 { unfold childN. replace ((p4 ka-1)/3) with (Z.of_N (lK ka))
    by (apply (Z.div_unique _ _ _ 0);lia). nia. }
 exists (Z.to_N y). rewrite Z2N.id by nia. rewrite (quad_plus ka). repeat split;nia.
Qed.
Lemma early_a m j : exists z,smallA m j=275+p4 m*z.
Proof.
 exists (1021*1025*87*(1479*1021^Z.of_nat (j-2))*p4 (m+5)).
 unfold smallA,factorY. replace (2*m+5)%nat with (m+(m+5))%nat by lia.
 rewrite (quad_plus m). ring.
Qed.

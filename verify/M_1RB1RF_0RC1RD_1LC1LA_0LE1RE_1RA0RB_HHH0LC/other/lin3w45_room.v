From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e222_guard lin3e222_pair lin3e221_blocks lin3e221_full lin3e92_crossz lin3e92_inv lin3e35_wok lin3e35_kap lin3e38_lvk lin3e37_lean lin3e9_inv lin3e9_unit lin3e11_inv lin3e707_token lin3f14_gap.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem produced_room ka i t :
 (3<=ka)%nat -> mergeOK ka (i+2) (S t) -> enables ka (i+4) (S t) ->
 let g:=Z.of_nat (produced ka i t) in let A:=4^Z.of_nat (PK ka) in
 4100<=g /\ 256*A*A+18*Z.of_nat (PK ka)+44<=g.
Proof.
 intros K ((V & C) & Vh & _) (U & D). cbv zeta.
 pose proof (computed_gap ka i t K (conj V C) (conj U D)) as W. unfold cycleGap in W.
 change (valOK ka (i+2) (S (2+t))) in V.
 destruct (remT_range ka K (i+2) (S (2+t)) (Nat.le_trans 2 (2+t) (S (2+t)) ltac:(lia) ltac:(lia))
   ltac:(unfold expOK,valOK in *;lia) C) as (A1 & A2).
 destruct (remT_range ka K (i+4) (2+S t) ltac:(lia)
   ltac:(unfold expOK,valOK in *;lia) D) as (B1 & B2).
 change (2+S t)%nat with (S (2+t)) in *.
 pose proof (remT_resH ka K (i+2) (S (2+t)) ltac:(lia) Vh) as Rs.
 pose proof (clK_m4 ka K) as Cm.
 assert (X1:remT ka (i+2) (S (2+t)) mod 4=1).
 { pose proof (Z.div_mod (remT ka (i+2) (S (2+t))) (mZ (hK ka)) ltac:(pose proof (mZ_pos (hK ka));lia)) as Dm.
   rewrite Rs in Dm. unfold mZ in Dm. rewrite Nat2Z.inj_succ,Z.pow_succ_r,<-Z.mul_assoc in Dm by lia.
   clear - Cm Dm. lia. }
 destruct (gap_constant ka K) as ((G1 & G2) & G3).
 pose proof (AP_top (PK ka) ltac:(unfold PK;lia)) as T.
 rewrite Nat2Z.inj_succ,Z.pow_succ_r in T,A2,B2 by lia.
 pose proof (p4_lin (PK ka) ltac:(pose proof (proj1 (large_scale ka K));unfold PK;lia)) as Lin.
 rewrite W.
 set (x:=remT ka (i+2) (S (2+t))) in *. set (y:=remT ka (i+4) (S (2+t))) in *.
 set (c:=OGK ka-4-KKv ka-UKKv ka) in *.
 replace ((AvK ka+1)*x+OGK ka-4-KKv ka+4*y-UKKv ka) with (128*(4^Z.of_nat (PK ka)*x)+x+4*y+c) by (unfold c;ring).
 unfold RloN in *.
 set (A:=4^Z.of_nat (PK ka)) in *. set (P:=Z.of_nat (PK ka)) in *.
 assert (P0:5<=P) by (pose proof (proj1 (large_scale ka K));unfold P,PK;lia).
 clearbody A P x y c. clear W Rs Cm V C U D Vh.
 assert (A0:500<=A) by lia.
 assert (X0:1<=x) by (clear -X1 A1;lia).
 assert (Ax:A<=A*x) by (clear - A0 X0;nia).
 assert (PA:100*P<=A) by (clear - A0 P0 Lin;nia).
 assert (AB:100*A<=A*A) by (clear - A0;nia).
 assert (Y0:0<=y) by (clear -B1;lia).
 assert (Xn:0<=x) by lia.
 replace (256*A*A) with (256*(A*A)) by ring.
 set (AA:=A*A) in *. set (Axv:=A*x) in *. clearbody AA Axv. lia.
Qed.

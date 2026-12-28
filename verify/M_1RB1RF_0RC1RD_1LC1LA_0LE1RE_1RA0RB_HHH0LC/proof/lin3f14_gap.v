From L3 Require Import d0_to_e18_cycle d25_to_s5_absorb e0_to_e0_fastphi e121_to_e202_path e210_to_e690_price e221_to_e308_gate e331_to_e709_stage
 e33_to_e509_amount e35_to_e702_origin e37_to_e127_toti e39_to_w48_pow e83_to_e105_model e89_to_e493_accept e89_to_e701_range e9_to_e16_pi.
From L3 Require lin3b1_jump.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require lin3e35_kap lin3e9_inv lin3e93_sweep.
Import lin3e722_gap lin3e222_guard lin3e222_pair lin3e221_blocks lin3e221_full lin3e92_crossz lin3e92_inv lin3e35_wok lin3e35_kap lin3e38_sz
 lin3e38_lvk lin3e42_fast lin3e35_cst lin3e37_lean lin3e9_inv lin3e9_unit lin3e11_inv lin3e707_token lin3e93_sweep.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma scale_four ka : (3<=ka)%nat -> (PK ka mod 4=0)%nat.
Proof.
 intro K. pose proof (lK_4 ka ltac:(lia)) as E.
 assert (O:(lK ka mod 2=1)%N).
 { assert (U:(4^N.of_nat ka=4*4^N.of_nat (ka-1))%N).
   { rewrite <-N.pow_succ_r'. f_equal. lia. }
   lia. }
 clear E. unfold PK,P0K. set (z:=lK ka) in *. clearbody z.
 replace z with (2*(z/2)+1)%N by (pose proof (N.div_mod z 2);lia).
 set (y:=(z/2)%N). replace (N.to_nat (23*(2*y+1)+4)) with (46*N.to_nat y+27)%nat by lia.
 replace (2*(46*N.to_nat y+27)+2)%nat with ((23*N.to_nat y+14)*4)%nat by lia.
 apply Nat.Div0.mod_mul.
Qed.
Local Opaque Z.of_nat Z.to_nat N.to_nat N.of_nat Z.of_N lin3b1_jump.LpN lin3e93_sweep.p4 lin3e35_kap.P0K.
Lemma gap_sharp ka : (3<=ka)%nat ->
 let A:=4^Z.of_nat (PK ka) in let P:=Z.of_nat (PK ka) in
 4096*(A*A)<=15*(OGK ka-4-KKv ka-UKKv ka)<=4096*(A*A)+20000*(P*A).
Proof.
 intros K. cbv zeta.
 assert (R:RegA (PK ka)) by exact (regA_PL ka 0 K).
 pose proof (proj1 R) as U.
 pose proof (og_digit _ R (scale_four ka K)) as D.
 rewrite <-(OGf_eq _ R) in *.
 rewrite (UoP_K ka K),(KdP_K ka K),(KR_R _ U) in *. unfold OGf,PEf,KRf,Cwf,cKf,Lz in *.
 pose proof (L_A _ U) as L. pose proof (A_big _ U) as B.
 assert (P1:(5<=PK ka)%nat) by (pose proof (proj1 (large_scale ka K));unfold PK;lia).
 pose proof (p4_lin (PK ka) P1) as Lin.
 assert (E1:4*4^Z.of_nat (2*S (PK ka)-3)=4^Z.of_nat (PK ka)*4^Z.of_nat (PK ka)).
 { rewrite <-Z.pow_add_r by (clear;lia). change 4 with (4^1) at 1.
   rewrite <-Z.pow_add_r by (clear - B P1;lia). f_equal. lia. }
 assert (E2:16^Z.of_nat (S (PK ka))=16*(4^Z.of_nat (PK ka)*4^Z.of_nat (PK ka))).
 { change 16 with (4^2) at 1. rewrite <-Z.pow_mul_r,<-Z.pow_add_r by (clear - P1;lia).
   change 16 with (4^2). rewrite <-Z.pow_add_r by (clear - B P1;lia). f_equal. clear;lia. }
 assert (E3:4^Z.of_nat (S (PK ka))=4*4^Z.of_nat (PK ka)) by (rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia;reflexivity).
 rewrite E2,E3 in *.
 replace (Z.of_nat (2*S (PK ka)+2)) with (2*Z.of_nat (PK ka)+4) in * by lia.
 set (Q:=4^Z.of_nat (2*S (PK ka)-3)) in *.
 set (A:=4^Z.of_nat (PK ka)) in *. set (P:=Z.of_nat (PK ka)) in *.
 set (L0:=Z.of_N (lin3b1_jump.LpN (PK ka))) in *.
 assert (P0:5<=P) by (unfold P;clear - P1;lia).
 clearbody Q A P L0. clear R U P1.
 match type of D with (?e mod 4=2)=>set (ee:=e) in * end.
 clear D. unfold ee. clear ee.
 assert (PA5:5*A<=P*A) by (apply Z.mul_le_mono_nonneg_r;lia).
 assert (AL:A*L0*3=4*(A*A)-A) by nia.
 assert (X:A*(24*L0-9*P-4+(-12*L0-3*P-16))=12*(A*L0)-12*(P*A)-20*A) by ring.
 rewrite X.
 set (AA:=A*A) in *. set (PAv:=P*A) in *. set (AL0:=A*L0) in *.
 clearbody AA PAv AL0.
 pose proof (Z.div_mod (8*(16*AA)-30*(4*A)-8) 15 ltac:(lia)) as Dv.
 pose proof (Z.mod_pos_bound (8*(16*AA)-30*(4*A)-8) 15 ltac:(lia)) as Mb.
 set (c:=(8*(16*AA)-30*(4*A)-8)/15) in *.
 set (m:=(8*(16*AA)-30*(4*A)-8) mod 15) in *. clearbody c m.
 clear - AL B Dv E1 E3 L Lin Mb P0 PA5 X;lia.
Qed.
Lemma gap_constant ka : (3<=ka)%nat ->
 let A:=4^Z.of_nat (PK ka) in let P:=Z.of_nat (PK ka) in
 256*(A*A)<=OGK ka-4-KKv ka-UKKv ka<=274*(A*A)+400*(P*A) /\
 (OGK ka-4-KKv ka-UKKv ka) mod 4=2.
Proof.
 intro K. pose proof (gap_sharp ka K) as G. cbv zeta in G |- *. assert (R:RegA (PK ka)) by exact (regA_PL ka 0 K). split.
 - pose proof (proj1 (proj1 R)) as P0. pose proof (Z.pow_gt_lin_r 4 (Z.of_nat (PK ka)-10) ltac:(lia) ltac:(lia)) as L.
   assert (E:4^Z.of_nat (PK ka)=1048576*4^(Z.of_nat (PK ka)-10)) by (change 1048576 with (4^10);rewrite <-Z.pow_add_r by lia;f_equal;lia).
   assert (W:(1000*Z.of_nat (PK ka))*4^Z.of_nat (PK ka)<=4^Z.of_nat (PK ka)*4^Z.of_nat (PK ka)) by (apply Z.mul_le_mono_nonneg_r;lia). clear - G W. lia.
 - pose proof (og_digit _ R (scale_four ka K)) as D. rewrite (UoP_K ka K),(KdP_K ka K),(KR_R _ (proj1 R)) in *. unfold KRf in *. pose proof (scale_four ka K). clear G. lia.
Qed.
Local Transparent Z.of_nat Z.to_nat N.to_nat N.of_nat Z.of_N lin3b1_jump.LpN lin3e93_sweep.p4 lin3e35_kap.P0K.
Local Opaque Z.of_nat Z.to_nat N.to_nat N.of_nat Z.of_N lin3b1_jump.LpN lin3e93_sweep.p4 lin3e35_kap.P0K.
Theorem cycle_band ka i t :
 (3<=ka)%nat -> mergeOK ka (i+2) (S t) -> enables ka (i+4) (S t) ->
 let g:=Z.of_nat (produced ka i t) in let A:=p4 (PK ka) in
 256*(A*A)<=g<=2048*(A*A) /\ g mod 4=3.
Proof.
 intros K ((V & C) & Vh & _) (U & D). cbv zeta.
 pose proof (computed_gap ka i t K (conj V C) (conj U D)) as W. unfold cycleGap in W.
 change (valOK ka (i+2) (S (2+t))) in V.
 destruct (remT_range ka K (i+2) (S (2+t)) (Nat.le_trans 2 (2+t) (S (2+t)) ltac:(lia) ltac:(lia))
   ltac:(unfold expOK,valOK in *;lia) C) as (A1 & A2).
 destruct (remT_range ka K (i+4) (2+S t) ltac:(clear - A2;lia)
   ltac:(unfold expOK,valOK in *;(clear - A2 V;lia)) D) as (B1 & B2).
 change (2+S t)%nat with (S (2+t)) in *.
 pose proof (remT_resH ka K (i+2) (S (2+t)) ltac:(lia) Vh) as Rs.
 pose proof (clK_m4 ka K) as Cm.
 assert (X1:remT ka (i+2) (S (2+t)) mod 4=1).
 { pose proof (Z.div_mod (remT ka (i+2) (S (2+t))) (mZ (hK ka)) ltac:(pose proof (mZ_pos (hK ka));lia)) as Dm.
   rewrite Rs in Dm. unfold mZ in Dm. rewrite Nat2Z.inj_succ,Z.pow_succ_r,<-Z.mul_assoc in Dm by (clear - A2 B2;lia).
   clear - Cm Dm. clear - Cm Dm;lia. }
 destruct (gap_constant ka K) as ((G1 & G2) & G3).
 pose proof (AP_top (PK ka) ltac:(unfold PK;(clear - A1 A2 B2 Cm Rs;lia))) as T.
 rewrite Nat2Z.inj_succ,Z.pow_succ_r in T,A2,B2 by (clear - A2 B2;lia).
 pose proof (p4_lin (PK ka) ltac:(pose proof (proj1 (large_scale ka K));unfold PK;(clear - A2 B2 H;lia))) as Lin.
 rewrite W. rewrite p4_eq.
 set (x:=remT ka (i+2) (S (2+t))) in *. set (y:=remT ka (i+4) (S (2+t))) in *.
 set (c:=OGK ka-4-KKv ka-UKKv ka) in *.
 replace ((AvK ka+1)*x+OGK ka-4-KKv ka+4*y-UKKv ka) with (128*(4^Z.of_nat (PK ka)*x)+x+4*y+c) by (unfold c;ring).
 unfold RloN in *.
 set (A:=4^Z.of_nat (PK ka)) in *. set (P:=Z.of_nat (PK ka)) in *.
 assert (P0:5<=P) by (pose proof (proj1 (large_scale ka K));unfold P,PK;clear - H;lia).
 clearbody A P x y c. clear W Rs Cm V C U D Vh.
 split;[|clear - X1 G3;lia].
 assert (A0:500<=A) by lia.
 assert (Ax:109*A<=A*x<=A*(8*A)) by (clear - A0 A1 A2 T;nia).
 assert (PA2:100*(P*A)<=A*A) by (clear - A0 P0 Lin;nia).
 set (AA:=A*A) in *. set (PAv:=P*A) in *. set (Axv:=A*x) in *.
 replace (A*(8*A)) with (8*AA) in Ax by (unfold AA;ring).
 clearbody AA PAv Axv. lia.
Qed.
Local Transparent Z.of_nat Z.to_nat N.to_nat N.of_nat Z.of_N lin3b1_jump.LpN lin3e93_sweep.p4 lin3e35_kap.P0K.

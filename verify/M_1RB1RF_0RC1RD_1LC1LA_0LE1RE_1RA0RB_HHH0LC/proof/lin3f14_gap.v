From L3 Require Import d0_to_e18_cycle d25_to_s5_absorb e0_to_e0_fastphi e121_to_e202_path e15_to_e17_bval e210_to_e690_price e221_to_e308_gate e331_to_e709_stage
 e33_to_e509_amount e35_to_e702_origin e37_to_e127_toti e39_to_w48_pow e83_to_e105_model e89_to_e493_accept e89_to_e701_range e9_to_e16_pi.
From L3 Require lin3b1_jump.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require lin3e35_kap lin3e9_inv lin3e93_sweep.
Import lin3e722_gap lin3e222_guard lin3e222_pair lin3e221_blocks lin3e221_full lin3e92_crossz lin3e92_inv lin3e35_wok lin3e35_kap lin3e38_sz
 lin3e38_lvk lin3e42_fast lin3e35_cst lin3e37_lean lin3e9_inv lin3e9_unit lin3e11_inv lin3e707_token lin3e93_sweep lin3e17_law.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma scale_four ka : (3<=ka)%nat -> (PK ka mod 4=0)%nat.
Proof.
 intro K. apply Nat2Z.inj. rewrite Nat2Z.inj_mod. exact (P_four ka K).
Qed.
Local Opaque Z.of_nat Z.to_nat N.to_nat N.of_nat Z.of_N lin3b1_jump.LpN lin3e93_sweep.p4 lin3e35_kap.P0K.
Lemma c0_form ka : (3<=ka)%nat -> let X:=4^Z.of_nat (PK ka) in let P:=Z.of_nat (PK ka) in
 15*(OGK ka-4-KKv ka-UKKv ka)=4096*(X*X)+5760*(P*X)+7200*X+225*P+374.
Proof.
 intros K X P. pose proof (regP ka K) as R.
 pose proof (OG_exact _ R) as O. cbv zeta in O.
 pose proof (L_A _ R). pose proof (UK_K ka K). pose proof (KR_K ka K).
 unfold X,P. lia.
Qed.
Lemma enabled_rem k i t :
 (3<=k)%nat -> enables k i t ->
 let x:=remT k i (2+t) in 0<=x<=8*4^Z.of_nat (PK k).
Proof.
 intros K (V & C) x.
 destruct (remT_range k K i (2+t) ltac:(lia) ltac:(unfold expOK,valOK in *;lia) C) as (A1 & A2).
 fold x in A1,A2.
 pose proof (AP_top (PK k) ltac:(unfold PK;lia)) as T.
 rewrite Nat2Z.inj_succ,Z.pow_succ_r in T,A2 by lia. lia.
Qed.
(* A single bound supplies the exact low digit, the budget for the
   short merge and the size needed to cross the fourth pair. *)
Theorem cycle_band ka i t :
 (3<=ka)%nat -> mergeOK ka (i+2) (S t) -> enables ka (i+4) (S t) ->
 let g:=Z.of_nat (produced ka i t) in let A:=4^Z.of_nat (PK ka) in
 4096*(A*A)<=15*g /\ g<=2048*(A*A) /\ g mod 4=3.
Proof.
 intros K M N g A.
 pose proof (lin3e224_balance.merge_exp _ _ _ M) as E.
 pose proof (cycle_exact ka i t K ltac:(unfold expOK in *;lia)) as W. unfold cycleGap in W.
 pose proof (lin3e492_rem.rem_four ka (i+2) (2+S t) K ltac:(lia) E) as R.
 destruct (enabled_rem _ _ _ K (proj1 M)) as (X & U).
 destruct (enabled_rem _ _ _ K N) as (Y & V).
 change (2+S t)%nat with (S (2+t)) in *.
 pose proof (c0_form ka K) as C. cbv zeta in C.
 pose proof (p4_lin (PK ka) ltac:(pose proof (proj1 (large_scale ka K));unfold PK;lia)) as B.
 pose proof (P_four ka K) as D.
 set (x:=remT ka (i+2) (S (2+t))) in *. set (y:=remT ka (i+4) (S (2+t))) in *.
 set (c:=OGK ka-4-KKv ka-UKKv ka) in *.
 fold A in U,V,W,C,B. fold g in W. set (P:=Z.of_nat (PK ka)) in *.
 assert (W':g=128*(A*x)+x+4*y+c) by (rewrite W;unfold c;ring).
 assert (P0:5<=P) by (pose proof (proj1 (large_scale ka K));unfold P,PK;lia).
 clear - X U Y V R C B D W' P0. clearbody g A P x y c.
 assert (AX:0<=A*x<=8*(A*A)) by (clear - X U;nia).
 assert (AP:A<=100*(P*A)<=A*A) by (clear - B P0;nia).
 split;[lia|]. split;[lia|clear - C R D W';lia].
Qed.
Local Transparent Z.of_nat Z.to_nat N.to_nat N.of_nat Z.of_N lin3b1_jump.LpN lin3e93_sweep.p4 lin3e35_kap.P0K.

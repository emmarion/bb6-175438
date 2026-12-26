(* lin3xi3_rest: the text of lin3xg3_rest with the upper constant 4450 (was 4450): 4212 a <= 24000 Y <= 4450 a gives rest in 70 .. 127 X^2, the band of the KE collision above its head switch at 64 X^2; line_cell from the meter of the LINE *)
From L3 Require lin3xg3_wake lin3xi3_room lin3b1_jump lin3e123_tg lin3e134_tok lin3e17_law lin3e19_can lin3e221_loop lin3e222_guard lin3e222_pair lin3e224_class lin3e308_factor lin3e308_gate lin3e35_cst lin3e35_kap lin3e368_origin lin3e37_lean lin3e38_lvk lin3e38_sz lin3e39_sz lin3e42_fast lin3e525_relay lin3e699_bound lin3e699_guard lin3e699_pin lin3e699_space lin3e701_range lin3e707_token lin3e722_gap lin3e772_index lin3e774_residue lin3e775_bill lin3e775_seed lin3e775_walk lin3e787_stop lin3e83_law lin3e92_crossz lin3e92_inv lin3e93_sweep lin3e9_unit lin3f14_gap lin3v04_band lin3v08_short lin3w58_band lin3w58_tight lin3w59_price lin3w59_word lin3w58_rest lin3w60_band lin3w59_read lin3w59_bridge lin3e221_full lin3e221_blocks lin3xg3_tail lin3xg3_wake lin3e308_test lin3h05_origin lin3e227_relay lin3h92_meter lin3w08_flag lin3v20_tail4.
From L3 Require Import lin3e17_law.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b1_jump lin3e9_unit lin3e19_can.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque KR lin3e570_row.rowIn.
From L3 Require Import lin3e774_residue lin3e775_seed lin3e772_index lin3e38_sz lin3e35_kap lin3e92_inv lin3e701_range lin3e775_bill lin3e775_walk lin3e37_lean lin3e17_law lin3e35_cst lin3e83_law lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Notation scale := lin3e774_residue.scale.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e35_kap lin3e38_sz lin3e38_lvk lin3e35_cst lin3e37_lean lin3e9_unit lin3e707_token lin3e722_gap lin3f14_gap lin3e222_guard lin3e222_pair lin3e92_inv lin3e92_crossz lin3e42_fast lin3e308_gate lin3e701_range lin3e93_sweep.
Local Open Scope Z_scope.
Lemma num_core a b2 b3 b4 q1 q2 q3 u z D x y Y :
 1048576<=a -> 0<=u -> u<=a -> 0<=z -> 4*z<=Y -> Y<=a -> b3*1048576<=b4 -> b2*1048576<=b3 -> a*1048576<=b2 -> 0<=q1 -> 0<=q2 ->
 4212*b4<=24000*q3 -> 24000*q3<=4450*b4 -> 24000*q2<=4450*b3 -> 24000*q1<=4450*b2 ->
 3*D=7680*q3+384*q2-16*q1-96*a-256*u-4*z-60 ->
 0<=x -> 261376*(12*x)<=7680*q3+384*q2 -> 0<=y -> 1021*(12*y)<=7680*q3+384*q2 ->
 6739*b4<=15*D /\ 60*D<=28481*b4 /\ 600*x<=b4 /\ y<=16*b4.
Proof.
 intros Ha U0 U1 Z0 Zb Yb Q1 Q2 Q3 N1 N2 H1 H2 H3 H4 HD X0 X1 Y0 Y1.
 assert (J1:80*q1<=16*b2) by (clear -H4 Q3 Ha;lia).
 assert (J2:480*a+1280*u+20*z+300<=2000*a) by (clear -Ha U1 Zb Yb;lia).
 assert (J3:16*b2+2000*a<=b3) by (clear -Ha Q2 Q3;lia).
 assert (J4:1000000*b3<=b4) by (clear -Ha Q1 Q2 Q3;lia).
 assert (B3:0<=b3) by (clear -Ha Q2 Q3;lia).
 assert (E1:15*D=38400*q3+1920*q2-(80*q1+(480*a+1280*u+20*z+300))) by (clear -HD;lia).
 assert (H:0<=80*q1+(480*a+1280*u+20*z+300)) by (clear -Ha U0 Z0 N1;lia).
 clear HD Q1 Q2 Q3 H4 U0 U1 Z0 Zb Yb.
 assert (J5:384*q2<=75*b3) by (clear -H3 B3;lia). clear H3.
 assert (J6:7680*q3<=1482*b4) by (clear -H2 J4 B3;lia).
 split;[|split;[|split]].
 - clear -E1 J1 J2 J3 J4 B3 N2 H1. lia.
 - clear -E1 J5 H2 J4 B3 H. lia.
 - clear -X1 J5 J6 J4 B3. lia.
 - clear -Y1 J5 J6 J4 B3. lia.
Qed.
Section Num.
Variables a Y A P x y D c u z : Z.
Hypothesis Ha : 1048576<=a.
Hypothesis HA : A=16*(a*a*a*a).
Hypothesis HP : 0<=P /\ 1000000*P<=A.
Hypothesis HY : 4212*a<=24000*Y<=4450*a.
Hypothesis Hu : 0<=u<=a.
Hypothesis Hz : 0<=z /\ Y=5*z+2.
Hypothesis HD : 3*D=7680*(a*a*a*Y)+384*(a*a*Y)-16*(a*Y)-96*a-256*u-4*z-60.
Hypothesis Hx : 0<=x /\ 261376*(12*x)<=7680*(a*a*a*Y)+384*(a*a*Y).
Hypothesis Hy : 0<=y /\ 1021*(12*y)<=7680*(a*a*a*Y)+384*(a*a*Y).
Hypothesis Hc : 4096*(A*A)<=15*c<=4096*(A*A)+20000*(P*A).
Lemma num_D : 6739*(a*a*a*a)<=15*D /\ 60*D<=28481*(a*a*a*a) /\ 600*x<=a*a*a*a /\ y<=A.
Proof.
 assert (P2:0<=a*a) by (apply Z.mul_nonneg_nonneg;lia). assert (P3:0<=a*a*a) by (apply Z.mul_nonneg_nonneg;lia).
 assert (H1:a*a*a*(4212*a)<=a*a*a*(24000*Y)) by (apply Z.mul_le_mono_nonneg_l;lia).
 assert (H2:a*a*a*(24000*Y)<=a*a*a*(4450*a)) by (apply Z.mul_le_mono_nonneg_l;lia).
 assert (H3:a*a*(24000*Y)<=a*a*(4450*a)) by (apply Z.mul_le_mono_nonneg_l;lia).
 assert (H4:a*(24000*Y)<=a*(4450*a)) by (apply Z.mul_le_mono_nonneg_l;lia).
 assert (H5:0<=a*a*Y) by (apply Z.mul_nonneg_nonneg;lia).
 assert (H5':0<=a*Y) by (apply Z.mul_nonneg_nonneg;lia).
 assert (Q1:a*a*a*1048576<=a*a*a*a) by (apply Z.mul_le_mono_nonneg_l;lia).
 assert (Q2:a*a*1048576<=a*a*a) by (apply Z.mul_le_mono_nonneg_l;lia).
 assert (Q3:a*1048576<=a*a) by (apply Z.mul_le_mono_nonneg_l;lia).
 replace (a*a*a*(4212*a)) with (4212*(a*a*a*a)) in H1 by ring. replace (a*a*a*(24000*Y)) with (24000*(a*a*a*Y)) in H1,H2 by ring.
 replace (a*a*a*(4450*a)) with (4450*(a*a*a*a)) in H2 by ring. replace (a*a*(24000*Y)) with (24000*(a*a*Y)) in H3 by ring.
 replace (a*a*(4450*a)) with (4450*(a*a*a)) in H3 by ring. replace (a*(24000*Y)) with (24000*(a*Y)) in H4 by ring.
 replace (a*(4450*a)) with (4450*(a*a)) in H4 by ring.
 destruct Hx as (X0 & X1). destruct Hy as (Y0 & Y1). destruct Hu as (U0 & U1). destruct Hz as (Z0 & Z1).
 assert (Yb:Y<=a) by lia. assert (a0:0<=a) by lia. assert (YY:0<=Y) by lia. assert (Zb:4*z<=Y) by lia. rewrite HA.
 clear HA Hc HP HY Hx Hy Hu Hz Z1.
 exact (num_core a (a*a) (a*a*a) (a*a*a*a) (a*Y) (a*a*Y) (a*a*a*Y) u z D x y Y Ha U0 U1 Z0 Zb Yb Q1 Q2 Q3 H5' H5 H1 H2 H3 H4 HD X0 X1 Y0 Y1).
Qed.
Lemma num_rest : let sE:=256*(A*A)-480*(A*(24*A-D))-76 in
 forall R,15*R=15*(128*(A*x)+x+4*y+c-4)-(sE+90*P+180) -> 70*(A*A)<=R<=127*(A*A).
Proof.
 intros sE R E. destruct num_D as (D1 & D2 & X1 & Y1). unfold sE in E.
 assert (A0:1048576<=A).
 { assert (P3:1<=a*a*a) by (apply Z.lt_pred_le;apply Z.mul_pos_pos;[apply Z.mul_pos_pos|];lia).
   assert (G:1*a<=a*a*a*a) by (apply Z.mul_le_mono_nonneg_r;lia). clear -HA G Ha. lia. }
 assert (B1:6739*A<=16*(15*D)) by (clear -HA D1 D2 X1;lia).
 assert (B2:16*(60*D)<=28481*A) by (clear -HA D1 D2 X1;lia).
 assert (B3:9600*x<=A) by (clear -HA D1 D2 X1;lia).
 destruct Hx as (X0 & _). destruct Hy as (Y0 & _). destruct HP as (P0 & P1). destruct Hc as (C1 & C2). clear D1 D2 X1 HA HD Hx Hy Hz HY Hu HP Hc.
 assert (M1:A*(6739*A)<=A*(16*(15*D))) by (apply Z.mul_le_mono_nonneg_l;lia).
 assert (M2:A*(16*(60*D))<=A*(28481*A)) by (apply Z.mul_le_mono_nonneg_l;lia).
 assert (M3:A*(9600*x)<=A*A) by (apply Z.mul_le_mono_nonneg_l;lia).
 assert (M4:A*(1000000*P)<=A*A) by (apply Z.mul_le_mono_nonneg_l;lia).
 assert (M5:A*1048576<=A*A) by (apply Z.mul_le_mono_nonneg_l;lia).
 assert (M6:0<=A*x) by (apply Z.mul_nonneg_nonneg;lia).
 assert (M7:0<=P*A) by (apply Z.mul_nonneg_nonneg;lia).
 replace (A*(6739*A)) with (6739*(A*A)) in M1 by ring. replace (A*(16*(15*D))) with (240*(A*D)) in M1 by ring.
 replace (A*(16*(60*D))) with (960*(A*D)) in M2 by ring. replace (A*(28481*A)) with (28481*(A*A)) in M2 by ring.
 replace (A*(9600*x)) with (9600*(A*x)) in M3 by ring. replace (A*(1000000*P)) with (1000000*(P*A)) in M4 by ring.
 replace (A*(24*A-D)) with (24*(A*A)-A*D) in E by ring.
 generalize dependent (A*A). generalize dependent (A*D). generalize dependent (A*x). generalize dependent (P*A). clear -A0 P0 P1 X0 Y0 Y1 B3. intros. split; lia.
Qed.
End Num.
Definition roomY k i t : Prop := let Y:=Yq k (i+6) (2+S (S t)) in 4212*2^pK k<=24000*Y /\ 24000*Y<=4450*2^pK k.
Theorem cell_rest k i t : (3<=k)%nat -> lin3e224_class.largeExp k i t -> lin3e221_full.mergeOK k (i+2) (S t) -> lin3e221_blocks.enables k (i+4) (S t) -> lin3e221_blocks.enables k (i+6) (S (S t)) ->
 roomY k i t -> let P:=PK k in let g:=lin3xg3_tail.restG k i t in
 (g mod 4=3)%nat /\ 70*p4 (2*P)<=Z.of_nat g<=127*p4 (2*P).
Proof.
 intros K LE M2 E4 E6 H. cbv zeta. unfold roomY in H. cbv zeta in H.
 destruct (lin3e308_factor.four_amounts k i t K LE) as (A2 & A4 & A6 & _).
 change (Yq k (i+6) (2+S (S t))) with (amount k (i+6) (S (S t))) in H.
 pose proof (lin3w59_price.produced_res k i t K M2 E4) as PR.
 destruct M2 as ((V & C) & Vh & _). destruct E4 as (V4 & D4). destruct E6 as (V6 & D6).
 pose proof (computed_gap k i t K (conj V C) (conj V4 D4)) as W. unfold cycleGap in W.
 change (valOK k (i+2) (S (2+t))) in V. change (2+S t)%nat with (S (2+t)) in *.
 assert (X2:expOK (i+2) (S (2+t))) by (unfold expOK,valOK in *;lia).
 assert (X4:expOK (i+4) (S (2+t))) by (unfold expOK,valOK in *;lia).
 assert (X6:expOK (i+6) (2+S (S t))) by (unfold expOK,valOK in *;lia).
 destruct (remT_range k K (i+2) (S (2+t)) ltac:(lia) X2 C) as (R2 & _).
 destruct (remT_range k K (i+4) (S (2+t)) ltac:(lia) X4 D4) as (R4 & _).
 destruct (lin3w58_rest.rem_price k (i+2) (S (2+t)) K ltac:(lia) X2) as (Y2 & Q2).
 destruct (lin3w58_rest.rem_price k (i+4) (S (2+t)) K ltac:(lia) X4) as (Y4 & Q4).
 destruct (lin3v04_band.deficit_Y k (i+6) (2+S (S t)) K ltac:(lia) X6) as (z & Z0 & Zn & DE & EA). cbv zeta in DE,Q2,Q4.
 rewrite <-Z0 in DE.
 change (Yq k (i+2) (S (2+t))) with (amount k (i+2) (S t)) in *. change (Yq k (i+4) (S (2+t))) with (amount k (i+4) (S t)) in *.
 change (Yq k (i+6) (2+S (S t))) with (amount k (i+6) (S (S t))) in *.
 rewrite A2 in *. rewrite A4 in *. rewrite A6 in *.
 set (ms:=amount k i t) in *. set (Y:=1021*256*1021*ms) in *.
 pose proof (lin3e134_tok.u_le k K) as Uu. pose proof (lin3e134_tok.p_big k K) as Pb.
 assert (Ha:1048576<=2^pK k) by (change 1048576 with (2^20);apply Z.pow_le_mono_r;lia).
 set (a:=2^pK k) in *.
 assert (HR:lin3e38_sz.RegSz (PK k)) by exact (proj1 (regA_PL k 0 K)).
 assert (HC:lin3e39_sz.ChSz (PK k)) by exact (lin3e39_sz.chP k K).
 set (T:=lin3e775_seed.lowStart (PK k) (remT k (i+6) (2+S (S t)))) in *.
 pose proof (lin3w58_rest.shortE_val (PK k) T HR) as SV.
 pose proof (lin3v08_short.short_cost_form (PK k) T HC) as SF.
 pose proof (lin3w58_rest.gap_sharp k K) as GS. cbv zeta in GS.
 assert (ET:T=24*4^Z.of_nat (PK k)-deficit k (i+6) (2+S (S t))).
 { unfold T,lin3e775_seed.lowStart,lin3e772_index.chargeAt,lin3e774_residue.scale,deficit. lia. }
 unfold lin3e774_residue.scale in SV.
 set (x:=remT k (i+2) (S (2+t))) in *. set (y:=remT k (i+4) (S (2+t))) in *.
 set (c:=OGK k-4-KKv k-UKKv k) in *.
 replace ((AvK k+1)*x+OGK k-4-KKv k+4*y-UKKv k) with (128*(4^Z.of_nat (PK k)*x)+x+4*y+c) in W by (unfold c;ring).
 assert (E2p:p4 (2*PK k)=4^Z.of_nat (PK k)*4^Z.of_nat (PK k)).
 { rewrite p4_eq,<-Z.pow_add_r by lia. f_equal. lia. }
 assert (Pl:1000000*Z.of_nat (PK k)<=4^Z.of_nat (PK k)).
 { pose proof (lin3e123_tg.pow4_grow (PK k) ltac:(unfold PK,pK in *;lia)) as Gw. rewrite p4_eq in Gw.
   assert (F:(Z.of_nat (PK k)+2)*1<=(Z.of_nat (PK k)+2)^4).
   { replace ((Z.of_nat (PK k)+2)^4) with ((Z.of_nat (PK k)+2)*((Z.of_nat (PK k)+2)*(Z.of_nat (PK k)+2)*(Z.of_nat (PK k)+2))) by ring.
     apply Z.mul_le_mono_nonneg_l;[lia|]. apply Z.lt_pred_le. apply Z.mul_pos_pos;[apply Z.mul_pos_pos|];lia. }
   change (2^43) with 8796093022208 in Gw. lia. }
 set (D:=deficit k (i+6) (2+S (S t))) in *.
 set (R:=Z.of_nat (produced k i t)-4-lin3e775_walk.shortCost (PK k) (PK k) T) in *.
 assert (HPl:0<=Z.of_nat (PK k) /\ 1000000*Z.of_nat (PK k)<=4^Z.of_nat (PK k)) by (split;[apply Nat2Z.is_nonneg|exact Pl]).
 assert (HX:0<=x /\ 261376*(12*x)<=7680*(a*a*a*Y)+384*(a*a*Y)).
 { split;[clear -R2;unfold RloN in R2;lia|].
   replace (a*a*a*Y) with (261376*(a*a*a*(1021*ms))) by (unfold Y;ring). replace (a*a*Y) with (261376*(a*a*(1021*ms))) by (unfold Y;ring).
   clear -Q2. revert Q2. generalize (a*a*a*(1021*ms)) (a*a*(1021*ms)). intros. lia. }
 assert (HYy:0<=y /\ 1021*(12*y)<=7680*(a*a*a*Y)+384*(a*a*Y)).
 { split;[clear -R4;unfold RloN in R4;lia|].
   replace (a*a*a*Y) with (1021*(a*a*a*(256*1021*ms))) by (unfold Y;ring). replace (a*a*Y) with (1021*(a*a*(256*1021*ms))) by (unfold Y;ring).
   clear -Q4. revert Q4. generalize (a*a*a*(256*1021*ms)) (a*a*(256*1021*ms)). intros. lia. }
 pose proof (num_rest a Y (4^Z.of_nat (PK k)) (Z.of_nat (PK k)) x y D c (uK k) z Ha EA HPl H Uu
   (conj Zn Z0) DE HX HYy GS) as NR.
 cbv zeta in NR. assert (ER:15*R=15*(128*(4^Z.of_nat (PK k)*x)+x+4*y+c-4)-(256*(4^Z.of_nat (PK k)*4^Z.of_nat (PK k))-480*(4^Z.of_nat (PK k)*(24*4^Z.of_nat (PK k)-D))-76+90*Z.of_nat (PK k)+180)).
 { unfold R. rewrite SF,W. rewrite <-ET. clear -SV. revert SV.
   generalize (lin3e775_walk.shortE (PK k) (PK k) T). generalize (4^Z.of_nat (PK k)*T). generalize (4^Z.of_nat (PK k)*x).
   generalize (4^Z.of_nat (PK k)*4^Z.of_nat (PK k)). generalize (Z.of_nat (PK k)). clear. intros. lia. }
 specialize (NR R ER). clear ER.
 rewrite <-E2p in NR.
 assert (Rn:0<=R) by (pose proof (p4_pos (2*PK k)) as Pq;clear -NR Pq;lia).
 change (lin3xg3_tail.restG k i t) with (Z.to_nat R). rewrite Z2Nat.id by exact Rn. split;[|exact NR].
 assert (Tn:T<0).
 { destruct (num_D a Y (4^Z.of_nat (PK k)) x y D (uK k) z Ha EA H Uu (conj Zn Z0) DE HX HYy) as (D1 & _).
   rewrite ET,EA. assert (F4:0<a*a*a*a) by (clear -Ha;repeat apply Z.mul_pos_pos;lia). clear -D1 F4. lia. }
 destruct (lin3v08_short.short_even_pos (PK k) T HR Tn) as (_ & S4).
 pose proof (lin3f14_gap.scale_four k K) as P4.
 apply Nat2Z.inj. rewrite Nat2Z.inj_mod,Z2Nat.id by exact Rn. unfold R. rewrite SF.
 clear -PR S4 P4. pose proof (Nat.div_mod_eq (PK k) 4) as DP. rewrite P4 in DP.
 set (e:=lin3e775_walk.shortE (PK k) (PK k) T) in *. set (w:=Z.of_nat (produced k i t)) in *. clearbody e w. change (Z.of_nat 4) with 4. change (Z.of_nat 3) with 3.
 lia.
Qed.
(* THE CELL OF THE LINE from the meter y = measuredL k QL: R = 2^pK/(266864896 y) between 24000/4450 and 24000/4212 *)
Lemma cell_arith a y : 0<a -> 0<y -> 4212*a<=24000*(266864896*y) -> 24000*(266864896*y)<=4450*a ->
 160*y<a /\ 160*(1021*y)<a /\ 5*(256*1021*y)<a /\ 5*(266864896*y)<a /\ ~160*(266864896*y)<a /\ 421*a<2399*(266864896*y) /\ 2401*(266864896*y)<=472*a.
Proof. intros. repeat split;lia. Qed.
Definition roomLine n : Prop := let k:=lin3e221_loop.level n in let Q:=lin3h92_meter.lastTurnL k in
 lin3xi3_room.roomE k (lin3xg3_tail.restG k (lin3e227_relay.nextEight (lin3h05_origin.indexO true Q+8)) (lin3e227_relay.twoExtra (S (S (lin3h05_origin.countO true Q))))).
Theorem line_cell n : let k:=lin3e221_loop.level n in let Q:=lin3h92_meter.lastTurnL k in let y:=lin3h92_meter.measuredL k Q in
 (7<=k)%nat -> (lin3h05_origin.first_dateO true k<=Q)%nat -> 0<y -> 4212*2^pK k<=24000*(266864896*y) -> 24000*(266864896*y)<=4450*2^pK k ->
 lin3xg3_wake.switchCell n /\ roomLine n.
Proof.
 intros k Q y K FD Y A B. unfold lin3xg3_wake.switchCell,roomLine,lin3xi3_room.roomE. cbv zeta. fold k. fold Q.
 pose proof (lin3v20_tail4.large_line true n Q FD) as Lg. fold k in Lg.
 set (i:=lin3e227_relay.nextEight (lin3h05_origin.indexO true Q+8)) in *. set (t:=lin3e227_relay.twoExtra (S (S (lin3h05_origin.countO true Q)))) in *.
 assert (Ei:i=(17+8*(Q+2))%nat) by (unfold i,lin3e227_relay.nextEight,lin3h05_origin.indexO;cbn [lin3e368_origin.origin];clear;lia).
 assert (Et:t=(2+2*(Q+2))%nat) by (unfold t,lin3e227_relay.twoExtra,lin3h05_origin.countO;cbn [lin3e368_origin.origin];clear;lia).
 pose proof (lin3e308_test.four_valid _ _ _ Lg) as Vd. assert (K3:(3<=k)%nat) by (clear - K;lia).
 destruct (lin3e308_factor.four_amounts k i t K3 Lg) as (B1 & C1 & D1 & _).
 assert (U:amount k i t=y) by (rewrite Ei,Et;exact (lin3h92_meter.meter_formulaL k (Q+2))).
 rewrite U in B1,C1,D1. replace (1021*256*1021*y) with (266864896*y) in D1 by (clear;ring).
 assert (P0:0<2^pK k) by (apply Z.pow_pos_nonneg;[clear;lia|unfold pK;clear;lia]).
 destruct (cell_arith _ _ P0 Y A B) as (N1 & N2 & N3 & N4 & N5 & N6 & N7).
 assert (M1:lin3e221_full.mergeOK k i t) by (apply merge_amount;[exact K3|apply Vd;clear;lia|rewrite U;exact N1]).
 assert (M2:lin3e221_full.mergeOK k (i+2) (S t)) by (apply merge_amount;[exact K3|apply Vd;clear;lia|rewrite B1;exact N2]).
 assert (E4:lin3e221_blocks.enables k (i+4) (S t)) by (apply lin3e787_stop.crossing_amount;[exact K3|apply Vd;clear;lia|rewrite C1;clear - N3;lia]).
 assert (E6:lin3e221_blocks.enables k (i+6) (S (S t))) by (apply lin3e787_stop.crossing_amount;[exact K3|apply Vd;clear;lia|rewrite D1;exact N4]).
 assert (V6:valOKh k (i+6) (2+S (S t))) by (apply Vd;clear;lia).
 assert (NP:~lin3e221_full.mergeOK k (i+6) (S (S t))) by (intro M;apply (proj1 (merge_amount k (i+6) (S (S t)) K3 V6)) in M;rewrite D1 in M;exact (N5 M)).
 split.
 - split;[exact (conj M1 (conj M2 (conj E4 (conj E6 NP))))|].
   pose proof (valOKh_exp k K3 _ _ V6) as Ex.
   destruct (lin3v04_band.deficit_Y k (i+6) (2+S (S t)) K3 ltac:(clear;lia) Ex) as (z & Z0 & Uz & H3 & ->).
   change (Yq k (i+6) (2+S (S t))) with (amount k (i+6) (S (S t))) in Z0. rewrite D1 in Z0. rewrite Z0 in N6,N7. split.
   + exact (lin3w60_band.edge_sw_lo _ _ z _ (proj1 (lin3e134_tok.A_big k K3)) (lin3e134_tok.u_le k K3) Uz H3 N6).
   + exact (lin3w60_band.edge_sw_hi _ _ z _ (proj1 (lin3e134_tok.A_big k K3)) (lin3e134_tok.u_le k K3) Uz H3 N7).
 - assert (RY:roomY k i t).
   { unfold roomY. cbv zeta. change (Yq k (i+6) (2+S (S t))) with (amount k (i+6) (S (S t))). rewrite D1. exact (conj A B). }
   destruct (cell_rest k i t K3 Lg M2 E4 E6 RY) as (R1 & R2). split;[exact R1|].
   assert (Pp:0<p4 (2*PK k)) by (rewrite p4_eq;apply Z.pow_pos_nonneg;clear;lia).
   assert (E:p4 (2*PK k)=4^Z.of_nat (PK k)*4^Z.of_nat (PK k)) by (rewrite p4_eq,<-Z.pow_add_r by (clear;lia);f_equal;clear;lia).
   cbv zeta in R2. rewrite E in R2,Pp. right. clear - R2 Pp. lia.
Qed.

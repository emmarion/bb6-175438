From L3 Require lin3b1_jump lin3e123_tg lin3e134_tok lin3e17_law lin3e19_can lin3e221_loop lin3e222_guard lin3e222_pair lin3e224_class lin3e308_factor lin3e308_gate lin3e35_cst lin3e35_kap lin3e368_origin lin3e37_lean lin3e38_lvk lin3e38_sz lin3e39_sz lin3e42_fast lin3e525_relay lin3e699_bound lin3e699_guard lin3e699_pin lin3e699_space lin3e701_range lin3e707_token lin3e722_gap lin3e772_index lin3e774_residue lin3e775_bill lin3e775_seed lin3e775_walk lin3e787_stop lin3e83_law lin3e92_crossz lin3e92_inv lin3e93_sweep lin3e9_unit lin3f14_gap lin3v04_band lin3v08_short lin3w58_band lin3w58_tight lin3w59_price lin3w59_word.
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
Lemma shortE_val n T : lin3e38_sz.RegSz n -> 15*lin3e775_walk.shortE n n T=256*(scale n*scale n)-480*(scale n*T)-76.
Proof.
 intro HR. unfold lin3e775_walk.shortE,evenValue,afterValue. change (hdd true) with O.
 pose proof (cK_closed n) as EcK. pose proof (lin3e38_sz.L_A n HR) as EL.
 fold (scale n) in EL.
 assert (E3:16^Z.of_nat (S n)=16*(scale n*scale n)).
 { unfold lin3e774_residue.scale. change 16 with (4 ^ 2) at 1. rewrite <- Z.pow_mul_r by lia.
   replace (2 * Z.of_nat (S n)) with (Z.of_nat n + Z.of_nat n + 2) by lia.
   rewrite !Z.pow_add_r by lia. change (4 ^ 2) with 16. ring. }
 fold (scale (S n)) in EcK. rewrite E3,lin3e774_residue.scaleS in EcK.
 assert (N1:(1<=n)%nat) by (pose proof (proj1 HR);lia).
 assert (E2:16*scale (n+n-2)=scale n*scale n).
 { replace (n+n-2)%nat with ((n-1)+(n-1))%nat by lia. rewrite lin3e774_residue.scale_add.
   replace n with (S (n-1)) at 3 4 by lia. rewrite lin3e774_residue.scaleS. ring. }
 rewrite (lin3e774_residue.scaleS n).
 revert EcK EL E2. generalize (cK n) (Z.of_N (LpN n)) (scale (n+n-2)) (scale n). clear.
 intros c L s2 X EcK EL E2.
 replace (X*(T+4*X+6*L-6)) with (X*T+4*(X*X)+2*(X*(3*L))-6*X) by ring. rewrite EL.
 replace (X*(4*X-1)) with (4*(X*X)-X) by ring. set (XX:=X*X) in *. set (XT:=X*T) in *. clearbody XX XT.
 change (Z.of_nat 0) with 0. lia.
Qed.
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
 { rewrite <-Z.pow_add_r by lia. change 4 with (4^1) at 1.
   rewrite <-Z.pow_add_r by lia. f_equal. lia. }
 assert (E2:16^Z.of_nat (S (PK ka))=16*(4^Z.of_nat (PK ka)*4^Z.of_nat (PK ka))).
 { change 16 with (4^2) at 1. rewrite <-Z.pow_mul_r,<-Z.pow_add_r by lia.
   change 16 with (4^2). rewrite <-Z.pow_add_r by lia. f_equal. lia. }
 assert (E3:4^Z.of_nat (S (PK ka))=4*4^Z.of_nat (PK ka)) by (rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia;reflexivity).
 rewrite E2,E3 in *.
 replace (Z.of_nat (2*S (PK ka)+2)) with (2*Z.of_nat (PK ka)+4) in * by lia.
 set (Q:=4^Z.of_nat (2*S (PK ka)-3)) in *.
 set (A:=4^Z.of_nat (PK ka)) in *. set (P:=Z.of_nat (PK ka)) in *.
 set (L0:=Z.of_N (lin3b1_jump.LpN (PK ka))) in *.
 assert (P0:5<=P) by (unfold P;lia).
 clearbody Q A P L0. clear R U P1.
 match type of D with (?e mod 4=2)=>set (ee:=e) in * end.
 clear D. unfold ee. clear ee.
 assert (PA:0<=P*A) by nia.
 assert (PA5:5*A<=P*A) by (apply Z.mul_le_mono_nonneg_r;lia).
 assert (PA2:100*(P*A)<=A*A) by nia.
 assert (AB:1000000*A<=A*A) by nia.
 assert (AL:A*L0*3=4*(A*A)-A) by nia.
 assert (X:A*(24*L0-9*P-4+(-12*L0-3*P-16))=12*(A*L0)-12*(P*A)-20*A) by ring.
 rewrite X.
 set (AA:=A*A) in *. set (PAv:=P*A) in *. set (AL0:=A*L0) in *.
 clearbody AA PAv AL0.
 pose proof (Z.div_mod (8*(16*AA)-30*(4*A)-8) 15 ltac:(lia)) as Dv.
 pose proof (Z.mod_pos_bound (8*(16*AA)-30*(4*A)-8) 15 ltac:(lia)) as Mb.
 set (c:=(8*(16*AA)-30*(4*A)-8)/15) in *.
 set (m:=(8*(16*AA)-30*(4*A)-8) mod 15) in *. clearbody c m.
 lia.
Qed.
Lemma rem_price ka i j : (3<=ka)%nat -> (2<=j)%nat -> expOK i j ->
 let a:=2^pK ka in let Y:=Yq ka i j in
 0<=Y /\ 12*remT ka i j<=7680*(a*a*a*Y)+384*(a*a*Y).
Proof.
 intros K J E. destruct (lin3v04_band.deficit_Y ka i j K J E) as (z & Z0 & Zn & D & _). cbv zeta. rewrite Z0.
 split;[lia|]. unfold deficit in D. pose proof (Z.pow_nonneg 2 (pK ka) ltac:(lia)) as a0.
 pose proof (lin3e134_tok.u_le ka K) as U.
 set (a:=2^pK ka) in *. assert (T:0<=a*(5*z+2)) by (apply Z.mul_nonneg_nonneg;lia).
 assert (U0:0<=uK ka) by (unfold uK;lia). lia.
Qed.
Lemma num_core a b2 b3 b4 q1 q2 q3 u z D x y Y :
 1048576<=a -> 0<=u -> u<=a -> 0<=z -> 4*z<=Y -> Y<=a -> b3*1048576<=b4 -> b2*1048576<=b3 -> a*1048576<=b2 -> 0<=q1 -> 0<=q2 ->
 4614*b4<=24000*q3 -> 24000*q3<=4631*b4 -> 24000*q2<=4631*b3 -> 24000*q1<=4631*b2 ->
 3*D=7680*q3+384*q2-16*q1-96*a-256*u-4*z-60 ->
 0<=x -> 261376*(12*x)<=7680*q3+384*q2 -> 0<=y -> 1021*(12*y)<=7680*q3+384*q2 ->
 7382*b4<=15*D /\ 60*D<=29639*b4 /\ 600*x<=b4 /\ y<=16*b4.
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
Hypothesis HY : 4614*a<=24000*Y<=4631*a.
Hypothesis Hu : 0<=u<=a.
Hypothesis Hz : 0<=z /\ Y=5*z+2.
Hypothesis HD : 3*D=7680*(a*a*a*Y)+384*(a*a*Y)-16*(a*Y)-96*a-256*u-4*z-60.
Hypothesis Hx : 0<=x /\ 261376*(12*x)<=7680*(a*a*a*Y)+384*(a*a*Y).
Hypothesis Hy : 0<=y /\ 1021*(12*y)<=7680*(a*a*a*Y)+384*(a*a*Y).
Hypothesis Hc : 4096*(A*A)<=15*c<=4096*(A*A)+20000*(P*A).
Lemma num_D : 7382*(a*a*a*a)<=15*D /\ 60*D<=29639*(a*a*a*a) /\ 600*x<=a*a*a*a /\ y<=A.
Proof.
 assert (P2:0<=a*a) by (apply Z.mul_nonneg_nonneg;lia). assert (P3:0<=a*a*a) by (apply Z.mul_nonneg_nonneg;lia).
 assert (H1:a*a*a*(4614*a)<=a*a*a*(24000*Y)) by (apply Z.mul_le_mono_nonneg_l;lia).
 assert (H2:a*a*a*(24000*Y)<=a*a*a*(4631*a)) by (apply Z.mul_le_mono_nonneg_l;lia).
 assert (H3:a*a*(24000*Y)<=a*a*(4631*a)) by (apply Z.mul_le_mono_nonneg_l;lia).
 assert (H4:a*(24000*Y)<=a*(4631*a)) by (apply Z.mul_le_mono_nonneg_l;lia).
 assert (H5:0<=a*a*Y) by (apply Z.mul_nonneg_nonneg;lia).
 assert (H5':0<=a*Y) by (apply Z.mul_nonneg_nonneg;lia).
 assert (Q1:a*a*a*1048576<=a*a*a*a) by (apply Z.mul_le_mono_nonneg_l;lia).
 assert (Q2:a*a*1048576<=a*a*a) by (apply Z.mul_le_mono_nonneg_l;lia).
 assert (Q3:a*1048576<=a*a) by (apply Z.mul_le_mono_nonneg_l;lia).
 replace (a*a*a*(4614*a)) with (4614*(a*a*a*a)) in H1 by ring. replace (a*a*a*(24000*Y)) with (24000*(a*a*a*Y)) in H1,H2 by ring.
 replace (a*a*a*(4631*a)) with (4631*(a*a*a*a)) in H2 by ring. replace (a*a*(24000*Y)) with (24000*(a*a*Y)) in H3 by ring.
 replace (a*a*(4631*a)) with (4631*(a*a*a)) in H3 by ring. replace (a*(24000*Y)) with (24000*(a*Y)) in H4 by ring.
 replace (a*(4631*a)) with (4631*(a*a)) in H4 by ring.
 destruct Hx as (X0 & X1). destruct Hy as (Y0 & Y1). destruct Hu as (U0 & U1). destruct Hz as (Z0 & Z1).
 assert (Yb:Y<=a) by lia. assert (a0:0<=a) by lia. assert (YY:0<=Y) by lia. assert (Zb:4*z<=Y) by lia. rewrite HA.
 clear HA Hc HP HY Hx Hy Hu Hz Z1.
 exact (num_core a (a*a) (a*a*a) (a*a*a*a) (a*Y) (a*a*Y) (a*a*a*Y) u z D x y Y Ha U0 U1 Z0 Zb Yb Q1 Q2 Q3 H5' H5 H1 H2 H3 H4 HD X0 X1 Y0 Y1).
Qed.
Lemma num_rest : let sE:=256*(A*A)-480*(A*(24*A-D))-76 in
 forall R,15*R=15*(128*(A*x)+x+4*y+c-4)-(sE+90*P+180) -> 36*(A*A)+20*P<=R<=40*(A*A)-20*P.
Proof.
 intros sE R E. destruct num_D as (D1 & D2 & X1 & Y1). unfold sE in E.
 assert (A0:1048576<=A).
 { assert (P3:1<=a*a*a) by (apply Z.lt_pred_le;apply Z.mul_pos_pos;[apply Z.mul_pos_pos|];lia).
   assert (G:1*a<=a*a*a*a) by (apply Z.mul_le_mono_nonneg_r;lia). clear -HA G Ha. lia. }
 assert (B1:7382*A<=16*(15*D)) by (clear -HA D1 D2 X1;lia).
 assert (B2:16*(60*D)<=29639*A) by (clear -HA D1 D2 X1;lia).
 assert (B3:9600*x<=A) by (clear -HA D1 D2 X1;lia).
 destruct Hx as (X0 & _). destruct Hy as (Y0 & _). destruct HP as (P0 & P1). destruct Hc as (C1 & C2). clear D1 D2 X1 HA HD Hx Hy Hz HY Hu HP Hc.
 assert (M1:A*(7382*A)<=A*(16*(15*D))) by (apply Z.mul_le_mono_nonneg_l;lia).
 assert (M2:A*(16*(60*D))<=A*(29639*A)) by (apply Z.mul_le_mono_nonneg_l;lia).
 assert (M3:A*(9600*x)<=A*A) by (apply Z.mul_le_mono_nonneg_l;lia).
 assert (M4:A*(1000000*P)<=A*A) by (apply Z.mul_le_mono_nonneg_l;lia).
 assert (M5:A*1048576<=A*A) by (apply Z.mul_le_mono_nonneg_l;lia).
 assert (M6:0<=A*x) by (apply Z.mul_nonneg_nonneg;lia).
 assert (M7:0<=P*A) by (apply Z.mul_nonneg_nonneg;lia).
 replace (A*(7382*A)) with (7382*(A*A)) in M1 by ring. replace (A*(16*(15*D))) with (240*(A*D)) in M1 by ring.
 replace (A*(16*(60*D))) with (960*(A*D)) in M2 by ring. replace (A*(29639*A)) with (29639*(A*A)) in M2 by ring.
 replace (A*(9600*x)) with (9600*(A*x)) in M3 by ring. replace (A*(1000000*P)) with (1000000*(P*A)) in M4 by ring.
 replace (A*(24*A-D)) with (24*(A*A)-A*D) in E by ring.
 generalize dependent (A*A). generalize dependent (A*D). generalize dependent (A*x). generalize dependent (P*A). clear -A0 P0 P1 X0 Y0 Y1 B3. intros. split; lia.
Qed.
End Num.
Definition tightFour k q := let x:=1021*256*1021*lin3e699_pin.measured k q in 4614*2^pK k<=24000*x /\ 24000*x<=4631*2^pK k.
Lemma tight_multiplier k q : tightFour k q -> lin3e699_pin.fourthBand k q.
Proof. unfold tightFour,lin3e699_pin.fourthBand. cbv zeta. pose proof (Z.pow_pos_nonneg 2 (pK k) ltac:(lia) ltac:(unfold pK;lia)). lia. Qed.
Lemma tight_date k q : (7<=k)%nat -> tightFour k q -> lin3e699_guard.lastTurn k=q.
Proof. intros K H. exact (lin3e699_pin.fourth_date k q K (tight_multiplier _ _ H)). Qed.
Lemma tight_stop k q : tightFour k q -> lin3e787_stop.chooseStop k q=lin3e787_stop.MergeFour.
Proof.
 intro H. pose proof (tight_multiplier _ _ H) as [A B]. cbv zeta in A,B. unfold lin3e787_stop.chooseStop. cbv zeta.
 assert (0<lin3e699_pin.measured k q) by lia.
 repeat match goal with |- context [(?x <=? ?y)%Z] => destruct (Z.leb_spec x y);[lia|] end.
 reflexivity.
Qed.
Theorem rest_at n q : (7<=lin3e221_loop.level n)%nat -> tightFour (lin3e221_loop.level n) q ->
 let P:=PK (lin3e221_loop.level n) in let g:=lin3w59_word.restOf n q in
 (g mod 4=3)%nat /\ 36*p4 (2*P)+20*Z.of_nat P<=Z.of_nat g<=40*p4 (2*P)-20*Z.of_nat P.
Proof.
 intros K7 H. set (k:=lin3e221_loop.level n) in *. cbv zeta. assert (K:(3<=k)%nat) by lia.
 pose proof (tight_multiplier _ _ H) as FB.
 pose proof (lin3e699_pin.fourth_break k q K7 FB) as (_ & M2 & E4 & E6 & _).
 pose proof (lin3e699_pin.fourth_date k q K7 FB) as LT.
 pose proof (proj1 (lin3e699_bound.turn_spec k K7)) as TS. pose proof (lin3e699_space.mature_room k K7) as MR.
 set (i:=(20+8*(q+2))%nat) in *. set (t:=(3+2*(q+2))%nat) in *.
 assert (LE:lin3e224_class.largeExp k i t) by (apply lin3e525_relay.current_range;lia).
 destruct (lin3e308_factor.four_amounts k i t K LE) as (A2 & A4 & A6 & _).
 assert (U:amount k i t=lin3e699_pin.measured k q) by apply lin3e699_guard.meter_formula. rewrite U in A2,A4,A6.
 assert (Er:lin3w59_word.restOf n q=Z.to_nat (Z.of_nat (produced k i t)-4-
   lin3e775_walk.shortCost (PK k) (PK k) (lin3e775_seed.lowStart (PK k) (remT k (i+6) (2+S (S t)))))).
 { unfold lin3w59_word.restOf. cbv zeta. fold k t. replace (lin3e368_origin.firstIndex false (18+4*q))%nat with i; [reflexivity|].
   unfold i,lin3e368_origin.firstIndex. unfold lin3e368_origin.origin. lia. }
 pose proof (lin3w59_price.produced_res k i t K M2 E4) as PR.
 destruct M2 as ((V & C) & Vh & _). destruct E4 as (V4 & D4). destruct E6 as (V6 & D6).
 pose proof (computed_gap k i t K (conj V C) (conj V4 D4)) as W. unfold cycleGap in W.
 change (valOK k (i+2) (S (2+t))) in V. change (2+S t)%nat with (S (2+t)) in *.
 assert (X2:expOK (i+2) (S (2+t))) by (unfold expOK,valOK in *;lia).
 assert (X4:expOK (i+4) (S (2+t))) by (unfold expOK,valOK in *;lia).
 assert (X6:expOK (i+6) (2+S (S t))) by (unfold expOK,valOK in *;lia).
 destruct (remT_range k K (i+2) (S (2+t)) ltac:(lia) X2 C) as (R2 & _).
 destruct (remT_range k K (i+4) (S (2+t)) ltac:(lia) X4 D4) as (R4 & _).
 destruct (rem_price k (i+2) (S (2+t)) K ltac:(lia) X2) as (Y2 & Q2).
 destruct (rem_price k (i+4) (S (2+t)) K ltac:(lia) X4) as (Y4 & Q4).
 destruct (lin3v04_band.deficit_Y k (i+6) (2+S (S t)) K ltac:(lia) X6) as (z & Z0 & Zn & DE & EA). cbv zeta in DE,Q2,Q4.
 rewrite <-Z0 in DE.
 change (Yq k (i+2) (S (2+t))) with (amount k (i+2) (S t)) in *. change (Yq k (i+4) (S (2+t))) with (amount k (i+4) (S t)) in *.
 change (Yq k (i+6) (2+S (S t))) with (amount k (i+6) (S (S t))) in *.
 rewrite A2 in *. rewrite A4 in *. rewrite A6 in *.
 unfold tightFour in H. cbv zeta in H.
 set (ms:=lin3e699_pin.measured k q) in *. set (Y:=1021*256*1021*ms) in *.
 pose proof (lin3e134_tok.u_le k K) as Uu. pose proof (lin3e134_tok.p_big k K) as Pb.
 assert (Ha:1048576<=2^pK k) by (change 1048576 with (2^20);apply Z.pow_le_mono_r;lia).
 set (a:=2^pK k) in *.
 assert (HR:lin3e38_sz.RegSz (PK k)) by exact (proj1 (regA_PL k 0 K)).
 assert (HC:lin3e39_sz.ChSz (PK k)) by exact (lin3e39_sz.chP k K).
 set (T:=lin3e775_seed.lowStart (PK k) (remT k (i+6) (2+S (S t)))) in *.
 pose proof (shortE_val (PK k) T HR) as SV.
 pose proof (lin3v08_short.short_cost_form (PK k) T HC) as SF.
 pose proof (gap_sharp k K) as GS. cbv zeta in GS.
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
 rewrite Er. rewrite Z2Nat.id by exact Rn. split;[|exact NR].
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
Theorem tight_at n q : (7<=lin3e221_loop.level n)%nat -> tightFour (lin3e221_loop.level n) q ->
 lin3w58_tight.tightB (2*PK (lin3e221_loop.level n)+2) (N.of_nat (lin3w59_word.restOf n q))=true.
Proof.
 intros K H. destruct (rest_at n q K H) as (M & B).
 pose proof (proj1 (lin3e707_token.large_scale (lin3e221_loop.level n) ltac:(lia))) as Big.
 apply lin3w58_band.tight_of_rest;[unfold PK;lia|exact M|right;exact B].
Qed.

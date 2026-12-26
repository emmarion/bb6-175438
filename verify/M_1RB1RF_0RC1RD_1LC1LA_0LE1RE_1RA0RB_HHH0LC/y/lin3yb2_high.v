From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3xw6b_cover lin3xw6b_land lin3xw6b_core lin3xv1_cover lin3xv1_next lin3xv3_cover lin3xv3_lwin lin3xv3_lsite lin3xw6_chain lin3xw6_cover lin3xw6b_core lin3xw6b_land lin3e368_origin lin3e83_law lin3e35_kap lin3e699_pin lin3e699_guard lin3e787_stop lin3w24_room lin3e92_crossz lin3e92_inv lin3e108_end lin3xe0_num lin3e27_geo lin3y03_num lin3xl1_margin lin3xn5_margin.
From Coq Require Import Arith List ZArith Lia.
From L3 Require Import lin3e221_loop lin3e223_place lin3e257_measured lin3xv1_cover lin3xv3_cover.
From BusyCoq Require BB62 TM.
From L3 Require lin3ex1_levels lin3ya1_cond lin3ya7_rest lin3ya3_z_xs4_line lin3ya3_z_xs4_stop lin3ya3_lstop lin3h05_origin lin3e227_relay lin3ya1_open lin3ya8_z_xv1_cover lin3xv1_next.
From L3 Require lin3e787_stop lin3e35_kap lin3xv3_lwin lin3xw6_chain lin3xw6_cover lin3yb2_reg lin3yb2_kid lin3yb2_line lin3ya9_lnum lin3ya9_ltest lin3ya9_lline lin3xv3_cover lin3ya8_z_xu1_kid lin3ya5_cover lin3e699_guard lin3e699_pin lin3y03_kid lin3y03_num lin3e92_inv lin3e134_tok lin3e368_origin lin3v20_tail4 lin3e224_class lin3e308_test lin3e308_factor lin3e308_gate.
From Coq Require Import Arith List ZArith Lia.
From L3 Require Import lin3e221_loop lin3e83_law lin3h92_meter lin3xv1_cover lin3xv1_kid lin3xv1_kidm lin3xw5_cover lin3xw5_quad lin3xw5_use lin3ya9_lpass lin3ya9_lcover lin3ya9_cover.
From L3 Require Import lin3yb2_cover.
(* lin3yb2_high: THE FILE OVER lin3xw6b (land_top, stop_cover7_next's gap): THE CHAIN LANDS FOR ANY HEAD TOKEN BELOW 75/16, so the gaps of CrossTwo and CrossFour shrink to 75/16 < A/w < 19208/4091 on every route.
   land_any : t = tokJ k i j, 60 Y < 13 a, 16 a < 75 Y, 4j <= i + 4, i <= 4j, a <= 5 Y -> chainF .. (dfOf k t) <> None.   no_edge : 16 a = 75 Y is impossible.
   chain_high : chainGap k w t -> highGap k w.   GAP_two_high, LINE_two_high, LINE_four_high.
   stop_cover8 (pinch, fold), kid_cover_high (child), line_stop_high, line_kinds_high, line_off_gaps_high (line).. *)
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Notation pK := lin3e83_law.pK.
Local Open Scope Z_scope.
Section Token.
Variables (k i j:nat).
Hypothesis K7 : (7<=k)%nat.
Hypothesis J : (2<=j)%nat.
Hypothesis E : lin3e92_inv.expOK i j.
Let a := 2^pK k.
Let x := Z.of_nat (j-2).
Let v := 4*Z.of_nat i-6-8*x.
Let c := 1479*lin3e83_law.cqK k*1021^x.
Let Y := lin3e83_law.Yq k i j.
Lemma Yq_two : Y=c*2^v.
Proof. unfold Y,lin3e83_law.Yq,c,v,x. rewrite lin3e83_law.p2_pow. reflexivity. Qed.
Lemma c_ge : 1<=c.
Proof.
 unfold c,lin3e83_law.cqK,lin3e83_law.uK. assert (0<4^Z.of_nat k) by (apply Z.pow_pos_nonneg;lia).
 assert (1<=1021^x) by (change 1 with (1021^0);apply Z.pow_le_mono_r;unfold x;lia).
 assert (1<=1479*(87+30*4^Z.of_nat k)) by lia. pose proof (lin3xw6b_core.mle 1 (1479*(87+30*4^Z.of_nat k)) (1021^x) ltac:(lia) H1). lia.
Qed.
Lemma df_form : 45*lin3xv3_lwin.dfOf k (lin3e83_law.tokJ k i j)=24*(16*(a*a*a*a))+150-lin3xw6b_core.DT a (c*2^v) (lin3e83_law.uK k).
Proof.
 pose proof Yq_two as HY. unfold Y in HY.
 set (t:=lin3e83_law.tokJ k i j).
 pose proof (lin3e92_inv.tok_div3 k ltac:(lia) i j J E) as D3. pose proof (lin3e108_end.KR_UKg (lin3e35_kap.PK k) ltac:(unfold lin3e35_kap.PK;lia)) as Kr. fold t in D3.
 set (T3:=lin3e108_end.UKg (lin3e35_kap.PK k)-lin3e92_inv.remT k i j).
 assert (Dt:(t-14)/3=T3) by (replace (t-14) with (T3*3) by (unfold T3;lia);apply Z.div_mul;lia).
 pose proof (lin3w24_room.token_form k i j ltac:(lia)) as Tf. cbv zeta in Tf. fold t in Tf. fold a in Tf.
 destruct (lin3e92_crossz.Yq_form k i j J E) as (z & Ez & _).
 rewrite Ez in Tf. replace (320*lin3e83_law.uK k+103+(5*z+2)) with ((64*lin3e83_law.uK k+21+z)*5) in Tf by ring.
 rewrite Z.div_mul in Tf by lia.
 pose proof (lin3w24_room.six_value k) as Sx. fold a in Sx.
 assert (T3e:T3*3=t-14) by (unfold T3;lia).
 unfold lin3xv3_lwin.dfOf. fold t. rewrite Dt. unfold lin3xw6b_core.DT,lin3xw6b_core.lowT.
 rewrite <-HY,Ez. lia.
Qed.
Hypothesis Shape : (4*j<=i+4 /\ i<=4*j)%nat.
Hypothesis Up : a<=5*Y.
Lemma v_three : pK k+4*Z.of_nat k+27<=3*v.
Proof.
 pose proof Up as M. rewrite Yq_two in M.
 assert (X0:0<=x) by (unfold x;lia).
 assert (B1:lin3e83_law.cqK k<=2^(2*Z.of_nat k+5)).
 { unfold lin3e83_law.cqK,lin3e83_law.uK. rewrite Z.pow_add_r by lia. change 4 with (2^2) at 1. rewrite <-Z.pow_mul_r by lia.
   assert (2^6<=2^(2*Z.of_nat k)) by (apply Z.pow_le_mono_r;lia). change (2^5) with 32. change (2^6) with 64 in H. lia. }
 assert (B2:1021^x<=2^(10*x)).
 { rewrite Z.pow_mul_r by lia. apply Z.pow_le_mono_l. lia. }
 assert (P1:0<1021^x) by (apply Z.pow_pos_nonneg;lia).
 assert (P2:0<lin3e83_law.cqK k) by (unfold lin3e83_law.cqK,lin3e83_law.uK;pose proof (Z.pow_pos_nonneg 4 (Z.of_nat k) ltac:(lia) ltac:(lia));lia).
 assert (V0:8*x+2<=v) by (unfold v,x;lia). assert (V1:v<=8*x+26) by (unfold v,x;lia).
 assert (P3:0<2^v) by (apply Z.pow_pos_nonneg;lia).
 assert (B3:5*(c*2^v)<=2^13*2^(2*Z.of_nat k+5)*2^(10*x)*2^v).
 { unfold c. pose proof (lin3xw6b_core.mle (lin3e83_law.cqK k) (2^(2*Z.of_nat k+5)) (1021^x) ltac:(lia) B1).
   pose proof (lin3xw6b_core.mle (1021^x) (2^(10*x)) (2^(2*Z.of_nat k+5)) ltac:(apply Z.pow_nonneg;lia) B2).
   assert (0<=2^(2*Z.of_nat k+5)*2^(10*x)) by (apply Z.mul_nonneg_nonneg;apply Z.pow_nonneg;lia).
   assert (5*(1479*lin3e83_law.cqK k*1021^x)<=2^13*2^(2*Z.of_nat k+5)*2^(10*x)) by (change (2^13) with 8192;lia).
   replace (5*(1479*lin3e83_law.cqK k*1021^x*2^v)) with ((5*(1479*lin3e83_law.cqK k*1021^x))*2^v) by ring.
   apply lin3xw6b_core.mle;lia. }
 rewrite <-!Z.pow_add_r in B3 by lia.
 assert (H:2^pK k<=2^(13+(2*Z.of_nat k+5)+10*x+v)) by (unfold a in M;lia).
 apply Z.pow_le_mono_r_iff in H;[|lia|lia].
 pose proof (lin3e92_crossz.pK_big k ltac:(lia)). lia.
Qed.
Theorem land_any : 60*Y<13*a -> 16*a<75*Y ->
 lin3xw6_chain.chainF k (lin3e35_kap.PK k) (lin3e35_kap.PK k) (lin3e35_kap.PK k-1) (lin3xv3_lwin.dfOf k (lin3e83_law.tokJ k i j))<>None.
Proof.
 intros H1 Hi. pose proof v_three as V3. rewrite Yq_two in H1,Hi.
 apply (lin3xw6b_land.land_top k K7 v c (lin3xv3_lwin.dfOf k (lin3e83_law.tokJ k i j)));[unfold v,x;lia|exact c_ge|fold a;lia|exact Hi|exact V3|exact df_form].
Qed.
End Token.
Lemma no_edge k y : 16*2^pK k<>75*y.
Proof. replace (75*y) with (3*(25*y)) by ring. apply lin3xw6b_core.no_three. unfold pK. lia. Qed.
Local Close Scope Z_scope.
Local Open Scope nat_scope.
Local Notation lastTurn := lin3e699_guard.lastTurn.
Local Notation measured := lin3e699_pin.measured.
Local Notation PKK k := (lin3e35_kap.PK k).
Local Notation StopN := lin3ya8_z_xv1_cover.StopAt.
Local Notation chainGap := lin3yb2_cover.chainGap.
Local Notation lowBand := lin3yb2_cover.lowBand.
Definition highGap (k:nat) (w:Z) : Prop := (75*w<16*2^pK k /\ 4091*2^pK k<19208*w)%Z.
Definition GAP_two_high (k:nat) : Prop := highGap k (1021*measured k (lastTurn k)).
Definition LINE_two_high (k:nat) : Prop := highGap k (1021*measuredL k (lastTurnL k)).
Definition LINE_four_high (k:nat) : Prop := highGap k (266864896*measuredL k (lastTurnL k)).
(* THE CHAIN LANDS BELOW 75/16, any token *)
Theorem chain_lands k i j : 7<=k -> 2<=j -> lin3e92_inv.expOK i j -> 4*j<=i+4 /\ i<=4*j -> lowBand k (Yq k i j) -> (16*2^pK k<=75*Yq k i j)%Z ->
 lin3xw6_chain.chainF k (PKK k) (PKK k) (PKK k-1) (lin3xv3_lwin.dfOf k (tokJ k i j))<>None.
Proof.
 intros K J E Sh (H1 & H2) Hi. pose proof (no_edge k (Yq k i j)) as Ne. pose proof (pow_pos k) as A0.
 apply (land_any k i j K J E Sh);[clear -Hi H2 A0;lia|exact H1|clear -Hi Ne;lia].
Qed.
Theorem chain_high k i j : 7<=k -> 2<=j -> lin3e92_inv.expOK i j -> 4*j<=i+4 /\ i<=4*j -> chainGap k (Yq k i j) (tokJ k i j) -> highGap k (Yq k i j).
Proof.
 intros K J E Sh (L & F). split;[|exact (proj2 L)]. destruct (Z_lt_le_dec (75*Yq k i j) (16*2^pK k)) as [H|H];[exact H|exfalso;exact (chain_lands k i j K J E Sh L H F)].
Qed.
Section LineTok.
Variable N : nat.
Hypothesis K9 : 9<=level N.
Hypothesis K41 : level N mod 4=1.
Theorem line_two_high : LINE_two_chain (level N) -> LINE_two_high (level N).
Proof. destruct (head_twoL N K9 K41) as (i & j & J & E & Sh & Y & T). unfold LINE_two_chain,LINE_two_high. rewrite <-Y,<-T. exact (chain_high (level N) i j ltac:(clear -K9;lia) J E Sh). Qed.
Theorem line_four_high : LINE_four_chain (level N) -> LINE_four_high (level N).
Proof. destruct (head_fourL N K9 K41) as (i & j & J & E & Sh & Y & T). unfold LINE_four_chain,LINE_four_low,LINE_four_high. cbv zeta. rewrite <-Y,<-T. exact (chain_high (level N) i j ltac:(clear -K9;lia) J E Sh). Qed.
End LineTok.
Theorem gap_two_high k : 7<=k -> GAP_two_chain k -> GAP_two_high k.
Proof. intro K. destruct (head_two k K) as (i & j & J & E & Sh & Y & T). unfold GAP_two_chain,GAP_two_high. rewrite <-Y,<-T. exact (chain_high k i j K J E Sh). Qed.
Theorem gap_four_high k : 7<=k -> lin3xw6_cover.GAP_four_chain k -> lin3xw6b_cover.GAP_four_high k.
Proof. intro K. destruct (head_four k K) as (i & j & J & E & Sh & Y & T). unfold lin3xw6_cover.GAP_four_chain,lin3xv3_cover.GAP_four_low,lin3xw6b_cover.GAP_four_high. cbv zeta. rewrite <-Y,<-T. exact (chain_high k i j K J E Sh). Qed.
Theorem stop_cover8 n0 z : let n:=S n0 in let k:=level n in k=z+7 -> 1<=z -> (64<=pK k)%Z -> k mod 4=2 \/ k mod 4=3 ->
 StopN n z \/ GAP_two_high k \/ lin3xw6b_cover.GAP_four_high k \/ GAP_merge_four k \/ lin3xv1_next.NEXT_merge_four_odd n.
Proof.
 intros n k Kz Z1 P64 Rt. assert (K:7<=k) by (clear -Kz;lia). destruct (stop_cover_two n0 z Kz Z1 P64 Rt) as [H|[H|[H|H]]];fold n in H;try (fold k in H);[tauto|pose proof (gap_two_high k K H);tauto|pose proof (gap_four_high k K H);tauto|tauto].
Qed.
Theorem kid_cover_high n z : let k:=level n in k=z+7 -> k mod 4=0 -> (64<=pK k)%Z ->
 (exists hh cb,lin3ya8_z_xu1_kid.StopM n hh cb) \/ GAP_two_high k \/ lin3xw6b_cover.GAP_four_high k \/ (KID_merge_four k /\ lin3ya5_cover.quadLeft k) \/ KID_toll k.
Proof.
 intros k Kz K4 P64. assert (K:7<=k) by (clear -Kz;lia). destruct (kid_cover_two n z Kz K4 P64) as [H|[H|[H|H]]];fold k in H;[tauto|pose proof (gap_two_high k K H);tauto|pose proof (gap_four_high k K H);tauto|tauto].
Qed.
Section Line.
Variable N : nat.
Local Notation k := (level N).
Hypothesis K9 : 9<=k.
Hypothesis K41 : k mod 4=1.
Theorem line_stop_high : LineGood N \/ LINE_two_high k \/ LINE_four_high k \/ LINE_quad k \/ LINE_lean k.
Proof. pose proof (line_stop_cover6 N K9 K41) as C. pose proof (line_two_high N K9 K41) as F. pose proof (line_four_high N K9 K41) as G. tauto. Qed.
Theorem line_kinds_high : lin3ya3_lstop.LineStopAt N \/ LINE_two_high k \/ LINE_four_high k \/ LINE_quad k.
Proof.
 pose proof (line_stop_kinds5 N K9 K41) as C. pose proof (line_two_or_chain N K9 K41) as F. pose proof (line_two_high N K9 K41) as F2. pose proof (line_four_high N K9 K41) as G.
 assert (Ps:lin3ya3_z_xs4_line.LinePass N -> lin3ya3_lstop.LineStopAt N) by (intro H;exists lin3ya3_lstop.KPass;exact H). tauto.
Qed.
End Line.
Definition lineGapHigh (k:nat) : Prop := LINE_two_high k \/ LINE_four_high k \/ LINE_quad k \/ LINE_lean k.
Theorem line_off_gaps_high GT k : 9<=k -> k mod 4=1 -> lineRests GT k -> lin3ex1_levels.stepAt k \/ lineGapHigh k \/ GT k.
Proof.
 intros K M (P & L & G). assert (E:level (k-4)=k) by (unfold level;lia).
 pose proof (line_stop_high (k-4) ltac:(rewrite E;exact K) ltac:(rewrite E;exact M)) as C. rewrite E in C. unfold LineGood in C.
 assert (S:lin3ya7_rest.stepFrom (k-4) -> lin3ex1_levels.stepAt k) by (intro H;exact (lin3ya1_cond.line_stepAt k K M H)). unfold lineGapHigh. tauto.
Qed.

(* 3 former files, each a module of its old name. *)
From Coq Require Import Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import b2_to_e25_far2 c1_to_e25_sim c3_to_d28_climb e105_to_e107_skel e105_to_e707_train e111_to_e612_bound e12_to_e17_bval
 e131_to_f44_vnil e17_to_f74_low e202_to_i05_turn e239_to_e506_start e26_to_e485_digits e39_to_e365_tight e448_to_f23_slots e51_to_e93_frz
 e708_to_x04_series e714_to_x04_gap e724_to_f80_f23_bottom e734_to_x03_tape e735_band_to_full e741_to_v11_wordall e77_to_perf_ta e84_to_e714_step
 e93_to_e612_life exi_to_exk_root f14_to_v16_word f17_to_h93_rows i03_to_v13_slot i24_to_x05_three m1_to_m2_reent v07_to_xb8_zeron v16_to_xt6_lser
 w22_to_xh1_guard x11_to_xx1_num xd0_to_zg_restnum.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3xx3_fit.
(* The reading of the ladder's tape with the floor 4^f, f any index with thinF P <= 4^f (lin3xw8b_num.cost_F: the cost of a register is polynomial in P). *)
(* the floor f: every register size the walk meets costs at most 4^f *)
Import lin3v13_slot lin3e735_full lin3v07_zero lin3m2_ahalf lin3e17_ret lin3f27_link lin3e77_real lin3e105_skel lin3f10_guard lin3f23_read
 lin3e723_intro lin3e707_cost lin3f23_bottom lin3e714_step lin3e131_foldw lin3e136_foldv lin3e714_train lin3e714_reserve lin3i03_meter lin3b2_rle
 lin3e20_zone lin3e111_marg lin3e107_cfold lin3f79_pot lin3xb8_zeron lin3b1_jump lin3e17_val lin3e51_blife lin3e51_wakef lin3e107_cons lin3e131_tgw
 lin3e735_band lin3e707_train lin3e723_word lin3e39_sz lin3e123_tg lin3e731_render lin3e93_sweep lin3xu3_core.
Local Opaque p4 BQ.
Definition floorOK P f : Prop := 512<=P /\ 128<=f /\ f<=P/2 /\ (lin3xw8b_num.thinF P<=p4 f)%Z.
Definition fitF P f (g:N) : Prop := (p4 f<=Z.of_N g<=64*p4 (Pnx P))%Z.
Lemma floor_le P f : floorOK P f -> (p4 f<=p4 P)%Z.
Proof. intros (A & _ & B & _). apply lin3x11_debris.p4_mono. pose proof (Nat.Div0.div_le_upper_bound P 2 P ltac:(lia)). lia. Qed.
Lemma cost_f P f q : floorOK P f -> q<=limit P -> (BQ q<=p4 f)%Z.
Proof. intros (_ & _ & _ & F) Q. pose proof (lin3xw8b_num.cost_F P q Q). lia. Qed.
Lemma marks_run x r P f ms : (1<=r)%Z -> floorOK P f -> Forall (fitF P f) ms -> forall q b s,64<=q -> q+length ms<=limit P -> margin r (p4 (Pnx P)) KE x q b s ->
 forall G,fitF P f G -> rN G=0 -> S (q+length ms)<=limit P ->
 exists o l e,StepX x s o l e /\ margin r (p4 (Pnx P)) KE x (S (q+length ms)) 0 e /\ forall T,den (trailRuns (ms++[G]) T) 0inf=o (den T 0inf).
Proof.
 intros R Fo All. pose proof Fo as (L & Fl1 & Fl2 & _). set (C:=Pnx P) in *. pose proof (big_price C ltac:(unfold C,Pnx;lia)) as X1.
 assert (Mono:(p4 P<=p4 C)%Z) by (apply lin3x11_debris.p4_mono;unfold C,Pnx;lia). pose proof (floor_le P f Fo) as Hf.
 induction All as [|m ms Hm All IH];intros q b s Q Lim H G Hg G0 Lim2.
 - pose proof (cost_f P f q Fo ltac:(cbn [length] in Lim;lia)) as B. unfold fitF in Hg. fold C in Hg.
   destruct (bank_marker r (p4 C) KE x q b s G R ltac:(clear - B C Hf Mono;lia) X1 Q ltac:(discriminate) H ltac:(unfold mkGc;destruct b as [|[|[|[|[|b]]]]];pose proof (p4_nonneg (P/2));(clear - B C Hg;lia)) ltac:(clear - C Hg;lia)) as (a & E & V).
   rewrite G0 in V. assert (It:vitemV s (VW (WM G))=Some a) by exact E.
   do 2 eexists. exists a. split;[exact (itemX x _ _ _ It)|]. split;[cbn [length];rewrite Nat.add_0_r;exact V|]. intro T. reflexivity.
 - cbn [length] in Lim,Lim2|-*. pose proof (cost_f P f q Fo ltac:(lia)) as B. pose proof Hm as Hm'. unfold fitF in Hm'. fold C in Hm'.
   destruct (bank_marker r (p4 C) KE x q b s m R ltac:(clear - B C Hf Mono;lia) X1 Q ltac:(discriminate) H ltac:(unfold mkGc;destruct b as [|[|[|[|[|b]]]]];pose proof (p4_nonneg (P/2));(clear - B C Hm';lia)) ltac:(clear - C Hm';lia)) as (a & E & V).
   assert (It:vitemV s (VW (WM m))=Some a) by exact E.
   destruct (IH (S q) _ a ltac:(clear - Q;lia) ltac:(clear - Lim2;lia) V G Hg G0 ltac:(clear - Lim2;lia)) as (o & l & e & S1 & M1 & D1).
   do 2 eexists. exists e. split;[exact (StepX_trans _ _ _ _ _ _ _ _ (itemX x _ _ _ It) S1)|].
   split;[replace (q+S (length ms)) with (S q+length ms) by lia;exact M1|]. intro T. cbn [app trailRuns den]. rewrite D1. reflexivity.
Qed.
Lemma half_floor P : 512<=P -> floorOK P (P/2).
Proof. intro L. split;[exact L|]. split;[pose proof (Nat.div_mod P 2 ltac:(lia));pose proof (Nat.mod_upper_bound P 2 ltac:(lia));lia|]. split;[lia|]. pose proof (lin3xw8b_num.F_half P L). pose proof (p4_nonneg (P/2)). lia. Qed.
(* It is enough that 2P+13 more fits below the limit. *)
Theorem read_dropsW x mg P f m0 ms p G g1 r q s : x<=1 -> floorOK P f -> rOK mg -> rOK (mg+1) -> Forall (fitF P f) (m0::ms) -> fitF P f G -> rN G=0 ->
 f<=p -> p+length (m0::ms)=2*P+3 -> lin3xv7_num.roomAt P p g1 r -> Z.to_nat (mg-536870912)+(Pnx P+36)<=q -> q+2*P+13<=limit P -> frontX x mg P q s ->
 exists o l e,StepX x s o l e /\ margin (mg+1) (p4 (Pnx P)) K1 (1-x) (q+2*P+6+x) r e /\
  forall T,den (trailRuns ((m0::ms)++[G]) (sRuns (WOv (S p))++(S0,g1)::T)) 0inf=o (den T 0inf).
Proof.
 intros X01 Fo R0 R1 All Hg G0 Ph Sum (Gb & Gr & Gp) Q Lim H. pose proof Fo as (L & Fl1 & Fl2 & _). set (C:=Pnx P) in *. cbn [length] in Sum. assert (Q0:4*P+44<=q) by (unfold C,Pnx in Q;lia).
 pose proof (big_price C ltac:(unfold C,Pnx;(clear - L;lia))) as X1. assert (R:(1<=mg+1)%Z) by (unfold rOK in R1;lia).
 assert (Mono:(p4 P<=p4 C)%Z) by (apply lin3x11_debris.p4_mono;unfold C,Pnx;lia). pose proof (floor_le P f Fo) as Hf.
 assert (Cost:forall j,j<=2*P+13 -> (BQ (q+j)<=p4 f)%Z) by (intros j J;apply (cost_f P f);[exact Fo|lia]).
 inversion_clear All as [|? ? Hm Rest]. unfold fitF in Hm. fold C in Hm.
 assert (Mk:exists a,vmk s m0=Some a /\ margin (mg+1) (p4 C) KE x (S q) (rN m0) a).
 { pose proof (Cost 0 ltac:(clear - L;lia)) as S0'. rewrite Nat.add_0_r in S0'. pose proof (Cost 1 ltac:(lia)) as S1'. rewrite Nat.add_1_r in S1'. destruct H as [H|H].
   - pose proof (lift_any mg (p4 P) C KE x q 3 s R0 (p4_nonneg P) ltac:(lia) H) as H1.
     exact (bank_marker (mg+1) (p4 C) KE x q 3 s m0 R ltac:(clear - C Gp Hf Mono S0' X1;lia) X1 ltac:(clear - L Q0;lia) ltac:(discriminate) H1 ltac:(cbn [mkGc];(clear - C Gp Hf Hm S0';lia)) ltac:(clear - C Hm;lia)).
   - pose proof (lift_any mg (p4 P) C KV x (S q) 3 s R0 (p4_nonneg P) ltac:(lia) H) as H1.
     exact (rejoin_any (mg+1) (p4 C) x (S q) s m0 R X1 ltac:(clear - C Gp Hf Mono S1' X1;lia) ltac:(clear - L Q0;lia) H1 ltac:(clear - C Gp Hf Hm S1';lia) ltac:(clear - C Hm X1;lia)). }
 destruct Mk as (a & E1 & H1). assert (It:vitemV s (VW (WM m0))=Some a) by exact E1.
 destruct (marks_run x (mg+1) P f ms R Fo Rest (S q) _ a ltac:(unfold C,Pnx in Q;lia) ltac:(lia) H1 G Hg G0 ltac:(lia)) as (o1 & l1 & b & S1 & H2 & D1). fold C in H2.
 pose proof (limit_mono P C ltac:(unfold C,Pnx;lia)) as L1.
 set (u:=S (S q+length ms)) in *. assert (U:u+p=q+(2*P+4)) by (unfold u;lia).
 assert (Six:(p4 f<=Z.of_N (6*LpN p))%Z /\ (Z.of_N (6*LpN p)+40<=32*p4 C)%Z).
 { pose proof (lin3e35_hcr.pow4_L p) as E. rewrite <-p4_eq,p4S' in E. pose proof (lin3x11_debris.p4_mono p C ltac:(unfold C,Pnx;lia)) as M1. pose proof (lin3x11_debris.p4_mono f p Ph) as M2.
   pose proof (big_price p ltac:(lia)) as F. rewrite N2Z.inj_mul. change (Z.of_N 6) with 6%Z. clear - C E F Gp Hf M1 M2 X1;lia. }
 pose proof (Cost (2+length ms) ltac:(lia)) as B1. replace (q+(2+length ms)) with u in B1 by (unfold u;lia).
 pose proof (Cost (2*P+4) ltac:(clear;lia)) as B2. pose proof (Cost (2*P+5) ltac:(lia)) as B3.
 destruct (child_word x (mg+1) C p u b g1 X01 R1 ltac:(unfold C,Pnx;(clear - L;lia)) ltac:(unfold C,Pnx;(clear - Fl1 L Ph Sum;lia)) ltac:(unfold C,Pnx in Q;(clear - L Q0 u;lia))
   ltac:(clear - C L1 Lim Sum u;lia) ltac:(clear - B1 C Six u;lia) (proj2 Six) Gb ltac:(rewrite U;(clear - B2 C Gp Hf;lia)) ltac:(replace (u+p+1) with (q+(2*P+5)) by (clear - Sum U u;lia);(clear - B3 C Gp Hf;lia)) H2) as (l2 & c & S4 & H3).
 rewrite Gr in H3.
 do 2 eexists. exists c. split;[exact (StepX_trans _ _ _ _ _ _ _ _ (itemX x _ _ _ It) (StepX_trans _ _ _ _ _ _ _ _ S1 S4))|].
 split;[replace (q+2*P+6+x) with (u+p+2+x) by lia;exact H3|].
 intro T. cbn [app trailRuns den]. rewrite D1,sRuns_den. rewrite WOv_fzB by (lia). reflexivity.
Qed.
Theorem read_drops x mg P f m0 ms p G g1 r q s : x<=1 -> floorOK P f -> rOK mg -> rOK (mg+1) -> Forall (fitF P f) (m0::ms) -> fitF P f G -> rN G=0 ->
 f<=p -> p+length (m0::ms)=2*P+3 -> lin3xv7_num.roomAt P p g1 r -> Z.to_nat (mg-536870912)+(Pnx P+36)<=q -> q+4*P+13<=limit P -> frontX x mg P q s ->
 exists o l e,StepX x s o l e /\ margin (mg+1) (p4 (Pnx P)) K1 (1-x) (q+2*P+6+x) r e /\
  forall T,den (trailRuns ((m0::ms)++[G]) (sRuns (WOv (S p))++(S0,g1)::T)) 0inf=o (den T 0inf).
Proof.
 intros X01 Fo R0 R1 All Hg G0 Ph Sum Gb Q Lim H. exact (read_dropsW x mg P f m0 ms p G g1 r q s X01 Fo R0 R1 All Hg G0 Ph Sum Gb Q ltac:(lia) H).
Qed.
End lin3xx3_fit.

Module lin3xv7_read.
(* The next pass reads the ladder's tape, for any number of markers and any route. Tape: markers ms (rung j gives j + 1 of them), the token G (residue
   0), the frozen child word of size p, the room g1.
   read_drops: from the register in front (KE of residue 3, or KV one size larger) to K1 with the other head digit, size q + (markers) + p + 3 + x0. On
   the ladder markers + p = 2P + 3 on every rung, so the growth is 2P + 6 + x0, the same for every j. *)
Import lin3v13_slot lin3e735_full lin3v07_zero lin3m2_ahalf lin3e17_ret lin3f27_link lin3e77_real lin3e105_skel lin3f10_guard lin3f23_read
 lin3e723_intro lin3e707_cost lin3f23_bottom lin3e714_step lin3e131_foldw lin3e136_foldv lin3e714_train lin3e714_reserve lin3i03_meter lin3b2_rle
 lin3e20_zone lin3e111_marg lin3e107_cfold lin3f79_pot lin3xb8_zeron lin3b1_jump lin3e17_val lin3e51_blife lin3e51_wakef lin3e107_cons lin3e131_tgw
 lin3e735_band lin3e707_train lin3e723_word lin3e39_sz lin3e123_tg lin3e731_render lin3e93_sweep lin3xu3_core.
Local Opaque p4 BQ.
Definition markFit P (g:N) : Prop := (p4 (P/2)<=Z.of_N g<=64*p4 (Pnx P))%Z.
Lemma half_le P : (p4 (P/2)<=p4 P)%Z.
Proof. apply lin3x11_debris.p4_mono. apply Nat.Div0.div_le_upper_bound. lia. Qed.
Lemma marks_run x r P ms : (1<=r)%Z -> 512<=P -> Forall (markFit P) ms -> forall q b s,64<=q -> q+length ms<=limit P -> margin r (p4 (Pnx P)) KE x q b s ->
 forall G,markFit P G -> rN G=0 -> S (q+length ms)<=limit P ->
 exists o l e,StepX x s o l e /\ margin r (p4 (Pnx P)) KE x (S (q+length ms)) 0 e /\ forall T,den (trailRuns (ms++[G]) T) 0inf=o (den T 0inf).
Proof. intros R L All. exact (lin3xx3_fit.marks_run x r P (P/2) ms R (lin3xx3_fit.half_floor P L) All). Qed.
Theorem read_drops x mg P m0 ms p G g1 r q s : x<=1 -> 512<=P -> rOK mg -> rOK (mg+1) -> Forall (markFit P) (m0::ms) -> markFit P G -> rN G=0 ->
 P/2<=p -> p+length (m0::ms)=2*P+3 -> lin3xv7_num.roomAt P p g1 r -> Z.to_nat (mg-536870912)+(Pnx P+36)<=q -> q+4*P+13<=limit P -> frontX x mg P q s ->
 exists o l e,StepX x s o l e /\ margin (mg+1) (p4 (Pnx P)) K1 (1-x) (q+2*P+6+x) r e /\
  forall T,den (trailRuns ((m0::ms)++[G]) (sRuns (WOv (S p))++(S0,g1)::T)) 0inf=o (den T 0inf).
Proof.
 intros X01 L R0 R1 All Hg G0 Ph Sum Gb Q Lim H.
 exact (lin3xx3_fit.read_dropsW x mg P (P/2) m0 ms p G g1 r q s X01 (lin3xx3_fit.half_floor P L) R0 R1 All Hg G0 Ph Sum Gb Q ltac:(lia) H).
Qed.
End lin3xv7_read.

Module lin3ya4_miss1.
(* The readings of a missing root's tape at either head digit x (x = 1 : the line's register, StepM;  x = 0 : the child's register, StepOKL).
   first_train, next_train, two_trains with any floor : lin3xz3_train.
   older_word   : the older word behind a rest that is 1 mod 4; growth 2P + 3 + x, exit F1 (lin3e734_frozen.variable_B at x = 1, lin3i24_pair.word_plain at x = 0). *)
Import lin3b2_rle lin3e17_val lin3e20_zone lin3e51_sweepv lin3e35_hcr lin3e105_skel lin3e111_marg lin3e123_tg lin3e525_tick lin3e714_reserve
 lin3e714_step lin3e714_train lin3e718_object lin3e93_sweep lin3f10_guard lin3f23_read lin3f27_link lin3h97_link lin3i03_meter lin3i42_link.
Local Notation StepX := lin3xu3_core.StepX.
Local Opaque p4 BQ.
Lemma trainX x s gs y d : vobj s (OA gs y)=Some d -> StepX x s (objsV [OA gs y]) (lin3e107_cfold.olen [OA gs y]) d.
Proof. intro H. destruct x;[exact (lin3f79_base.full_motionL _ _ _ _ H)|exact (fullM_motion _ _ _ _ H)]. Qed.
Section Read.
Variables (x P:nat).
Hypothesis X01 : x<=1.
Hypothesis Big : 512<=P.
Theorem older_word (sv:N) mg q s : lin3e39_sz.ChSz P -> lin3e723_intro.priceB P sv -> lin3e723_intro.residueB P sv=3 -> rOK mg -> 65<=q -> lin3e723_train.wideEnough P q ->
 margin mg (p4 (Pnx P)) KV x q 1 s ->
 exists o l e,StepX x s o l e /\ margin mg (p4 (Pnx P)) K1 (1-x) (q+(2*P+3+x)) 3 e /\ forall T,den (runsB P (Some sv) T) 0inf=o (den T 0inf).
Proof.
 intros Ch Pb Rb O1 Q WE M. assert (R:(1<=mg)%Z) by (unfold rOK in O1;lia). destruct x as [|[|x']];[| |exfalso;clear -X01;lia].
 - destruct (lin3i24_pair.word_plain mg P q s sv R Ch WE Q Pb M) as (e & X & K). rewrite Rb in K.
   do 2 eexists. exists e. split;[exact (lin3f79_base.vobjXC_okL _ _ _ X)|]. split;[replace (q+(2*P+3+0)) with (q+2*P+3) by lia;exact K|]. intro T. rewrite frozen_view. reflexivity.
 - destruct (lin3e734_frozen.variable_B mg P q s sv R Ch WE Pb M) as (e & X & K). rewrite Rb in K.
   do 2 eexists. exists e. split;[exact (vobjXM_ok _ _ _ X)|]. split;[replace (q+(2*P+3+1)) with (q+PEof P) by (unfold PEof;lia);exact K|]. intro T. rewrite frozen_view. reflexivity.
Qed.
End Read.
End lin3ya4_miss1.

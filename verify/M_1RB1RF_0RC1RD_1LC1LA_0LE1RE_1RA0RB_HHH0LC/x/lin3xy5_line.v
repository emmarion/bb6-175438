From L3 Require lin3xu9_two lin3ya8_z_xu9_two lin3e134_tok lin3e221_blocks lin3e224_class lin3e257_budget lin3e308_gate lin3e308_test lin3e395_band lin3e787_stop lin3f27_link lin3h92_meter lin3h94_tail lin3v04_band lin3v20_room lin3v20_tail4 lin3x03_tape lin3xs6_z_x07_site lin3x07_short lin3xh4_strail lin3e134_tok.
From L3 Require Import lin3e83_law.
From Coq Require Import Znumtheory Zpow_facts.
From L3 Require Import lin3e92_inv.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e35_kap.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e221_loop lin3e227_relay lin3h05_origin lin3e137_cnt.
Import ListNotations.
From L3 Require lin3xh4_pass lin3xu9_site lin3ya8_z_xu9_route lin3ya3_z_xt6_route lin3e709_walk lin3v20_room.
Import lin3h92_meter lin3e27_geo lin3e308_gate lin3e308_test lin3e368_origin lin3e787_stop.
From L3 Require Import lin3e697_power lin3h17_e546_gate lin3h17_e546_cut lin3h68_root lin3w48_pow lin3ya0_z_w48_pow lin3w48_c_w11_tests lin3ya0_z_w48_c_w11_tests lin3y01g_cap lin3w48_c_y01g_fast lin3ya0_z_w48_c_y01g_fast lin3w48_c_y01g_num lin3ya0_z_w48_c_y01g_num.
From L3 Require lin3ya0_width.
From L3 Require Import lin3xu9_line.
From L3 Require lin3ya5_num lin3ya5_site lin3ya5_route lin3e308_factor lin3e699_pin lin3xs6_z_x07_four lin3ya7_exit lin3ya3_z_xs4_line lin3ya3_lstop lin3x07_short.
From L3 Require lin3ya5_lift lin3ya5_route lin3xw2_lift lin3xw2_quad lin3xw2_num lin3ya5_line lin3xx5_quad lin3xx5_site lin3xx5_lift lin3xy5_num.
(* lin3xy5_line: THE LINE'S STOP OVER THE WHOLE BAND, no rung strips.
   pass_site  : the walk to the line's stop with the stop test and the site's price (lin3xx5_site.quadBandO) as ARGUMENTS; the site and the landing are lin3xx5's own (its origin argument at the line).
   band_spec4, band_site: both arguments from the band 11 a <= 75 Y, 5 Y < a, Y = 1021*256*1021*measuredL (lin3xy5_num.drop_exactL).
   band_pass, band_exit : LinePass and lineExit from the band. *)
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque balanceAt.
Local Open Scope nat_scope.
Local Notation lastTurnL := lin3h92_meter.lastTurnL.
Local Open Scope nat_scope.
Local Notation wid n := (fun FbN=>lin3e395_band.initial_width (S n) FbN).
Section Short.
Variable n:nat.
Local Notation ka := (level n).
Local Notation QL := (lastTurnL ka).
Local Notation kk := (lin3h05_origin.pairsO true QL).
Local Notation jj := (lin3e227_relay.nextEight (lin3h05_origin.indexO true QL+8)).
Local Notation dd := (lin3e227_relay.twoExtra (S (S (lin3h05_origin.countO true QL)))).
Local Notation hh := (S (S kk)).
Local Notation u2 := (lin3h94_tail.turnsLeftO true (S n) (S (S kk))).
Local Notation u4 := (lin3h94_tail.turnsLeftO true (S n) (S (S (S (S kk))))).
Local Notation lineSide := (lin3ya5_line.lineSide n).
Local Notation qeQuad := (lin3ya5_line.qeQuad n).
Theorem pass_site : ka mod 4=1 -> 9<=ka -> lin3h05_origin.first_dateO true ka<=QL -> lin3e787_stop.stopSpec ka jj dd lin3e787_stop.MergeFour -> lin3xx5_site.quadBandO lineSide n true QL ->
 lin3xs6_z_x07_site.passF n (wid n) lin3f27_link.FV qeQuad.
Proof.
 intros Irr K9 FD Test Band FbN Rr c Bs.
 assert (K:7<=ka) by (clear - K9;lia).
 destruct (lin3v20_room.stop_room n Irr K9) as (Ev & Lc & Count & Room2 & Fit & _).
 destruct (lin3xx5_site.any_line true n FbN lineSide QL Rr c FD Room2 Fit Test Band Bs)
   as (v & vs & g & p & rest & G0 & Rt & mid & Run & Pay & Bv & Rear & RP & RN & At).
 pose proof (lin3xs6_z_x07_four.turns_four n Irr K9) as U4.
 assert (N0:2*S (S (S (S kk)))+4<=cntA (S n) true) by (clear - Room2;lia).
 assert (Eu:u2=u4+2).
 { destruct (lin3h94_tail.turns_specO true (S n) _ N0) as (_ & L4).
   destruct (lin3h94_tail.turns_specO true (S n) (S (S kk)) ltac:(clear - Room2;lia)) as (_ & L2).
   rewrite Lc in L2,L4. clear - L2 L4 U4. lia. }
 pose proof (lin3xx5_quad.quad_land_anym true n (lin3ya3_z_xt6_route.route_even true n Ev Lc) FbN QL v vs g p rest G0 Rt Rr) as T. cbv zeta in T.
 specialize (T FD Room2 Test U4 Pay Bv Rear RP RN).
 destruct (T mid At) as (dst & Run2 & Md).
 assert (W:lin3ya5_route.quadW (lin3ya3_z_xt6_route.route_even true n Ev Lc) u4 (S (S dd))=qeQuad+1).
 { unfold lin3ya5_route.quadW,lin3ya5_route.sideR,lin3ya3_z_xt6_route.route_even,lin3ya5_line.qeQuad,lin3x07_short.qeShort. cbn [lin3ya3_z_xt6_route.rt_w lin3ya3_z_xt6_route.rt_f lin3ya3_z_xt6_route.rt_x]. unfold lin3h94_tail.tailSeedO.
   rewrite Ev,Lc,Eu. fold (lin3ya5_line.lineSide n). rewrite Nat.mul_add_distr_r. generalize (u4*(PK ka+3)). generalize dd. clear. intros. destruct lineSide;lia. }
 unfold lin3ya5_route.quadP in Md. rewrite W in Md.
 exists dst. exists 3. split;[exact (progress_trans _ _ _ _ Run Run2)|]. split;[left;reflexivity|].
 change (lin3x03_tape.slack lin3f27_link.FV) with 1.
 exact Md.
Qed.
Local Notation Band := (lin3xy5_num.exactBand (2^pK ka) (1021*256*1021*lin3h92_meter.measuredL ka QL)%Z).
Lemma line_dates : jj=17+8*(QL+2) /\ dd=2+2*(QL+2).
Proof. unfold lin3e227_relay.nextEight,lin3e227_relay.twoExtra,lin3h05_origin.indexO,lin3h05_origin.countO. cbn [lin3e368_origin.origin]. clear. lia. Qed.
Lemma band_spec4 : 9<=ka -> lin3h05_origin.first_dateO true ka<=QL -> Band -> lin3e787_stop.stopSpec ka jj dd lin3e787_stop.MergeFour.
Proof.
 intros K FD (Lo & Hi). pose proof (lin3ya5_line.date_large n FD) as LE.
 destruct (lin3e308_factor.four_amounts ka jj dd ltac:(clear - K;lia) LE) as (A2 & A4 & A6 & _).
 pose proof (lin3e308_test.four_valid _ _ _ LE) as V.
 assert (U:lin3e308_gate.amount ka jj dd=lin3h92_meter.measuredL ka QL) by (rewrite (proj1 line_dates),(proj2 line_dates);exact (lin3h92_meter.meter_formulaL ka (QL+2))).
 rewrite <-U in Lo,Hi. clear U.
 assert (P:(0<2^pK ka)%Z) by (apply Z.pow_pos_nonneg;unfold pK;clear;lia).
 cbv beta iota zeta delta [lin3e787_stop.stopSpec lin3e699_pin.fourthFailure].
 rewrite (lin3e308_gate.merge_amount ka jj dd ltac:(clear - K;lia) (V jj dd ltac:(clear;lia))).
 rewrite (lin3e308_gate.merge_amount ka (jj+2) (S dd) ltac:(clear - K;lia) (V (jj+2) (S dd) ltac:(clear;lia))).
 rewrite (lin3e308_gate.merge_amount ka (jj+6) (S (S dd)) ltac:(clear - K;lia) (V (jj+6) (S (S dd)) ltac:(clear;lia))).
 rewrite (lin3e787_stop.crossing_amount ka (jj+4) (S dd) ltac:(clear - K;lia) (V (jj+4) (S dd) ltac:(clear;lia))).
 rewrite (lin3e787_stop.crossing_amount ka (jj+6) (S (S dd)) ltac:(clear - K;lia) (V (jj+6) (S (S dd)) ltac:(clear;lia))).
 rewrite A2,A4,A6. clear - Lo Hi P. generalize dependent (2^pK ka)%Z. generalize (lin3e308_gate.amount ka jj dd). intros. lia.
Qed.
Lemma band_site : 9<=ka -> lin3h05_origin.first_dateO true ka<=QL -> Band -> lin3xx5_site.quadBandO lineSide n true QL.
Proof.
 intros K9 FD B. pose proof (band_spec4 K9 FD B) as Sp. pose proof (lin3ya5_line.date_large n FD) as LE.
 unfold lin3xx5_site.quadBandO. cbv zeta. rewrite (proj1 line_dates),(proj2 line_dates) in *.
 exact (lin3xy5_num.drop_exactL lineSide ka QL K9 LE Sp B).
Qed.
Theorem band_passF : ka mod 4=1 -> 9<=ka -> lin3h05_origin.first_dateO true ka<=QL -> Band -> lin3xs6_z_x07_site.passF n (wid n) lin3f27_link.FV qeQuad.
Proof. intros Irr K9 FD B. exact (pass_site Irr K9 FD (band_spec4 K9 FD B) (band_site K9 FD B)). Qed.
Theorem band_pass : ka mod 4=1 -> 9<=ka -> lin3h05_origin.first_dateO true ka<=QL -> Band -> @lin3ya3_z_xs4_line.LinePass n.
Proof.
 intros Irr K9 FD B. do 2 eexists. split;[exact (band_passF Irr K9 FD B)|]. unfold lin3ya5_line.qeQuad. destruct (lin3ya5_line.lineSide n);lia.
Qed.
Theorem band_exit : ka mod 4=1 -> 9<=ka -> lin3h05_origin.first_dateO true ka<=QL -> Band -> lin3ya7_exit.lineExit n (S QL) lin3f27_link.FE qeQuad.
Proof. intros Irr K9 FD B. exact (lin3ya7_exit.exit_pass n ltac:(lia) _ _ (band_passF Irr K9 FD B)). Qed.
End Short.

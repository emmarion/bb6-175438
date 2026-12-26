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
From L3 Require lin3yb2_high lin3yb3_reg lin3yb3_kid lin3yb3_line lin3xw6c_site lin3xw6c_stop lin3xw6_stop lin3ya4_rear0 lin3ya4_rear4 lin3ya9_lkid lin3ya8_z_xu6_kid lin3xs4_kid lin3xj2_pass.
(* lin3yb3_cover: NO CROSSTWO AND NO CROSSFOUR GAP ON ANY ROUTE.  A = 2^pK k, w = 1021 y (CrossTwo), 1021*256*1021 y (CrossFour), y = measured or measuredL of the last turn.
   crossBand k w : 60 w < 13 A, A <= 5 w (60/13 < R <= 5).  It is cut at 75/16: below, the late law with lin3yb2_high.chain_lands; above, the cascade of lin3yb3_*; 16 A = 75 w is impossible (lin3yb2_high.no_edge).
   two_regA, two_kidA, two_lineA;  four_regA, four_kidA, four_lineA : crossBand -> the stop (StopOK; StopM and RearStop together; LinePass).
   gap_*  : every older gap of the two stops implies the stop: GAP_two, GAP_two_chain, GAP_two_high, GAP_four, GAP_four_low, GAP_four_chain, GAP_four_high; KID_two; LINE_two, _chain, _high; LINE_four, _low, _chain, _high.
   stop_cover9 (pinch, fold), kid_cover9 and rear_cover9 (child), line_stop9, line_kinds9, line_off_gaps9 (line): what is left is MergeFour in a strip, the marker's toll, the line's lean band.
   StopM and RearStop say nothing without the root they are read at.  Exact integers, no test, no number width, no level cap.  Not a statement that the machine never halts. *)
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Notation pK := lin3e83_law.pK.
Local Notation lastTurn := lin3e699_guard.lastTurn.
Local Notation measured := lin3e699_pin.measured.
Local Notation PKK k := (lin3e35_kap.PK k).
Local Notation StopN := lin3ya8_z_xv1_cover.StopAt.
Local Notation StopM := lin3ya8_z_xu1_kid.StopM.
Local Notation RearStop := lin3ya4_rear0.RearStop.
Local Notation LinePass := lin3ya3_z_xs4_line.LinePass.
Local Notation xx k := (1021*measured k (lastTurn k))%Z.
Local Notation ww k := (1021*256*1021*measured k (lastTurn k))%Z.
Local Notation xl k := (1021*measuredL k (lastTurnL k))%Z.
Local Notation wl k := (266864896*measuredL k (lastTurnL k))%Z.
Local Opaque lin3e699_guard.lastTurn lin3e699_pin.measured lin3e83_law.pK Yq lin3e35_kap.P0K lastTurnL measuredL.
Definition crossBand (k:nat) (w:Z) : Prop := (60*w<13*2^pK k /\ 2^pK k<=5*w)%Z.
Lemma low_in k w : lowBand k w -> crossBand k w.
Proof. intros (H1 & H2). split;[exact H1|]. pose proof (pow_pos k). lia. Qed.
Lemma high_in k w : lin3yb2_high.highGap k w -> crossBand k w.
Proof. intros (H1 & H2). pose proof (pow_pos k). unfold crossBand. lia. Qed.
Lemma band_cut k y : crossBand k y -> (lowBand k y /\ (16*2^pK k<=75*y)%Z) \/ (75*y<16*2^pK k /\ 2^pK k<=5*y)%Z.
Proof.
 intros (H1 & H2). pose proof (pow_pos k) as A0. destruct (Z_lt_le_dec (75*y) (16*2^pK k)) as [L|L];[right;exact (conj L H2)|left].
 split;[split;[exact H1|clear -L A0;lia]|exact L].
Qed.
Lemma band_two k : crossBand k (xx k) -> lin3e787_stop.chooseStop k (lastTurn k)=lin3e787_stop.CrossTwo.
Proof.
 intros (H1 & H2). pose proof (pow_pos k) as A0. unfold lin3e787_stop.chooseStop. cbv zeta. revert H1 H2 A0. generalize (measured k (lastTurn k)) (2^pK k)%Z. clear. intros y a H1 H2 A0.
 match goal with |- context [(?x <=? ?y)%Z] => destruct (Z.leb_spec x y);[lia|] end.
 match goal with |- context [(?x <=? ?y)%Z] => destruct (Z.leb_spec x y);[reflexivity|lia] end.
Qed.
Lemma band_four k : crossBand k (ww k) -> lin3e787_stop.chooseStop k (lastTurn k)=lin3e787_stop.CrossFour.
Proof.
 intros (H1 & H2). pose proof (pow_pos k) as A0. unfold lin3e787_stop.chooseStop. cbv zeta. revert H1 H2 A0. generalize (measured k (lastTurn k)) (2^pK k)%Z. clear. intros y a H1 H2 A0.
 do 4 (match goal with |- context [(?x <=? ?y)%Z] => destruct (Z.leb_spec x y);[lia|] end).
 match goal with |- context [(?x <=? ?y)%Z] => destruct (Z.leb_spec x y);[reflexivity|lia] end.
Qed.
(* a chain gap at or above 16 A <= 75 w does not exist *)
Lemma no_chain k w (P:Prop) : (lin3yb2_high.highGap k w) -> (16*2^pK k<=75*w)%Z -> P.
Proof. intros (H & _) L. exfalso. lia. Qed.
(* PINCH AND FOLD *)
Section Reg.
Variables (n0 z:nat).
Local Notation n := (S n0).
Local Notation k := (level n).
Hypothesis Kz : k=z+7.
Hypothesis Z1 : 1<=z.
Hypothesis P64 : (64<=pK k)%Z.
Hypothesis Rt : k mod 4=2 \/ k mod 4=3.
Theorem two_regA : crossBand k (xx k) -> lin3ya3_z_xs4_stop.StopOK n z (S (lastTurn k)).
Proof.
 intro B. pose proof (band_two k B) as St. destruct (band_cut k _ B) as [(L & Hi)|H].
 - destruct (two_reg_or_chain n0 z Kz Z1 P64 Rt L) as [S|G];[exact S|]. exact (no_chain k _ _ (lin3yb2_high.gap_two_high k ltac:(clear -Kz;lia) G) Hi).
 - destruct Rt as [M|M];[exact (lin3yb3_reg.two_high_pinch n0 z Kz Z1 M St H)|exact (lin3yb3_reg.two_high_fold n0 z Kz Z1 M St H)].
Qed.
Theorem four_regA : crossBand k (ww k) -> lin3ya3_z_xs4_stop.StopOK n z (S (lastTurn k)).
Proof.
 intro B. pose proof (band_four k B) as St. apply lin3ya1_open.stop_new. destruct (band_cut k _ B) as [(L & Hi)|H].
 - destruct (chain_dec k (lin3xv3_cover.lateT k) (lin3xs4_stop.StopOK n z (S (lastTurn k)))) as [S|F];[|exact S|exact (no_chain k _ _ (lin3yb2_high.gap_four_high k ltac:(clear -Kz;lia) (conj L F)) Hi)].
   intros e0 es W. destruct Rt as [M|M];[exact (lin3xw6_stop.chain_pinch n0 z e0 es Kz Z1 St (proj1 L) W M)|exact (lin3xw6_stop.chain_fold n0 z e0 es Kz Z1 St (proj1 L) W M)].
 - destruct Rt as [M|M];[exact (lin3xw6c_stop.four_high_pinch n0 z Kz Z1 P64 St H M)|exact (lin3xw6c_stop.four_high_fold n0 z Kz Z1 P64 St H M)].
Qed.
Theorem gap_two : GAP_two k -> StopN n z.                                          Proof. intros (H & _). left. exact (two_regA (low_in k _ H)). Qed.
Theorem gap_two_chain : GAP_two_chain k -> StopN n z.                              Proof. intros (H & _). left. exact (two_regA (low_in k _ H)). Qed.
Theorem gap_two_highC : lin3yb2_high.GAP_two_high k -> StopN n z.                  Proof. intro H. left. exact (two_regA (high_in k _ H)). Qed.
Theorem gap_four : GAP_four k -> StopN n z.                                        Proof. intro H. left. exact (four_regA H). Qed.
Theorem gap_four_low : lin3xv3_cover.GAP_four_low k -> StopN n z.                  Proof. intro H. left. exact (four_regA (low_in k _ H)). Qed.
Theorem gap_four_chain : lin3xw6_cover.GAP_four_chain k -> StopN n z.              Proof. intros (H & _). exact (gap_four_low H). Qed.
Theorem gap_four_highC : lin3xw6b_cover.GAP_four_high k -> StopN n z.              Proof. intro H. left. exact (four_regA (high_in k _ H)). Qed.
Theorem stop_cover9 : StopN n z \/ GAP_merge_four k \/ lin3xv1_next.NEXT_merge_four_odd n.
Proof. pose proof (lin3yb2_high.stop_cover8 n0 z Kz Z1 P64 Rt) as C. cbv zeta in C. pose proof gap_two_highC as F. pose proof gap_four_highC as G. tauto. Qed.
End Reg.
(* THE CHILD *)
Section Kid.
Variables (n z:nat).
Local Notation k := (level n).
Local Notation q := (lastTurn k).
Hypothesis Kz : k=z+7.
Hypothesis K4 : k mod 4=0.
Hypothesis P64 : (64<=pK k)%Z.
Definition KidBoth : Prop := exists hh cb,StopM n hh cb /\ RearStop n hh cb.
Theorem two_kidA : crossBand k (xx k) -> KidBoth.
Proof.
 intro B. pose proof (band_two k B) as St. assert (K:7<=k) by (clear -Kz;lia). destruct (band_cut k _ B) as [(L & Hi)|H].
 - destruct (chain_dec k (twoT k) KidBoth) as [S|F];[|exact S|exact (no_chain k _ _ (lin3yb2_high.gap_two_high k K (conj L F)) Hi)].
   intros e0 es W. do 2 eexists. split;[exact (lin3yb2_kid.two_kid n z e0 es Kz K4 W St (proj1 L) P64)|exact (lin3yb2_kid.two_rear n z e0 es Kz K4 W St (proj1 L) P64)].
 - do 2 eexists. split;[exact (lin3yb3_kid.two_kidH n z Kz K4 P64 St H)|exact (lin3yb3_kid.two_rearH n z Kz K4 P64 St H)].
Qed.
Theorem four_kidA : crossBand k (ww k) -> KidBoth.
Proof.
 intro B. pose proof (band_four k B) as St. assert (K:7<=k) by (clear -Kz;lia). destruct (band_cut k _ B) as [(L & Hi)|H].
 - destruct (chain_dec k (lin3xv3_cover.lateT k) KidBoth) as [S|F];[|exact S|exact (no_chain k _ _ (lin3yb2_high.gap_four_high k K (conj L F)) Hi)].
   intros e0 es W. do 2 eexists. split;[exact (lin3ya9_lkid.late_kid n z e0 es Kz K4 W St (proj1 L) P64)|].
   exact (lin3ya4_rear4.rear_exitS n z Kz P64 (lin3ya9_lkid.lateKid n e0 es) _ _ (lin3xs4_kid.sizes_of n lin3y03_num.Four K) (le_n _) (lin3ya8_z_xu6_kid.four_turns n z Kz) (lin3ya9_lkid.late_exit_kid n z e0 es Kz K4 W)
     (fun rear c Site=>lin3ya9_lkid.late_site n z e0 es Kz K4 W St (proj1 L) rear c Site)).
 - do 2 eexists. split;[exact (lin3yb3_kid.four_kidH n z Kz K4 P64 St H)|exact (lin3yb3_kid.four_rearH n z Kz K4 P64 St H)].
Qed.
Theorem kid_two : KID_two k -> KidBoth.                                            Proof. intro H. exact (two_kidA (low_in k _ H)). Qed.
Theorem kid_two_high : lin3yb2_high.GAP_two_high k -> KidBoth.                     Proof. intro H. exact (two_kidA (high_in k _ H)). Qed.
Theorem kid_four_low : lin3xv3_cover.GAP_four_low k -> KidBoth.                    Proof. intro H. exact (four_kidA (low_in k _ H)). Qed.
Theorem kid_four_chain : lin3xw6_cover.GAP_four_chain k -> KidBoth.                Proof. intros (H & _). exact (kid_four_low H). Qed.
Theorem kid_four_high : lin3xw6b_cover.GAP_four_high k -> KidBoth.                 Proof. intro H. exact (four_kidA (high_in k _ H)). Qed.
Lemma both_m : KidBoth -> exists hh cb,StopM n hh cb.                              Proof. intros (h & c & H & _). exists h,c. exact H. Qed.
Lemma both_r : KidBoth -> exists hh cb,RearStop n hh cb.                           Proof. intros (h & c & _ & H). exists h,c. exact H. Qed.
Theorem kid_cover9 : (exists hh cb,StopM n hh cb) \/ (KID_merge_four k /\ lin3ya5_cover.quadLeft k) \/ KID_toll k.
Proof. pose proof (lin3yb2_high.kid_cover_high n z Kz K4 P64) as C. cbv zeta in C. pose proof (fun H=>both_m (kid_two_high H)) as F. pose proof (fun H=>both_m (kid_four_high H)) as G. tauto. Qed.
Theorem rear_cover9 : (exists hh cb,RearStop n hh cb) \/ (KID_merge_four k /\ lin3ya5_cover.quadLeft k).
Proof.
 destruct (lin3ya4_rear4.rear_cover n z Kz K4 P64) as [H|[H|[H|H]]];[left;exact H|left;exact (both_r (kid_two H))|left;exact (both_r (four_kidA H))|right;exact H].
Qed.
End Kid.
(* THE LINE *)
Section Line.
Variable N : nat.
Local Notation k := (level N).
Hypothesis K9 : 9<=k.
Hypothesis K41 : k mod 4=1.
Local Notation LSpec := (lin3e787_stop.stopSpec k (lin3e227_relay.nextEight (lin3h05_origin.indexO true (lastTurnL k)+8)) (lin3e227_relay.twoExtra (S (S (lin3h05_origin.countO true (lastTurnL k)))))).
Lemma two_specB : crossBand k (xl k) -> LSpec lin3e787_stop.CrossTwo.
Proof.
 intros (H1 & H2). pose proof (YP N K9) as P. pose proof (lin3v20_tail4.large_line true N _ (FD N K9)) as Lg.
 set (i:=lin3e227_relay.nextEight (lin3h05_origin.indexO true (lastTurnL k)+8)) in *. set (t:=lin3e227_relay.twoExtra (S (S (lin3h05_origin.countO true (lastTurnL k))))) in *.
 assert (Ei:i=17+8*(lastTurnL k+2)) by (unfold i,lin3e227_relay.nextEight,lin3h05_origin.indexO;cbn [lin3e368_origin.origin];clear;lia).
 assert (Et:t=2+2*(lastTurnL k+2)) by (unfold t,lin3e227_relay.twoExtra,lin3h05_origin.countO;cbn [lin3e368_origin.origin];clear;lia).
 pose proof (lin3e308_test.four_valid _ _ _ Lg) as Vd.
 destruct (lin3e308_factor.four_amounts k i t ltac:(clear - K9;lia) Lg) as (B1 & _).
 assert (U:lin3e308_gate.amount k i t=measuredL k (lastTurnL k)) by (rewrite Ei,Et;exact (meter_formulaL k (lastTurnL k+2))).
 cbv beta iota zeta delta [lin3e787_stop.stopSpec].
 rewrite (lin3e787_stop.crossing_amount k i t) by (try (clear - K9;lia);apply Vd;clear;lia). rewrite (lin3e787_stop.crossing_amount k (i+2) (S t)) by (try (clear - K9;lia);apply Vd;clear;lia).
 rewrite B1,U. pose proof (pow_pos k) as A0. clear -H1 H2 P A0. generalize dependent (2^pK k)%Z. intros. lia.
Qed.
Lemma four_specB : crossBand k (wl k) -> LSpec lin3e787_stop.CrossFour.
Proof.
 intros (B1 & B2). refine (lin3xj2_pass.four_spec N ltac:(clear - K9;lia) (FD N K9) (YP N K9) _ _);pose proof (YP N K9) as P;revert P B1 B2;generalize (measuredL k (lastTurnL k)) (2^pK k)%Z;clear;intros;lia.
Qed.
Theorem two_lineA : crossBand k (xl k) -> LinePass N.
Proof.
 intro B. pose proof (two_specB B) as St. destruct (band_cut k _ B) as [(L & Hi)|H].
 - destruct (line_two_or_chain N K9 K41 L) as [S|G];[exact S|]. exact (no_chain k _ _ (lin3yb2_high.line_two_high N K9 K41 G) Hi).
 - exact (lin3yb3_line.line_two_highP N K9 K41 (FD N K9) St H).
Qed.
Theorem four_lineA : crossBand k (wl k) -> LinePass N.
Proof.
 intro B. pose proof (four_specB B) as St. destruct (band_cut k _ B) as [(L & Hi)|H].
 - destruct (line_low_or_chain N K9 K41 L) as [S|G];[exact S|]. exact (no_chain k _ _ (lin3yb2_high.line_four_high N K9 K41 G) Hi).
 - exact (lin3yb3_line.line_four_highP N K9 K41 (FD N K9) St H).
Qed.
Theorem line_two : LINE_two k -> LinePass N.                                       Proof. intro H. exact (two_lineA (low_in k _ H)). Qed.
Theorem line_two_chain : LINE_two_chain k -> LinePass N.                           Proof. intros (H & _). exact (two_lineA (low_in k _ H)). Qed.
Theorem line_two_highC : lin3yb2_high.LINE_two_high k -> LinePass N.               Proof. intro H. exact (two_lineA (high_in k _ H)). Qed.
Theorem line_four : LINE_four k -> LinePass N.                                     Proof. intro H. destruct (four_or_low N K9 K41 H) as [S|S];[exact S|exact (four_lineA (low_in k _ S))]. Qed.
Theorem line_four_low : LINE_four_low k -> LinePass N.                             Proof. intro H. exact (four_lineA (low_in k _ H)). Qed.
Theorem line_four_chain : LINE_four_chain k -> LinePass N.                         Proof. intros (H & _). exact (line_four_low H). Qed.
Theorem line_four_highC : lin3yb2_high.LINE_four_high k -> LinePass N.             Proof. intro H. exact (four_lineA (high_in k _ H)). Qed.
Theorem line_stop9 : LineGood N \/ LINE_quad k \/ LINE_lean k.
Proof. pose proof (lin3yb2_high.line_stop_high N K9 K41) as C. pose proof line_two_highC as F. pose proof line_four_highC as G. unfold LineGood in *. tauto. Qed.
Theorem line_kinds9 : lin3ya3_lstop.LineStopAt N \/ LINE_quad k.
Proof.
 pose proof (lin3yb2_high.line_kinds_high N K9 K41) as C. pose proof line_two_highC as F. pose proof line_four_highC as G.
 assert (Ps:LinePass N -> lin3ya3_lstop.LineStopAt N) by (intro H;exists lin3ya3_lstop.KPass;exact H). tauto.
Qed.
End Line.
Definition lineGap9 (k:nat) : Prop := LINE_quad k \/ LINE_lean k.
Theorem line_off_gaps9 GT k : 9<=k -> k mod 4=1 -> lineRests GT k -> lin3ex1_levels.stepAt k \/ lineGap9 k \/ GT k.
Proof.
 intros K M (P & L & G). assert (E:level (k-4)=k) by (unfold level;lia).
 pose proof (line_stop9 (k-4) ltac:(rewrite E;exact K) ltac:(rewrite E;exact M)) as C. rewrite E in C. unfold LineGood in C.
 assert (S:lin3ya7_rest.stepFrom (k-4) -> lin3ex1_levels.stepAt k) by (intro H;exact (lin3ya1_cond.line_stepAt k K M H)). unfold lineGap9. tauto.
Qed.

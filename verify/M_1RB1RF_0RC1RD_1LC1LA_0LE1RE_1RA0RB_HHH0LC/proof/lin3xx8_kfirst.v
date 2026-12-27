From L3 Require Import b2_to_e25_far2 e101_to_e121_lev e105_to_e707_train e110_to_h08_path e17_to_f74_low e184_to_e227_upper e202_to_i05_turn
 e20_to_ex5_tie e232_to_e493_land e259_to_i38_budget e331_pack_to_pack e33_to_e115_p10 e343_to_e695_law e445_to_i49_final e448_to_f23_slots
 e450_to_xi2_site e477_to_f03_head e491_to_e706_join e499_to_e512_hit e650_to_xv4_visit e674_to_i47_put e678_to_e716_rear e679_to_e695_base
 e697_to_h22_four e702_to_xs8_enter e708_to_x04_series e714_to_x04_gap e715_to_v19_ctwo e725_space_to_space e74_to_e196_spill e774_to_xf2_cut
 e83_to_e89_tokj e84_to_e714_step ex4_to_xf1_pass ex4_to_xt6_kid f11_to_f80_f12_child f14_to_v07_marg i03_to_zf0_contact i04_to_v06_grow
 i04_to_w08_occ i12_to_w12_guards v19_to_w37_seed w14_to_x04_exits w14_to_xf5_mark w27_to_xt0_tall xp0_to_xt6_three.
(* The full merge, 75/11 < R <= 160, over a first root, with the gap saved or not. The only premise on the price V of marker 0 at the date S (lastTurn k)
   is AP P < V. The visit there is read by lin3xf5_read.gone_zeroL (marker 0 over AP, toll paid or not). *)
From BusyCoq Require BB62 TM.
From L3 Require lin3e27_geo lin3xf5_read lin3e9_unit.
From L3 Require Import lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3r_rules.
Import lin3r_rules lin3b2_rle lin3e20_zone.
From Coq Require Import List Arith Lia NArith ZArith Bool.
From L3 Require lin3e108_l1s lin3e35_kap lin3e705_end lin3e213_train lin3e93_sweep lin3e41_tow.
Import lin3e671_law lin3e712_rest lin3e108_l1s lin3e137_cnt lin3e223_place lin3e35_kap lin3e700_space lin3e91_chain lin3e699_guard lin3e705_end
 lin3e706_single lin3e706_join lin3e709_walk lin3e331_unit lin3f02_site lin3e112_join lin3f10_guard lin3e714_reserve lin3e213_train lin3e659_bound
 lin3e716_iter lin3e719_rewind lin3e504_hist lin3e714_train lin3e707_token lin3e716_rear lin3e715_saved lin3f16_older lin3f17_row lin3e93_sweep
 lin3v19_hbot lin3x04_pass lin3e37_lean lin3e96_ind lin3h96_series lin3e41_tow lin3e573_order.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured rearAfter lin3e653_start.horizonX lin3e786_fields.rootBottom
 lin3e786_switch.secondOut previousGaps lastTurn lin3e671_law.rootDate wideMarker cntA lin3e573_order.valueAt lin3e227_upper.tollL.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation lowD := lin3e257_measured.lowD.
Local Notation due := lin3e504_hist.due.
Local Notation tailPairs := lin3e705_gate.tailPairs.
Local Notation tailWait := lin3e705_gate.tailWait.
Local Notation tailBase := lin3e705_gate.tailBase.
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation tollL := lin3e227_upper.tollL.
Local Notation dP := lin3e41_tow.dP.
Section Child.
Variables (n z:nat).
Local Notation k := (level n).
Local Notation q := (lastTurn k).
Local Notation C := (rootDate k).
Local Notation d := (lowD k 3).
Local Notation r := (due k 0).
Local Notation P := (upperP k).
Hypothesis Ek : k=z+7.
Hypothesis K4 : k mod 4=0.
Hypothesis P64 : (64<=lin3e83_law.pK k)%Z.
Hypothesis W : lin3xs8_band.fullFour k q.
Hypothesis Ap : (lin3e9_unit.AP P<valueAt d r (S q) 0)%Z.
Hypothesis Rm : 2*(18+4*q)+12<=cntA (S n) false.
Hypothesis U4 : 4<=turnsLeft (S n) (tailPairs q).
Hypothesis Cq : C<q.
Hypothesis Big : 2*(8*k+64)<=C.
Lemma K7c : 7<=k. Proof. clear - Ek. lia. Qed.
Lemma goneC : wideMarker d r (S q)=0.
Proof. apply lin3x92_cap.marker_gone. rewrite (lin3i08_join.root_scale k). exact Ap. Qed.
Lemma gapsC : previousGaps k (S q)=[].
Proof.
 destruct (lin3e715_saved.saved_gaps k (S q) (PeanoNat.Nat.lt_le_incl _ _ K7c)) as (Len & _). cbv zeta in Len. rewrite goneC in Len.
 destruct (previousGaps k (S q));[reflexivity|cbn in Len;clear - Len;lia].
Qed.
Theorem full_first_rear U Fb g : (L6K k<=g)%N -> (Z.of_N g<=64*p4 P)%Z -> lin3e695_law.rootFirst k C ->
 exists e y obj len,
  lin3f79_base.StepOKL (scE (S n) Fb) obj len e /\ lin3xs9_part.rootArrive k y e /\
  turnsLeft (S n) (18+4*q)*(PK k+3)+S (q-C)*(P+3)+(PK k+4)<=y /\
  y<=turnsLeft (S n) (18+4*q)*(PK k+3)+S (q-C)*(P+3)+(PK k+4)+3+2*P0K k /\
  incoming (S n) (tailSeed (S n)+1) (trlG k g (finalPlan n (tailPairs q))) (rearRuns n (tailPairs q) (tailBase k q) (tailWait q) g
   (trailRuns (previousGaps k (S q)) (putRear d r (S q) (wideMarker d r q) (rearAfter d r C (lin3e259_index.markerAt 2 C) (S (q-C)) (lin3e786_fields.rootBottom k U))))) 0inf=obj (den (lin3e786_fields.rootBottom k U) 0inf).
Proof.
 intros Pay Cap First. pose proof K7c as K7. pose proof (lin3w23_marker.last_marker k (PeanoNat.Nat.lt_le_incl _ _ K7) P64) as Lm.
 destruct (lin3w14_rewind.root_sweep k K7 Lm First) as (Lt & Mb & _ & _ & _ & _ & Sw).
 set (base:=lin3e786_fields.rootBottom k U) in *. set (m:=lin3e259_index.markerAt 2 C) in *.
 destruct (lin3w37_stop.four_turns n Rm) as (E4 & Qs). rewrite E4.
 destruct (lin3xs8_series.full_series n q g (room_to_cross n (PeanoNat.Nat.lt_le_incl _ _ K7)) Rm (lin3xs8_band.chooses_full k q (PeanoNat.Nat.lt_le_incl _ _ K7) W) Pay) as (Ser & T1 & Sm & _ & A4 & Xa & N0).
 rewrite gapsC.
 destruct (lin3xs8_wroute.kid_entered n (tailPairs q) (tailBase k q) (tailWait q) g
   (trailRuns [] (putRear d r (S q) (wideMarker d r q) (rearAfter d r C (lin3e259_index.markerAt 2 C) (S (q-C)) (lin3e786_fields.rootBottom k U)))) Fb K7 K4 A4 Xa N0 Ser T1 U4 Sm Pay Cap)
   as (e0 & w & c & o1 & l1 & Run & Mg & Cc & Sz & I).
 set (v:=turnsLeft (S n) (tailPairs q)) in *. set (P1:=upperP k) in *. set (b:=lastSide false v) in *.
 pose proof (turns_small n (tailPairs q)) as U1. fold v in U1.
 destruct (lin3e707_token.large_scale k ltac:(clear - K7;lia)) as (Bg & _).
 pose proof (lin3w23_marker.last_marker k (PeanoNat.Nat.lt_le_incl _ _ K7) P64) as Lq.
 set (L:=wideMarker d r q) in *.
 pose proof (lin3v06_grow.wide_le d r q) as Oc. fold L in Oc.
 assert (Q2:q/2<=q) by (apply Nat.Div0.div_le_upper_bound;lia).
 assert (EK:PK k=2*P0K k+2) by reflexivity.
 assert (EP:P1=4*PK k+8) by (change P1 with (Pnx (PK k));unfold Pnx;clear;lia).
 assert (EL:limit P1=(4*P1+16)*(4*P1+16)) by (unfold limit;apply Nat.pow_2_r).
 pose proof (Nat.mul_le_mono_r _ _ (PK k+3) U1) as M1.
 assert (Tq:S (S (q-C))<=P0K k+1) by (clear - Lt Qs;lia).
 pose proof (Nat.mul_le_mono_r _ _ (P1+3) Tq) as M2. rewrite (Nat.mul_succ_l (S (q-C))) in M2.
 assert (Sq:P0K k*(PK k+3)=2*(P0K k*P0K k)+5*P0K k) by (rewrite EK;clear;lia).
 assert (Sq2:(P0K k+1)*(P1+3)=8*(P0K k*P0K k)+27*P0K k+19) by (rewrite EP,EK;clear;lia).
 assert (Sq3:(4*P1+16)*(4*P1+16)=1024*(P0K k*P0K k)+5*(1024*P0K k)+80*80) by (rewrite EP,EK;clear;lia).
 rewrite Sq in M1. rewrite Sq2 in M2. rewrite Sq3 in EL.
 assert (Mu4:4*(PK k+3)<=v*(PK k+3)) by (apply Nat.mul_le_mono_r;exact U4).
 assert (Tw:tailWait q=2*q+9) by (unfold lin3e705_gate.tailWait;clear;lia). rewrite Tw in Sz.
 assert (P128:128<=P1) by (rewrite EP,EK;clear - Bg;lia).
 assert (Lq2:L<=q) by (clear - Oc Q2;lia).
 pose proof (lin3i08_join.root_scale k) as Ed. fold P1 in Ed.
 destruct (lin3xe9_pass.last_rows k (PeanoNat.Nat.lt_le_incl _ _ K7) Cq) as (_ & _ & _ & _ & _ & Di).
 pose proof (lin3xf5_mark.last_two k (PeanoNat.Nat.lt_le_incl _ _ K7) P64 ltac:(clear - Cq Big;lia)) as Lq1. fold L in Lq1.
 destruct (lin3h95_scale.root_lean d r k C (PeanoNat.Nat.lt_le_incl _ _ K7) eq_refl eq_refl eq_refl (lin3i49_form.plain_root k (PeanoNat.Nat.lt_le_incl _ _ K7)) (proj2 (lin3e669_origin.bottom_ready k (PeanoNat.Nat.lt_le_incl _ _ K7))) Big) as (Cl & _ & Mid0 & Lean0).
 pose proof (lin3xs8_fee.fee_cap6 k (PeanoNat.Nat.lt_le_incl _ _ K7) P64 ltac:(pose proof W as W1;unfold lin3xs8_band.fullFour in W1;cbv zeta in W1;clear - W1;lia)) as Fc.
 pose proof (lin3i49_form.plain_root k (PeanoNat.Nat.lt_le_incl _ _ K7)) as Pr.
 assert (Q64:64<=w) by (clear - Sz Mu4 EK Bg;destruct b;lia).
 assert (Lim:w+P1+4+L<=limit P1) by (rewrite EL,EP;clear -Sz M1 Lq2 Qs EK;destruct b;(clear - EK L Lq2 M1 Qs Sz v; lia)).
 assert (Fee:(tollL (dP d)<=valueAt d r (S q) 0)%Z -> lin3e717_paid.endBounds (dP d) (w+dP d+1) (Z.to_N (valueAt d r (S q) 0-tollL (dP d)))).
 { intro Toll0. apply (lin3x92_scan.zero_fee d r C (S q) _ Pr Cl ltac:(clear - Cq;lia) ltac:(clear;lia));[rewrite Ed;clear - Lim;lia|exact goneC|exact Toll0|rewrite Ed;exact Fc]. }
 assert (M19:rowAt 19 (dP d) b w c e0).
 { rewrite Ed. pose proof (big_price P1 P128) as Y64. unfold rowAt.
   destruct b;exact (lin3i06_rear.margin_mono 18 19 (p4 P1) _ _ _ _ _ ltac:((clear; lia)) ltac:(pose proof (four_pos P1);(clear - P1 Y64; lia)) Mg). }
 destruct (lin3xf5_read.gone_zeroL d r C 19 b (S q) L w c e0 ltac:(clear;lia) ltac:(rewrite Ed;exact P128) (lin3e695_base.root_lined k (PeanoNat.Nat.lt_le_incl _ _ K7)) Mid0 Lean0 ltac:(clear - Cq;lia) goneC Lq1
   (lin3e725_tag.emitted_tags d r q Pr) Di Q64 ltac:(rewrite Ed;exact Lim) ltac:(rewrite Ed;exact Ap) Fee M19) as (o2 & l2 & e1 & Run2 & Rw1 & I2).
 rewrite Ed in Rw1.
 assert (Es:savedCount d r (S C) (wideMarker d r C) (q-C)=L).
 { unfold L. rewrite <-(lin3w14_rewind.saved_shift d r C m). cbn [savedCount]. f_equal. clear - Lt. lia. }
 destruct (lin3xs9_rewind.rewind_tight 19 k (q-C) false (w+P1+3+L+(if b then 1 else 0)) e1 ltac:(clear;(clear; lia)) K7 Lm First ltac:(clear - Lt;(clear - Lt; lia)) Sw
   ltac:(clear -Q64;(clear - L P1 Q64 b; lia))
   ltac:(rewrite Es;fold P1 m;rewrite EL;clear -Sz M1 M2 Mb Lq2 Qs EK EP;destruct b;(clear - EK L M1 M2 Mb P1 Qs Sz m v; lia)) Rw1)
   as (o3 & l3 & e & y & Path & Rw & Y & I3).
 rewrite Es in Y. fold P1 m in Rw,Y,I3.
 exists e,y. do 2 eexists.
 split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run2 Path))|].
 split;[exact Rw|].
 split;[rewrite Nat.mul_add_distr_r;clear -Y Sz EP;destruct b;lia|].
 split;[rewrite Nat.mul_add_distr_r;clear -Y Sz Mb Qs EP;destruct b;lia|].
 fold m base in I. rewrite I. cbn [trailRuns]. rewrite I2,I3. reflexivity.
Qed.
Theorem full_stop_any : lin3e695_law.rootFirst k C -> lin3xs9_part.stopAny n (lin3w37_stop.wideTail n) (18+4*q) (PK k+4).
Proof.
 intros First. unfold lin3xs9_part.stopAny. cbv zeta.
 intros U h a t g R Fb TD Pay. unfold lin3w37_stop.wideTail in TD. cbv zeta in TD.
 destruct TD as (-> & -> & -> & Cap & ->). split;[exact Cq|].
 assert (Seed:lin3e787_seed.seedAt k U=(C,lin3e259_index.markerAt 2 C,lin3e786_fields.rootBottom k U)).
 { unfold lin3e787_seed.seedAt. cbv zeta. destruct (lin3e787_seed.first_dec k C) as [X0|NF];[reflexivity|contradiction]. }
 unfold lin3e787_visit.lastRear. rewrite Seed. exact (full_first_rear U Fb g Pay Cap First).
Qed.
End Child.

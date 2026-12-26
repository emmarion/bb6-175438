(* lin3xs6_z_xf5_pass: lin3xf5_pass WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3xf5_pass. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3xe9_pass lin3xs6_z_xe9_pass lin3xf5_scan lin3xs6_z_xf5_scan lin3xf5_mark lin3e695_base lin3e9_unit lin3e41_tow lin3e37_lean lin3e696_return lin3e710_exact lin3e705_gate lin3e96_ind lin3w37_stop lin3xs6_z_w37_stop lin3e259_index lin3xe9_enter lin3xs6_z_xe9_enter lin3ex4_pass lin3xs6_z_ex4_pass lin3ex4_osite lin3x92_scan lin3xs6_z_x92_scan lin3x92_cap lin3x92_step lin3xs6_z_x92_step lin3v16_foldg lin3xs6_z_v16_foldg lin3v16_mfour lin3xs6_z_v16_mfour lin3w41_band lin3w41_series lin3w41_site lin3i05_law lin3i16_three lin3xs6_z_i16_three lin3i44_pass lin3xs6_z_i44_pass lin3i39_walk lin3xs6_z_i39_walk lin3x07_fcap lin3e716_rear lin3e716_iter lin3e716_turn lin3e664_solid lin3e664_prefix lin3e675_zero lin3e663_drift lin3e669_origin lin3e669_align lin3e695_low lin3e696_rise lin3w01_gen lin3x01_last lin3xs6_z_x01_last lin3i08_join lin3i49_form lin3xs6_z_i49_form lin3h95_scale lin3e725_tag lin3e717_paid lin3e727_six lin3xs6_z_e727_six lin3e573_order lin3e227_upper lin3e27_geo lin3i20_start lin3e699_pin lin3w11_size lin3xs6_z_w11_size lin3w03_size lin3xs6_z_w03_size lin3i20_start lin3w48_c_w16_fold lin3xs6_z_w48_c_w16_fold lin3b2_rle lin3e196_num lin3e196_train lin3e20_zone lin3e212_short lin3e221_loop lin3e223_place lin3e227_relay lin3e257_measured lin3e35_kap lin3e395_band lin3e456_mar lin3e504_hist lin3e56_memo lin3e659_bound lin3e671_law lin3e699_guard lin3e700_space lin3e705_end lin3e707_token lin3e712_rest lin3e714_train lin3xs6_z_e714_train lin3e715_saved lin3e72_ind lin3e787_stop lin3e83_law lin3e91_chain lin3e93_sweep lin3f01_guard lin3f01_site lin3f27_link lin3xs6_z_f27_link lin3h97_link lin3xs6_z_h97_link lin3i03_front lin3xs6_z_i03_front lin3i03_meter lin3i08_pass lin3xs6_z_i08_pass lin3i08_root lin3xs6_z_i08_root lin3i18_cap lin3i47_metfront lin3xs6_z_i47_metfront lin3r_rules lin3v04_band lin3v04_pass lin3xs6_z_v04_pass lin3v05_end lin3v05_step lin3v06_coarse lin3v08_exit lin3xs6_z_v08_exit lin3v08_fold lin3xs6_z_v08_fold lin3v08_size lin3v09_site lin3v14_cross lin3xs6_z_v14_cross lin3v14_face lin3xs6_z_v14_face lin3v14_pinchs lin3xs6_z_v14_pinchs lin3v14_twin lin3xs6_z_v14_twin lin3v15_faceg lin3xs6_z_v15_faceg lin3v15_last lin3xs6_z_v15_last lin3v15_turn lin3xs6_z_v15_turn lin3v16_cthree lin3xs6_z_v16_cthree lin3v16_four lin3xs6_z_v16_four lin3v16_modes lin3xs6_z_v16_modes lin3v21_cthree lin3xs6_z_v21_cthree lin3v21_four lin3xs6_z_v21_four lin3w23_marker lin3w24_room lin3w26_lean lin3w48_c_w16_fold lin3xs6_z_w48_c_w16_fold lin3w48_c_w20_pinch30 lin3xs6_z_w48_c_w20_pinch30 lin3w48_c_w23_pinch1 lin3xs6_z_w48_c_w23_pinch1 lin3w48_c_w24_fold lin3xs6_z_w48_c_w24_fold lin3x05_last lin3xs6_z_x05_last lin3x05_merge lin3xs6_z_x05_merge lin3x05_pass lin3xs6_z_x05_pass lin3x05_site lin3y03_num.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e20_zone lin3e659_bound lin3e93_sweep.
Import ListNotations.
From L3 Require Import lin3e221_loop lin3e223_place lin3e257_measured lin3e504_hist lin3e671_law lin3e93_sweep.
From L3 Require Import lin3e93_sweep.
From L3 Require Import lin3e91_chain lin3e699_guard lin3e700_space lin3e712_rest lin3e93_sweep.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e35_kap lin3e223_place lin3e91_chain.
Import ListNotations.
From L3 Require Import lin3e227_relay lin3e700_space lin3e93_sweep.
From L3 Require Import lin3e91_chain lin3e699_guard lin3e671_law lin3e712_rest lin3e93_sweep.
From L3 Require Import lin3e787_stop lin3e93_sweep.
From L3 Require Import lin3e223_place lin3e83_law lin3e35_kap lin3e700_space lin3e705_end lin3e91_chain lin3e787_stop lin3e93_sweep.
From L3 Require Import lin3e504_hist lin3e91_chain lin3e700_space lin3e712_rest lin3e93_sweep.
From L3 Require Import lin3e37_lean lin3e137_cnt lin3e96_ind lin3e91_chain lin3f01_trail.
From L3 Require Import lin3xf5_pass.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL.
Local Open Scope nat_scope.
Local Opaque rootDate.
Local Open Scope nat_scope.
Local Opaque lin3e669_align.rootLen lin3e594_prefix.passGaps.
Local Open Scope nat_scope.
Local Opaque lin3e696_room.lastRoom lastTurn lin3e716_iter.rearAfter lin3e716_seed.rootSeed.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque upperP.
Local Open Scope nat_scope.
Local Opaque lastTurn lin3e787_visit.lastRear previousGaps.
Local Open Scope nat_scope.
Local Opaque lin3e786_switch.secondToll lin3e787_pair.pairSite lin3e787_shift.beforeShift.
Local Open Scope nat_scope.
Local Transparent lin3e787_pair.pairSite lin3e787_shift.beforeShift.
Local Opaque lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
Local Open Scope nat_scope.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation occSite := lin3x05_site.occSite.
Local Notation occRear := lin3x05_site.occRear.
Local Open Scope nat_scope.
Local Notation tailPairs := lin3e705_gate.tailPairs.
Local Notation tailWait := lin3e705_gate.tailWait.
Local Notation tailBase := lin3e705_gate.tailBase.
Local Notation externalGap := lin3e710_exact.externalGap.
Local Notation mP n := (lin3i08_pass.startMeter (S n) (Fb1R (S n))).
Local Notation mF n := (lin3e395_band.initial_width (S n) (Fb1R (S n))).
Local Notation capOf := lin3xe9_pass.capOf.
Local Notation headOf := lin3xe9_pass.headOf.
Local Notation qeLift := lin3xe9_pass.qeLift.
Local Notation lift_entered := lin3xs6_z_xe9_pass.lift_entered.
Local Notation last_rows := lin3xe9_pass.last_rows.
Section Zero.
Variables (n0 z:nat).
Local Notation n := (S n0).
Local Notation k := (level n).
Local Notation q := (lastTurn k).
Local Notation C := (rootDate k).
Local Notation d := (lowD k 3).
Local Notation r := (lin3e504_hist.due k 0).
Local Notation P := (upperP k).
Hypothesis Kz : k=z+7.
Hypothesis Z1 : 1<=z.
Hypothesis P64 : (64<=pK k)%Z.
Hypothesis Rt : k mod 4=2 \/ k mod 4=3.
Hypothesis W : lin3w41_band.liftFour k q.
Hypothesis Ap : (lin3e9_unit.AP P<lin3e573_order.valueAt d r (S q) 0)%Z.
Hypothesis Cq : C<q.
Hypothesis Big : 2*(8*k+64)<=C.
Local Notation qeZero := lin3xe9_pass.qeZero.
Lemma K7z : 7<=k. Proof. clear - Kz. lia. Qed.
Theorem read_gone T B (src:Q*tape) : (L6K k<=externalGap k q)%N -> wideMarker d r (S q)=0 ->
 tailAt n (Lres (S n) (Fb1R (S n))) (tailPairs q) (tailBase k q) (tailWait q) (externalGap k q) T src -> T=lin3e716_rear.putRear d r (S q) (wideMarker d r q) B ->
 exists mid,src -[tm]->+ mid /\ lin3i03_meter.metAt (capOf n) (S n) (lin3xs6_z_h97_link.frontS 9 P lin3f27_link.FE (qeZero n+wideMarker d r q)) (den B) mid.
Proof.
 intros Pay J0 At ->. pose proof K7z as K.
 pose proof (lin3x01_last.wide_turns n z Kz) as [U _].
 destruct (lift_entered n _ src Rt K W (lin3w01_gen.trail_count n z Kz) ltac:(pose proof (Nat.pow_le_mono_r 4 5 (5+z) ltac:(clear;lia) ltac:(clear;lia)) as F5;change (4^5) with 1024 in F5;unfold lin3v16_mfour.uWide in *;clear - U F5;lia) Pay At)
   as (mid & b & c & Run & Q64 & En).
 pose proof (lin3xf5_mark.last_two k K P64 ltac:(clear - Cq Big;lia)) as Lq1.
 destruct (last_rows k K Cq) as (_ & _ & _ & _ & _ & Di).
 destruct (lin3h95_scale.root_lean d r k C K eq_refl eq_refl eq_refl (lin3i49_form.plain_root k K) (proj2 (lin3e669_origin.bottom_ready k K)) Big) as (Cl & _ & Mid0 & Lean0).
 pose proof (lin3x92_cap.fee_cap k K P64 ltac:(destruct W as [W1 _];clear - W1;lia)) as Fc.
 pose proof (lin3w23_marker.last_marker k K P64) as Lq.
 pose proof (lin3i08_join.root_scale k) as Ed.
 pose proof (lin3i49_form.plain_root k K) as Pr.
 destruct (lin3xs6_z_xe9_pass.size_zero n0 z Kz Z1 Rt) as (_ & Hh & (W1 & W2) & _).
 pose proof (proj2 (proj2 (proj2 (lin3xs6_z_w48_c_w16_fold.occ_sizes n z _ _ Kz Hh W1 W2)))) as Lim. unfold qeZero in Lim.
 assert (P128:128<=P).
 { pose proof (proj1 (lin3e707_token.large_scale k ltac:(clear - K;lia))) as B1. change (128<=Pnx (PK k)). unfold Pnx,PK. clear - B1. lia. }
 assert (Fee:(lin3e227_upper.tollL (lin3e41_tow.dP d)<=lin3e573_order.valueAt d r (S q) 0)%Z -> lin3e717_paid.endBounds (lin3e41_tow.dP d) (qeLift n+lin3e41_tow.dP d+1) (Z.to_N (lin3e573_order.valueAt d r (S q) 0-lin3e227_upper.tollL (lin3e41_tow.dP d)))).
 { intro Toll0. apply (lin3x92_scan.zero_fee d r C (S q) _ Pr Cl ltac:(clear - Cq;lia) ltac:(clear;lia));[rewrite Ed;clear - Lim;lia|exact J0|exact Toll0|rewrite Ed;exact Fc]. }
 unfold lin3xs6_z_i44_pass.enteredM in En.
 enough (St:exists dst,mid -[tm]->* dst /\ lin3i03_meter.metAt (capOf n) (S n) (lin3xs6_z_h97_link.frontS 9 P lin3f27_link.FE (qeZero n+wideMarker d r q)) (den B) dst)
  by (destruct St as (dst & Go & Fin);exists dst;split;[exact (progress_evstep_trans _ _ _ _ Run Go)|exact Fin]).
 refine (lin3i03_meter.met_step _ _ _ _ _ (den B) mid _ En).
 intros s E. change (upperP (S (S n)+2)) with P in E.
 assert (F0:lin3xs6_z_e727_six.funding 9 b (lin3e41_tow.dP d) (qeLift n) c s) by (rewrite Ed;destruct b;exact E).
 destruct (lin3xs6_z_xf5_scan.gone_zero d r C 9 b (S q) (wideMarker d r q) (qeLift n) c s ltac:(clear;lia) ltac:(rewrite Ed;exact P128) (lin3e695_base.root_lined k K) Mid0 Lean0 ltac:(clear - Cq;lia) J0 Lq1
   (lin3e725_tag.emitted_tags d r q Pr) Di Q64 ltac:(rewrite Ed;clear - Lim;lia) ltac:(rewrite Ed;exact Ap) Fee F0) as (o & l & e & Run0 & M0 & D0).
 exists o,l,e. split;[exact Run0|]. split;[|exact (D0 B)].
 rewrite Ed in M0. unfold qeZero. exact M0.
Qed.
Theorem gone_both : lin3xs6_z_ex4_pass.both n (capOf n) lin3f27_link.FE (qeZero n).
Proof.
 pose proof K7z as K. pose proof (lin3w01_gen.trail_count n z Kz) as Cnt.
 assert (J0:wideMarker d r (S q)=0) by (apply lin3x92_cap.marker_gone;rewrite (lin3i08_join.root_scale k);exact Ap).
 destruct (last_rows k K Cq) as (In & Te & M & Fit & Fo & Di).
 destruct (lin3e715_saved.saved_gaps k (S q) K) as (Len & _). cbv zeta in Len. rewrite J0 in Len.
 assert (Em:previousGaps k (S q)=[]) by (destruct (previousGaps k (S q));[reflexivity|cbn in Len;clear - Len;lia]).
 split;[unfold lin3xs6_z_v15_faceg.lastPass|unfold lin3xs6_z_x05_pass.lastPassO];cbv zeta;intros U c Site.
 - destruct (lin3w41_site.lift_site n U c K W Cnt Site In Te M Fit Fo Di) as (m1 & R1 & Pay & At). rewrite Em in At.
   destruct (read_gone _ _ m1 Pay J0 At eq_refl) as (mid & R2 & End). exists mid. split;[exact (progress_trans _ _ _ _ R1 R2)|exact End].
 - destruct (lin3ex4_osite.occ_lift_site n U c K W Cnt Site In Te M Fit Fo Di) as (m1 & R1 & Pay & At). rewrite Em in At.
   destruct (read_gone _ _ m1 Pay J0 At eq_refl) as (mid & R2 & End). exists mid. split;[exact (progress_trans _ _ _ _ R1 R2)|exact End].
Qed.
End Zero.

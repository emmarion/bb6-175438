(* lin3xs6_z_xf1_pass: lin3xf1_pass WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3xf1_pass. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3xe9_pass lin3xs6_z_xe9_pass lin3xe6_wide lin3xs6_z_xe6_wide lin3w48_c_w32_wide lin3xs6_z_w48_c_w32_wide lin3e41_tow lin3e37_lean lin3e696_return lin3e710_exact lin3e705_gate lin3e96_ind lin3w37_stop lin3xs6_z_w37_stop lin3e259_index lin3xe9_enter lin3xs6_z_xe9_enter lin3ex4_pass lin3xs6_z_ex4_pass lin3ex4_osite lin3x92_scan lin3xs6_z_x92_scan lin3x92_cap lin3x92_step lin3xs6_z_x92_step lin3v16_foldg lin3xs6_z_v16_foldg lin3v16_mfour lin3xs6_z_v16_mfour lin3w41_band lin3w41_series lin3w41_site lin3i05_law lin3i16_three lin3xs6_z_i16_three lin3i44_pass lin3xs6_z_i44_pass lin3i39_walk lin3xs6_z_i39_walk lin3x07_fcap lin3e716_rear lin3e716_iter lin3e716_turn lin3e664_solid lin3e664_prefix lin3e675_zero lin3e663_drift lin3e669_origin lin3e669_align lin3e695_low lin3e696_rise lin3w01_gen lin3x01_last lin3xs6_z_x01_last lin3i08_join lin3i49_form lin3xs6_z_i49_form lin3h95_scale lin3e725_tag lin3e717_paid lin3e727_six lin3xs6_z_e727_six lin3e573_order lin3e227_upper lin3e27_geo lin3i20_start lin3e699_pin lin3w11_size lin3xs6_z_w11_size lin3w03_size lin3xs6_z_w03_size lin3i20_start lin3w48_c_w16_fold lin3xs6_z_w48_c_w16_fold lin3b2_rle lin3e196_num lin3e196_train lin3e20_zone lin3e212_short lin3e221_loop lin3e223_place lin3e227_relay lin3e257_measured lin3e35_kap lin3e395_band lin3e456_mar lin3e504_hist lin3e56_memo lin3e659_bound lin3e671_law lin3e699_guard lin3e700_space lin3e705_end lin3e707_token lin3e712_rest lin3e714_train lin3xs6_z_e714_train lin3e715_saved lin3e72_ind lin3e787_stop lin3e83_law lin3e91_chain lin3e93_sweep lin3f01_guard lin3f01_site lin3f27_link lin3xs6_z_f27_link lin3h97_link lin3xs6_z_h97_link lin3i03_front lin3xs6_z_i03_front lin3i03_meter lin3i08_pass lin3xs6_z_i08_pass lin3i08_root lin3xs6_z_i08_root lin3i18_cap lin3i47_metfront lin3xs6_z_i47_metfront lin3r_rules lin3v04_band lin3v04_pass lin3xs6_z_v04_pass lin3v05_end lin3v05_step lin3v06_coarse lin3v08_exit lin3xs6_z_v08_exit lin3v08_fold lin3xs6_z_v08_fold lin3v08_size lin3v09_site lin3v14_cross lin3xs6_z_v14_cross lin3v14_face lin3xs6_z_v14_face lin3v14_pinchs lin3xs6_z_v14_pinchs lin3v14_twin lin3xs6_z_v14_twin lin3v15_faceg lin3xs6_z_v15_faceg lin3v15_last lin3xs6_z_v15_last lin3v15_turn lin3xs6_z_v15_turn lin3v16_cthree lin3xs6_z_v16_cthree lin3v16_four lin3xs6_z_v16_four lin3v16_modes lin3xs6_z_v16_modes lin3v21_cthree lin3xs6_z_v21_cthree lin3v21_four lin3xs6_z_v21_four lin3w23_marker lin3w24_room lin3w26_lean lin3w48_c_w16_fold lin3xs6_z_w48_c_w16_fold lin3w48_c_w20_pinch30 lin3xs6_z_w48_c_w20_pinch30 lin3w48_c_w23_pinch1 lin3xs6_z_w48_c_w23_pinch1 lin3w48_c_w24_fold lin3xs6_z_w48_c_w24_fold lin3x05_last lin3xs6_z_x05_last lin3x05_merge lin3xs6_z_x05_merge lin3x05_pass lin3xs6_z_x05_pass lin3x05_site lin3y03_num.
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
From L3 Require Import lin3xf1_pass.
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
Local Notation uWide := lin3v16_mfour.uWide.
Definition widePassO n (M:Z) (fr:lin3f27_link.front) (qe:nat) : Prop :=
 let k:=level n in let q:=lastTurn k in let d:=lowD k 3 in let r:=lin3e504_hist.due k 0 in
 forall U (c:Q*tape),occSite n U c -> exists mid,c -[tm]->+ mid /\
  lin3i03_meter.metAt M (S n) (lin3xs6_z_h97_link.frontS 9 (upperP k) fr (qe+wideMarker d r (S q)))
   (den (lin3e716_rear.putRear d r (S q) (wideMarker d r q) (occRear k U))) mid.
Definition both2 n M fr qe : Prop := lin3xs6_z_xe6_wide.widePass n M fr qe /\ widePassO n M fr qe.
Theorem lift_exact n T (src:Q*tape) : let m:=S n in let k:=level n in let q:=lastTurn k in let g:=externalGap k q in
 k mod 4=2 \/ k mod 4=3 -> 7<=k -> lin3w41_band.liftFour k q -> 2*(18+4*q)+12<=cntA m false -> 4<=uWide n -> (L6K k<=g)%N ->
 tailAt n (Lres m (Fb1R m)) (tailPairs q) (tailBase k q) (tailWait q) g T src ->
 exists dst c,src -[tm]->+ dst /\ 64<=qeLift n /\ lin3xs6_z_i44_pass.enteredM (capOf n) m (bOf n) (qeLift n) c T dst.
Proof.
 intros m k q g Rt K7 W Count U4 Pay At. assert (K:3<=k) by (clear - K7;lia).
 pose proof (room_to_cross n K7) as Room. fold k q in Room.
 pose proof (lin3w41_band.chooses_lift k q K7 W) as Lift. pose proof (lin3w41_band.liftcap k q K Lift) as Cap. fold g in Cap.
 unfold bOf,lin3xe9_pass.qeLift,lin3xe9_pass.headOf,lin3xe9_pass.capOf. cbv zeta. fold k q. destruct Rt as [M|M];rewrite M;cbn [Nat.eqb].
 - destruct (lin3i05_law.two_left n M) as (Ev & Two).
   destruct (lin3xs6_z_xe9_enter.lift_pinch_pass n q (Fb1R m) g T src Ev Two Room Count Lift U4 Pay Cap At) as (dst & qe & c & Run & Eq & (Q & _) & _ & _ & En).
   exists dst. eexists. split;[exact Run|]. change (turnsLeft (S n) (tailPairs q)) with (uWide n) in Eq,En. fold k in Eq. rewrite <-Eq. split;[exact Q|exact En].
 - destruct (lin3i16_three.three_left n M) as (Ev & One).
   destruct (lin3w41_series.lift_series n q g Room Count Lift Pay) as (Ser & T1 & Sm & U1 & A4 & Xa & N).
   destruct (lin3xs6_z_v16_foldg.fold_entered n _ _ _ g T src Ev One Ser Sm Xa N U4 Pay Cap At) as (dst & qe & c & Run & Sz & (Q & _) & _ & _ & En).
   exists dst. eexists. split;[exact Run|].
   assert (Eq:qe=PK k+4+uWide n*(PK k+3)+tailWait q) by (change (uWide n) with (turnsLeft (S n) (tailPairs q));fold k in Sz;clear - Sz;lia).
   change (turnsLeft (S n) (tailPairs q)) with (uWide n) in En.
   rewrite <-Eq. split;[exact Q|exact En].
Qed.
Section Stop.
Variables (n0 z:nat).
Local Notation n := (S n0).
Local Notation k := (level n).
Local Notation q := (lastTurn k).
Local Notation C := (rootDate k).
Local Notation d := (lowD k 3).
Local Notation r := (lin3e504_hist.due k 0).
Hypothesis Kz : k=z+7.
Hypothesis Z1 : 1<=z.
Hypothesis Rt : k mod 4=2 \/ k mod 4=3.
Lemma K7s : 7<=k. Proof. clear - Kz. lia. Qed.
Theorem size_lift : lin3ex4_pass.sizeP n z (capOf n) (frLift n) (qeLift n) (18+4*q+4).
Proof.
 assert (N4:4<=n) by (clear - Kz Z1;unfold level in Kz;lia).
 pose proof (lin3ex4_pass.sweep_le n N4) as Sw. pose proof (lin3v16_mfour.turns_wide n) as (V1 & V2).
 assert (Eu:turnsLeft (S n) (18+4*q+4)=uWide n).
 { unfold lin3v16_mfour.uWide,lin3e705_gate.tailPairs. f_equal. clear. lia. }
 assert (Eh:PK k+3<=headOf n<=lin3e456_mar.sweep_size (S n)+PK k+4 /\ 7<=headOf n /\ headOf n<=13*PK k+66).
 { unfold lin3xe9_pass.headOf. cbv zeta. pose proof (proj1 (lin3e707_token.large_scale k ltac:(clear - Kz;lia))) as Bg. assert (Bp:7<=PK k) by (clear - Bg;unfold PK;lia). destruct (Nat.eqb _ _);clear - Sw Bp;lia. }
 unfold lin3ex4_pass.sizeP. cbv zeta. rewrite Eu.
 split;[unfold frLift,lin3i39_rows.entryFront;destruct (bOf n);discriminate|]. split;[clear;lia|].
 unfold lin3xe9_pass.qeLift,lin3e705_gate.tailWait. generalize dependent (uWide n*(PK k+3)). intros uX.
 split;[clear - Eh;lia|]. split;[clear - V1 V2;lia|]. split;[clear - Eh;lia|].
 exact (lin3xs6_z_xe9_pass.cap_zero n0 z Kz Z1 Rt).
Qed.
Hypothesis W : lin3w41_band.liftFour k q.
Hypothesis J0 : 0<wideMarker d r (S q).
Theorem read_lift B (src:Q*tape) : (L6K k<=externalGap k q)%N ->
 tailAt n (Lres (S n) (Fb1R (S n))) (tailPairs q) (tailBase k q) (tailWait q) (externalGap k q) (trailRuns (previousGaps k (S q)) B) src ->
 exists mid,src -[tm]->+ mid /\ lin3i03_meter.metAt (capOf n) (S n) (lin3xs6_z_h97_link.frontS 9 (upperP k) (frLift n) (qeLift n+wideMarker d r (S q))) (den B) mid.
Proof.
 intros Pay At. pose proof K7s as K.
 pose proof (lin3x01_last.wide_turns n z Kz) as [U _].
 assert (U4:4<=uWide n).
 { pose proof (Nat.pow_le_mono_r 4 5 (5+z) ltac:(clear;lia) ltac:(clear;lia)) as F5. change (4^5) with 1024 in F5. clear - U F5. unfold lin3v16_mfour.uWide in *. lia. }
 destruct (lift_exact n _ src Rt K W (lin3w01_gen.trail_count n z Kz) U4 Pay At) as (mid & c & Run & Q64 & En).
 destruct (lin3e715_saved.saved_gaps k (S q) K) as (Len & Tg). cbv zeta in Len.
 assert (Ne:previousGaps k (S q)<>[]) by (intro E;rewrite E in Len;cbn [length] in Len;clear - Len J0;lia).
 destruct size_lift as (_ & Hh & (W1 & W2) & _).
 pose proof (proj2 (proj2 (proj2 (lin3xs6_z_w48_c_w32_wide.occ_sizes2 n z _ _ Kz Hh W1 W2)))) as Lim.
 assert (P128:128<=upperP (S (S n)+2)).
 { pose proof (proj1 (lin3e707_token.large_scale k ltac:(clear - K;lia))) as B1. change (128<=Pnx (PK k)). unfold Pnx,PK. clear - B1. lia. }
 destruct (lin3xs6_z_i47_metfront.met_entered_any _ (S n) (bOf n) (qeLift n) c _ B mid P128 Tg Q64 ltac:(rewrite Len;change (upperP (S (S n)+2)) with (upperP k);clear - Lim;lia) (or_intror Ne) En)
   as (dst & Go & End).
 rewrite Len in End. exists dst. split;[exact (progress_evstep_trans _ _ _ _ Run Go)|exact End].
Qed.
Theorem stop_pass2 : C<q -> both2 n (capOf n) (frLift n) (qeLift n).
Proof.
 intro Cq. pose proof K7s as K. pose proof (lin3w01_gen.trail_count n z Kz) as Cnt.
 destruct (lin3xe9_pass.last_rows k K Cq) as (In & Te & M & Fit & Fo & Di).
 split;[unfold lin3xs6_z_xe6_wide.widePass|unfold widePassO];cbv zeta;intros U c Site.
 - destruct (lin3w41_site.lift_site n U c K W Cnt Site In Te M Fit Fo Di) as (m1 & R1 & Pay & At).
   destruct (read_lift _ m1 Pay At) as (mid & R2 & End). exists mid. split;[exact (progress_trans _ _ _ _ R1 R2)|exact End].
 - destruct (lin3ex4_osite.occ_lift_site n U c K W Cnt Site In Te M Fit Fo Di) as (m1 & R1 & Pay & At).
   destruct (read_lift _ m1 Pay At) as (mid & R2 & End). exists mid. split;[exact (progress_trans _ _ _ _ R1 R2)|exact End].
Qed.
End Stop.

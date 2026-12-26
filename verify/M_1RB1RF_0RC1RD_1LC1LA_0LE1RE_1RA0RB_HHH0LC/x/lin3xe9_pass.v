From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3e41_tow lin3e37_lean lin3e696_return lin3e710_exact lin3e705_gate lin3e96_ind lin3w37_stop lin3e259_index lin3xe9_enter lin3ex4_pass lin3ex4_osite lin3x92_scan lin3x92_cap lin3x92_step lin3v16_foldg lin3v16_mfour lin3w41_band lin3w41_series lin3w41_site lin3i05_law lin3i16_three lin3i44_pass lin3i39_walk lin3x07_fcap lin3e716_rear lin3e716_iter lin3e716_turn lin3e664_solid lin3e664_prefix lin3e675_zero lin3e663_drift lin3e669_origin lin3e669_align lin3e695_low lin3e696_rise lin3w01_gen lin3x01_last lin3i08_join lin3i49_form lin3h95_scale lin3e725_tag lin3e717_paid lin3e727_six lin3e573_order lin3e227_upper lin3e27_geo lin3i20_start lin3e699_pin lin3w11_size lin3w03_size lin3i20_start lin3w48_c_w16_fold lin3b2_rle lin3e196_num lin3e196_train lin3e20_zone lin3e212_short lin3e221_loop lin3e223_place lin3e227_relay lin3e257_measured lin3e35_kap lin3e395_band lin3e456_mar lin3e504_hist lin3e56_memo lin3e659_bound lin3e671_law lin3e699_guard lin3e700_space lin3e705_end lin3e707_token lin3e712_rest lin3e714_train lin3e715_saved lin3e72_ind lin3e787_stop lin3e83_law lin3e91_chain lin3e93_sweep lin3f01_guard lin3f01_site lin3f27_link lin3h97_link lin3i03_front lin3i03_meter lin3i08_pass lin3i08_root lin3i18_cap lin3i47_metfront lin3r_rules lin3v04_band lin3v04_pass lin3v05_end lin3v05_step lin3v06_coarse lin3v08_exit lin3v08_fold lin3v08_size lin3v09_site lin3v14_cross lin3v14_face lin3v14_pinchs lin3v14_twin lin3v15_faceg lin3v15_last lin3v15_turn lin3v16_cthree lin3v16_four lin3v16_modes lin3v21_cthree lin3v21_four lin3w23_marker lin3w24_room lin3w26_lean lin3w48_c_w16_fold lin3w48_c_w20_pinch30 lin3w48_c_w23_pinch1 lin3w48_c_w24_fold lin3x05_last lin3x05_merge lin3x05_pass lin3x05_site lin3y03_num.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e20_zone lin3e659_bound lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL.
From L3 Require Import lin3e221_loop lin3e223_place lin3e257_measured lin3e504_hist lin3e671_law lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque rootDate.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e669_align.rootLen lin3e594_prefix.passGaps.
From L3 Require Import lin3e91_chain lin3e699_guard lin3e700_space lin3e712_rest lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e696_room.lastRoom lastTurn lin3e716_iter.rearAfter lin3e716_seed.rootSeed.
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
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque upperP.
From L3 Require Import lin3e91_chain lin3e699_guard lin3e671_law lin3e712_rest lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lastTurn lin3e787_visit.lastRear previousGaps.
From L3 Require Import lin3e787_stop lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e786_switch.secondToll lin3e787_pair.pairSite lin3e787_shift.beforeShift.
From L3 Require Import lin3e223_place lin3e83_law lin3e35_kap lin3e700_space lin3e705_end lin3e91_chain lin3e787_stop lin3e93_sweep.
Local Open Scope nat_scope.
Local Transparent lin3e787_pair.pairSite lin3e787_shift.beforeShift.
Local Opaque lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
From L3 Require Import lin3e504_hist lin3e91_chain lin3e700_space lin3e712_rest lin3e93_sweep.
Local Open Scope nat_scope.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation occSite := lin3x05_site.occSite.
Local Notation occRear := lin3x05_site.occRear.

From L3 Require Import lin3e37_lean lin3e137_cnt lin3e96_ind lin3e91_chain lin3f01_trail.
Local Open Scope nat_scope.
Local Notation tailPairs := lin3e705_gate.tailPairs.
Local Notation tailWait := lin3e705_gate.tailWait.
Local Notation tailBase := lin3e705_gate.tailBase.
Local Notation externalGap := lin3e710_exact.externalGap.
Local Notation mP n := (lin3i08_pass.startMeter (S n) (Fb1R (S n))).
Local Notation mF n := (lin3e395_band.initial_width (S n) (Fb1R (S n))).
(* The root row's facts at the date after the last turn, for EVERY root class. *)
Theorem last_rows k : let C:=rootDate k in let q:=lastTurn k in let d:=lowD k 3 in let r:=lin3e504_hist.due k 0 in let h:=wideMarker d r q in
 7<=k -> C<q ->
 lin3e664_solid.intact d r (S q) h /\ lin3e664_prefix.permit d r (S q) /\ h<=S q /\ lin3e675_zero.fitsRow d r (S q) h /\ lin3e663_drift.forced d r (S q) /\ lin3e716_turn.digitOK d r (S q).
Proof.
 intros C q d r h K L. destruct (lin3e669_origin.bottom_ready k K) as [V A]. pose proof (lin3e671_law.root_date k K) as F. fold C in F.
 destruct (lin3e696_rise.root_next k C K F) as [W H].
 assert (M:lin3e259_index.markerAt 2 C<=S C) by (unfold lin3e259_index.markerAt;pose proof (Nat.Div0.mul_div_le (C+1) 2);lia).
 pose proof (lin3e716_iter.keep_later d r (S C) (lin3e259_index.markerAt 2 C) 0 V eq_refl A (lin3e669_align.bottom_long k C (S C) K F ltac:(lia)) M W H
   (lin3e696_return.root_later k C K F) (S (q-S C))) as Y.
 cbn [lin3e716_iter.savedCount] in Y. replace (S C+S (q-S C)) with (S q) in Y by lia. replace (S C+(q-S C)) with q in Y by lia. fold h in Y.
 destruct Y as (M' & Fit & Fo & Di & Pe).
 split;[exact (proj1 (proj2 (lin3e664_prefix.usable d r q V)))|]. exact (conj Pe (conj M' (conj Fit (conj Fo Di)))).
Qed.
Definition capOf n : Z := if Nat.eqb (level n mod 4) 2 then mP n else mF n.
Definition headOf n : nat := let k:=level n in if Nat.eqb (k mod 4) 2 then lin3e456_mar.sweep_size (S n)+PK k+3 else PK k+4.
Definition qeLift n : nat := headOf n+lin3v16_mfour.uWide n*(PK (level n)+3)+tailWait (lastTurn (level n)).
(* The lifted trail on both regular routes: the front stands before the rear with SOME residue. *)
Theorem lift_entered n T (src:Q*tape) : let m:=S n in let k:=level n in let q:=lastTurn k in let g:=externalGap k q in
 k mod 4=2 \/ k mod 4=3 -> 7<=k -> lin3w41_band.liftFour k q -> 2*(18+4*q)+12<=cntA m false -> 4<=lin3v16_mfour.uWide n -> (L6K k<=g)%N ->
 tailAt n (Lres m (Fb1R m)) (tailPairs q) (tailBase k q) (tailWait q) g T src ->
 exists dst b c,src -[tm]->+ dst /\ 64<=qeLift n /\ lin3i44_pass.enteredM (capOf n) m b (qeLift n) c T dst.
Proof.
 intros m k q g Rt K7 W Count U4 Pay At. assert (K:3<=k) by (clear - K7;lia).
 pose proof (room_to_cross n K7) as Room. fold k q in Room.
 pose proof (lin3w41_band.chooses_lift k q K7 W) as Lift. pose proof (lin3w41_band.liftcap k q K Lift) as Cap. fold g in Cap.
 unfold qeLift,headOf,capOf. cbv zeta. fold k q. destruct Rt as [M|M];rewrite M;cbn [Nat.eqb].
 - destruct (lin3i05_law.two_left n M) as (Ev & Two).
   destruct (lin3xe9_enter.lift_pinch_pass n q (Fb1R m) g T src Ev Two Room Count Lift U4 Pay Cap At) as (dst & qe & c & Run & Eq & (Q & _) & _ & _ & En).
   exists dst. do 2 eexists. split;[exact Run|]. change (turnsLeft (S n) (tailPairs q)) with (lin3v16_mfour.uWide n) in Eq. fold k in Eq. rewrite <-Eq. split;[exact Q|exact En].
 - destruct (lin3i16_three.three_left n M) as (Ev & One).
   destruct (lin3w41_series.lift_series n q g Room Count Lift Pay) as (Ser & T1 & Sm & U1 & A4 & Xa & N).
   destruct (lin3v16_foldg.fold_entered n _ _ _ g T src Ev One Ser Sm Xa N U4 Pay Cap At) as (dst & qe & c & Run & Sz & (Q & _) & _ & _ & En).
   exists dst. do 2 eexists. split;[exact Run|].
   assert (Eq:qe=PK k+4+lin3v16_mfour.uWide n*(PK k+3)+tailWait q) by (change (lin3v16_mfour.uWide n) with (turnsLeft (S n) (tailPairs q));fold k in Sz;clear - Sz;lia).
   rewrite <-Eq. split;[exact Q|exact En].
Qed.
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
Hypothesis Tt : (lin3e27_geo.lam2*lin3e27_geo.lam2*2^37*2^lin3e83_law.pK k<=3*lin3i20_start.cL20*4096*lin3e699_pin.measured k q)%Z.
Hypothesis Cq : C<q.
Hypothesis Big : 2*(8*k+64)<=C.
Definition qeZero m : nat := qeLift m+upperP (level m)+3.
Lemma K7z : 7<=k. Proof. clear - Kz. lia. Qed.
Lemma cap_zero : lin3v14_face.capF n (S z) (capOf n).
Proof.
 assert (N4:4<=n) by (clear - Kz Z1;unfold level in Kz;lia). unfold capOf. destruct Rt as [M|M];rewrite M;cbn [Nat.eqb].
 - exact (lin3ex4_pass.cap_pinch n0 z M N4).
 - exact (lin3ex4_pass.cap_fold n0 z M N4).
Qed.
(* visit end S q and marker 0 there = visit end q, front FE, size + unit *)
Theorem size_zero : lin3ex4_pass.sizeP n z (capOf n) lin3f27_link.FE (qeZero n) (18+4*q).
Proof.
 assert (N4:4<=n) by (clear - Kz Z1;unfold level in Kz;lia).
 pose proof (lin3ex4_pass.sweep_le n N4) as Sw. pose proof (lin3w01_gen.trail_count n z Kz) as Cnt.
 destruct (lin3w37_stop.four_turns n Cnt) as (E4 & _).
 destruct (lin3v16_four.turns_any n 0 ltac:(clear;lia)) as (V1 & V2). rewrite Nat.add_0_r in V1,V2. cbv zeta in V1,V2.
 unfold lin3ex4_pass.sizeP. cbv zeta. split;[discriminate|]. split;[clear;lia|]. rewrite E4 in *.
 change (turnsLeft (S n) (tailPairs q)) with (lin3v16_mfour.uWide n) in *.
 assert (EP:P+1=4*PK k+9) by (change (Pnx (PK k)+1=4*PK k+9);unfold Pnx;clear;lia).
 assert (Eh:PK k+3<=headOf n<=lin3e456_mar.sweep_size (S n)+PK k+4 /\ headOf n<=13*PK k+66).
 { unfold headOf. cbv zeta. destruct (Nat.eqb _ _);clear - Sw;lia. }
 unfold qeZero,qeLift. unfold tailWait.
 rewrite Nat.mul_add_distr_r. generalize dependent (lin3v16_mfour.uWide n*(PK k+3)). intros uX.
 split;[clear - EP Eh;lia|]. split;[clear - V1 V2;lia|]. split;[clear - EP Eh;lia|exact cap_zero].
Qed.
Theorem read_zero T B (src:Q*tape) : (L6K k<=externalGap k q)%N -> wideMarker d r (S q)=0 ->
 tailAt n (Lres (S n) (Fb1R (S n))) (tailPairs q) (tailBase k q) (tailWait q) (externalGap k q) T src -> T=lin3e716_rear.putRear d r (S q) (wideMarker d r q) B ->
 exists mid,src -[tm]->+ mid /\ lin3i03_meter.metAt (capOf n) (S n) (lin3h97_link.frontS 9 P lin3f27_link.FE (qeZero n+wideMarker d r q)) (den B) mid.
Proof.
 intros Pay J0 At ->. pose proof K7z as K.
 pose proof (lin3x01_last.wide_turns n z Kz) as [U _].
 destruct (lift_entered n _ src Rt K W (lin3w01_gen.trail_count n z Kz) ltac:(pose proof (Nat.pow_le_mono_r 4 5 (5+z) ltac:(clear;lia) ltac:(clear;lia)) as F5;change (4^5) with 1024 in F5;unfold lin3v16_mfour.uWide in *;clear - U F5;lia) Pay At)
   as (mid & b & c & Run & Q64 & En).
 pose proof (lin3x92_cap.toll_zero k K P64 Tt) as Toll0.
 pose proof (lin3x92_cap.fee_cap k K P64 ltac:(destruct W as [W1 _];clear - W1;lia)) as Fc.
 pose proof (lin3w23_marker.last_marker k K P64) as Lq.
 pose proof (lin3i08_join.root_scale k) as Ed.
 pose proof (lin3i49_form.plain_root k K) as Pr.
 destruct size_zero as (_ & Hh & (W1 & W2) & _).
 pose proof (proj2 (proj2 (proj2 (lin3w48_c_w16_fold.occ_sizes n z _ _ Kz Hh W1 W2)))) as Lim. unfold qeZero in Lim.
 assert (P128:128<=P).
 { pose proof (proj1 (lin3e707_token.large_scale k ltac:(clear - K;lia))) as B1. change (128<=Pnx (PK k)). unfold Pnx,PK. clear - B1. lia. }
 assert (Fee:lin3e717_paid.endBounds (lin3e41_tow.dP d) (qeLift n+lin3e41_tow.dP d+1) (Z.to_N (lin3e573_order.valueAt d r (S q) 0-lin3e227_upper.tollL (lin3e41_tow.dP d)))).
 { destruct (lin3h95_scale.root_lean d r k C K eq_refl eq_refl eq_refl Pr (proj2 (lin3e669_origin.bottom_ready k K)) Big) as (Cl & _).
   apply (lin3x92_scan.zero_fee d r C (S q) _ Pr Cl ltac:(clear - Cq;lia) ltac:(clear;lia));[rewrite Ed;clear - Lim;lia|exact J0|rewrite Ed;exact Toll0|rewrite Ed;exact Fc]. }
 unfold lin3i44_pass.enteredM in En.
 enough (St:exists dst,mid -[tm]->* dst /\ lin3i03_meter.metAt (capOf n) (S n) (lin3h97_link.frontS 9 P lin3f27_link.FE (qeZero n+wideMarker d r q)) (den B) dst)
  by (destruct St as (dst & Go & Fin);exists dst;split;[exact (progress_evstep_trans _ _ _ _ Run Go)|exact Fin]).
 refine (lin3i03_meter.met_step _ _ _ _ _ (den B) mid _ En).
 intros s E. change (upperP (S (S n)+2)) with P in E.
 assert (F0:lin3e727_six.funding 9 b (lin3e41_tow.dP d) (qeLift n) c s) by (rewrite Ed;destruct b;exact E).
 destruct (lin3x92_scan.paid_zero d r 9 b (S q) (wideMarker d r q) (qeLift n) c s ltac:(clear;lia) ltac:(rewrite Ed;exact P128) J0 Lq
   (lin3e725_tag.emitted_tags d r q Pr) Q64 ltac:(rewrite Ed;clear - Lim;lia) ltac:(rewrite Ed;exact Toll0) Fee F0) as (o & l & e & Run0 & M0 & D0).
 exists o,l,e. split;[exact Run0|]. split;[|exact (D0 B)].
 rewrite Ed in M0. unfold qeZero. exact M0.
Qed.
Theorem zero_both : lin3ex4_pass.both n (capOf n) lin3f27_link.FE (qeZero n).
Proof.
 pose proof K7z as K. pose proof (lin3w01_gen.trail_count n z Kz) as Cnt.
 pose proof (lin3x92_cap.marker_zero k K (lin3x92_cap.toll_zero k K P64 Tt)) as J0.
 destruct (last_rows k K Cq) as (In & Te & M & Fit & Fo & Di).
 destruct (lin3e715_saved.saved_gaps k (S q) K) as (Len & _). cbv zeta in Len. rewrite J0 in Len.
 assert (Em:previousGaps k (S q)=[]) by (destruct (previousGaps k (S q));[reflexivity|cbn in Len;clear - Len;lia]).
 split;[unfold lin3v15_faceg.lastPass|unfold lin3x05_pass.lastPassO];cbv zeta;intros U c Site.
 - destruct (lin3w41_site.lift_site n U c K W Cnt Site In Te M Fit Fo Di) as (m1 & R1 & Pay & At). rewrite Em in At.
   destruct (read_zero _ _ m1 Pay J0 At eq_refl) as (mid & R2 & End). exists mid. split;[exact (progress_trans _ _ _ _ R1 R2)|exact End].
 - destruct (lin3ex4_osite.occ_lift_site n U c K W Cnt Site In Te M Fit Fo Di) as (m1 & R1 & Pay & At). rewrite Em in At.
   destruct (read_zero _ _ m1 Pay J0 At eq_refl) as (mid & R2 & End). exists mid. split;[exact (progress_trans _ _ _ _ R1 R2)|exact End].
Qed.
End Zero.

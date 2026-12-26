From BusyCoq Require Individual62 TM.
From L3 Require lin3xp0_site lin3xp0_three.
From L3 Require lin3b2_rle lin3e136_foldv lin3e137_cnt lin3e20_zone lin3e220_choice lin3e221_loop lin3e223_place lin3e223_token lin3e35_kap lin3e368_origin lin3e36_res lin3e456_mar lin3e699_guard lin3e700_space lin3e705_end lin3e712_rest lin3e731_render lin3e787_stop lin3e91_chain lin3e93_sweep lin3f01_enter lin3f01_site lin3f15_child lin3i03_meter lin3i05_law lin3i08_pass lin3r_rules lin3v04_pass lin3v09_site lin3v16_threes lin3v21_three.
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
Import ListNotations.
From L3 Require Import lin3e712_rest lin3e137_cnt lin3e220_choice lin3e223_token lin3e223_place lin3e368_origin lin3e36_res lin3e35_kap lin3e700_space lin3e705_end lin3e91_chain lin3e787_stop lin3f01_enter lin3e699_guard lin3f01_site lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque trailIndex lin3f01_trail.headFits lin3e699_pin.measured.
From L3 Require Import lin3e705_end lin3f01_site lin3e136_foldv lin3e731_render lin3e699_guard lin3e712_rest lin3f15_child lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque previousGaps.
From L3 Require Import lin3e20_zone lin3e223_place lin3e456_mar lin3e705_end lin3f01_site lin3e787_stop lin3e700_space lin3e712_rest lin3i05_law lin3i08_pass lin3i03_meter lin3e731_render lin3e136_foldv lin3f01_enter lin3f15_child lin3e220_choice lin3v04_pass lin3e93_sweep.
Local Open Scope nat_scope.
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3b2_rle lin3e196_num lin3e196_train lin3e20_zone lin3e212_short lin3e221_loop lin3e223_place lin3e227_relay lin3e257_measured lin3e35_kap lin3e395_band lin3e456_mar lin3e504_hist lin3e56_memo lin3e659_bound lin3e671_law lin3e699_guard lin3e700_space lin3e705_end lin3e707_token lin3e712_rest lin3e714_train lin3e715_saved lin3e72_ind lin3e787_stop lin3e83_law lin3e91_chain lin3e93_sweep lin3f01_guard lin3f01_site lin3f27_link lin3h97_link lin3i03_front lin3i03_meter lin3i08_pass lin3i08_root lin3i18_cap lin3i47_metfront lin3r_rules lin3v04_band lin3v04_pass lin3v05_end lin3v05_step lin3v06_coarse lin3v08_exit lin3v08_fold lin3v08_size lin3v09_site lin3v14_cross lin3v14_face lin3v14_pinchs lin3v14_twin lin3v15_faceg lin3v15_last lin3v15_turn lin3v16_cthree lin3v16_four lin3v16_modes lin3v21_cthree lin3v21_four lin3w23_marker lin3w24_room lin3w26_lean lin3w48_c_w16_fold lin3w48_c_w20_pinch30 lin3w48_c_w23_pinch1 lin3w48_c_w24_fold lin3x05_last lin3x05_merge lin3x05_pass lin3x05_site lin3y03_num.
From L3 Require lin3xp0_stop lin3xn0_fold lin3xq9_fold lin3e36_res lin3f01_enter lin3ex4_pass lin3w48_c_w16_fold lin3xp0_site lin3xp0_read lin3v21_cthree lin3v15_turn lin3e715_saved.
From L3 Require lin3xt6_core lin3xt6_route lin3xt6_three lin3xp0_three lin3xp0_threes lin3xp0_read lin3xp0_stop lin3xq9_fold lin3xq9_stop lin3i47_metfront lin3v04_pass lin3i08_pass lin3e395_band lin3e456_mar lin3xn0_fold lin3v21_cthree.
From L3 Require Import lin3xt6_core lin3xt6_route lin3xt6_three.
Local Notation uT := lin3v08_fold.uT.
Local Notation wideMarker := lin3e659_bound.wideMarker.
Local Notation lowD := lin3e257_measured.lowD.
Local Open Scope nat_scope.
Local Transparent upperP.
(* lin3xt6_reg: THE REGULAR ROUTES TOGETHER.  RegRoute n RT M: the route's pass is a run of the machine with meter M, head digit 1, residue bound 8 (pinch: startMeter, fold: initial_width).
   three_exit_reg / three_reading_reg / strip_stop_reg are the exit, the reading and the stop law of CrossThree with a lean head for any such route. *)
Record RegRoute n (RT:Route false n) (M:N->Z) : Prop := mkReg {
 rg_r : rt_r RT=8%Z; rg_x : rt_x RT=1;
 rg_land : forall Fb h a t g R Q Rr,rt_land RT Fb h a t g R Q Rr -> metLand false n M Fb h a t g R Q Rr }.
Lemma reg_pinch n Ev Two : RegRoute n (route_odd n Ev Two) (wP n).
Proof. split;[reflexivity|reflexivity|intros;assumption]. Qed.
Lemma reg_fold n Ev One : RegRoute n (route_even false n Ev One) (wF n).
Proof. split;[reflexivity|reflexivity|intros;assumption]. Qed.
Theorem three_exit_reg n RT M q rear src : RegRoute n RT M ->
 let m:=S n in let k:=level n in let d:=3+2*(q+2) in let h:=18+4*q+2 in let u:=turnsLeft m h in
 7<=k -> lastTurn k=q -> lin3e787_stop.chooseStop k q=lin3e787_stop.CrossThree ->
 lin3xp0_site.threeRoom n q -> lin3v21_three.leanHead n h (S d) ->
 (p4 (P0K k)<=Z.of_N (lin3v21_three.leanGap k (i0K k+(trailIndex k h-2)) (S d)
    (N.of_nat (countM k (firstIndex false (18+4*q)+2) (S (2+d))+3))))%Z ->
 partialSpace n q -> 2*(18+4*q)+12<=cntA m false -> 4<=u ->
 tailSite n q rear lin3e787_stop.CrossThree src ->
 exists dst,src -[tm]->+ dst /\
  metAt (M (Fb1R m)) m (lin3v04_pass.mergedR (p4 (upperP k)) false (outW RT u (S d)) 3) (den (trailRuns (previousGaps k q) rear)) dst.
Proof.
 intros [Er Ex Ld] m k d h u K7 Last Stop Guard Lh Lr Room Room2 U4 (h' & a & t & g & R & TD & Pay & At).
 destruct (three_exit_route n RT q rear h' a t g R (Fb1R m) K7 Last Stop Guard Lh Lr Room Room2 U4 TD Pay) as (Eh & Et & L).
 destruct (Ld _ _ _ _ _ _ _ _ L src At) as (dst & Run & e & W' & G' & t' & Qe & Rest).
 exists dst. split;[exact Run|]. exists e,W',G',t'. split;[|exact Rest].
 unfold outP in Qe. rewrite Er,Ex in Qe. exact Qe.
Qed.
Theorem three_reading_reg n RT M rear (src:Q*tape) : RegRoute n RT M ->
 let m:=S n in let k:=level n in let q:=lastTurn k in let gs:=previousGaps k q in let w:=outW RT (uT n) (S (3+2*(q+2))) in
 7<=k -> lin3e787_stop.chooseStop k q=lin3e787_stop.CrossThree -> lin3xp0_read.leanBandX n ->
 4<=uT n -> w+length gs+1<=lin3e714_train.limit (upperP k) ->
 tailSite n q rear lin3e787_stop.CrossThree src ->
 exists dst,src -[tm]->+ dst /\ metAt (M (Fb1R m)) m (lin3h97_link.frontS 9 (upperP k) lin3f27_link.F1 (w+length gs)) (den rear) dst.
Proof.
 cbv zeta. intros RG K7 Stop (Gd & Lh & Lr) U4 Lim Ts.
 pose proof (proj1 (lin3e707_token.large_scale (level n) ltac:(lia))) as Big.
 destruct (three_exit_reg n RT M (lastTurn (level n)) rear src RG K7 eq_refl Stop Gd Lh Lr
   (lin3e700_space.room_to_cross n K7) (lin3f01_site.last_room n K7) U4 Ts) as (mid & Run & At).
 change (turnsLeft (S n) (18+4*lastTurn (level n)+2)) with (uT n) in At.
 destruct (lin3e715_saved.saved_gaps (level n) (lastTurn (level n)) K7) as (_ & Tg).
 assert (P0:128<=upperP (S (S n)+2)).
 { change (S (S n)+2) with (level n). unfold upperP,Pnx,PK. lia. }
 change (upperP (level n)) with (upperP (S (S n)+2)) in Tg,Lim.
 match type of At with metAt _ _ (lin3v04_pass.mergedR _ _ ?a _) _ _ => pose (S0:=a) end.
 pose proof (rt_size RT) as Sz. pose proof (rt_tag RT) as Tg0.
 assert (Q64:64<=S0) by (unfold S0,outW,PK in *;lia).
 unfold lin3v04_pass.mergedR in At.
 destruct (lin3i47_metfront.met_entered_any _ (S n) true S0 3 _ _ mid P0 Tg Q64 ltac:(unfold S0;lia) (or_introl eq_refl) At) as (dst & R1 & At1).
 exists dst. split;[exact (progress_evstep_trans _ _ _ _ Run R1)|exact At1].
Qed.
Theorem strip_stop_reg n z RT M : RegRoute n RT M -> let k:=level n in let q:=lastTurn k in let w:=outW RT (uT n) (S (3+2*(q+2))) in
 k=z+7 -> 1<=z -> lin3xp0_stop.threeWideP k -> lin3ex4_pass.sizeP n z (M (Fb1R (S n))) lin3f27_link.F1 w (18+4*q+2) ->
 lin3ex4_pass.both n (M (Fb1R (S n))) lin3f27_link.F1 w.
Proof.
 intros RG k q w Kz Z1 (St & Ed) Sz. fold q in St,Ed. assert (K:7<=k) by (clear - Kz;lia).
 pose proof (lin3v15_turn.turns_four_any n z Kz) as U2.
 destruct (lin3e715_saved.saved_gaps k q K) as (Len & _). cbv zeta in Len.
 assert (Rm:w+wideMarker (lowD k 3) (lin3e504_hist.due k 0) q+2<=lin3e714_train.limit (upperP k)).
 { destruct Sz as (_ & Hh & (W1 & W2) & _). exact (proj2 (proj2 (proj2 (lin3w48_c_w16_fold.occ_sizes n z _ _ Kz Hh W1 W2)))). }
 pose proof (lin3xp0_read.lean_strip n K St Ed) as Lb.
 assert (Rd:lin3ex4_pass.readR n lin3e787_stop.CrossThree (M (Fb1R (S n))) lin3f27_link.F1 w).
 { unfold lin3ex4_pass.readR. cbv zeta. intros rear c Ts. fold k q. rewrite <-Len in Rm|-*.
   exact (three_reading_reg n RT M rear c RG K St Lb U2 ltac:(clear - Rm;fold k q w;lia) Ts). }
 pose proof (proj1 Lb) as Rg.
 split.
 - unfold lin3v15_faceg.lastPass. cbv zeta. intros U c Site.
   destruct (lin3xp0_stop.three_site n U c K St Rg Site) as (c1 & R0 & Ts). destruct (Rd _ c1 Ts) as (mid & Run & At).
   exists mid. split;[exact (evstep_progress_trans _ _ _ _ R0 Run)|exact At].
 - unfold lin3x05_pass.lastPassO. cbv zeta. intros U c Site.
   destruct (lin3xp0_stop.three_siteO n U c K St Rg Site) as (c1 & R0 & Ts). destruct (Rd _ c1 Ts) as (mid & Run & At).
   exists mid. split;[exact (evstep_progress_trans _ _ _ _ R0 Run)|exact At].
Qed.

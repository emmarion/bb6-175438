(* lin3xs6_z_xp1_read: lin3xp1_read WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3xp1_read. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3xp1_pass lin3xs6_z_xp1_pass lin3v16_modes lin3xs6_z_v16_modes lin3b2_rle lin3e105_skel lin3e196_num lin3e196_train lin3e20_zone lin3e212_short lin3e213_train lin3e221_loop lin3e223_place lin3e257_measured lin3e259_index lin3e35_kap lin3e395_band lin3e456_mar lin3e504_hist lin3e56_memo lin3e659_bound lin3e671_law lin3e699_guard lin3e700_space lin3e705_end lin3e707_token lin3e712_rest lin3e714_train lin3xs6_z_e714_train lin3e715_saved lin3e716_iter lin3e72_ind lin3e787_stop lin3e91_chain lin3f01_guard lin3f01_site lin3f16_gates lin3f16_price lin3f27_link lin3xs6_z_f27_link lin3h97_link lin3xs6_z_h97_link lin3i03_meter lin3i05_law lin3i08_pass lin3xs6_z_i08_pass lin3i16_three lin3xs6_z_i16_three lin3i18_cap lin3i22_rear lin3i47_metfront lin3xs6_z_i47_metfront lin3i48_level lin3i48_shape lin3r_rules lin3v05_end lin3v05_step lin3v08_fold lin3xs6_z_v08_fold lin3v08_size lin3v10_fold lin3v14_cross lin3xs6_z_v14_cross lin3v14_face lin3xs6_z_v14_face lin3v14_size lin3xs6_z_v14_size lin3v16_foldg lin3xs6_z_v16_foldg lin3v16_four lin3xs6_z_v16_four lin3v16_one lin3xs6_z_v16_one.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e20_zone lin3e659_bound.
Import ListNotations.
From L3 Require Import lin3e716_iter lin3e221_loop lin3e223_place lin3e257_measured lin3e259_index lin3e504_hist lin3e671_law.
From L3 Require Import lin3e91_chain lin3e699_guard lin3e700_space lin3e712_rest.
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
From L3 Require Import lin3e700_space.
From L3 Require Import lin3e91_chain lin3e699_guard lin3e671_law lin3e712_rest.
From L3 Require Import lin3e787_stop.
From L3 Require Import lin3e223_place lin3e35_kap lin3e700_space lin3e705_end lin3e91_chain lin3e787_stop.
From L3 Require Import lin3e504_hist lin3e91_chain lin3e700_space lin3e716_iter lin3e712_rest.
From L3 Require Import lin3xp1_read.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL.
Local Open Scope nat_scope.
Local Opaque rootDate.
Local Open Scope nat_scope.
Local Opaque lin3e669_align.rootLen lin3e594_prefix.passGaps.
Local Open Scope nat_scope.
Local Opaque lin3e696_room.lastRoom lastTurn rearAfter lin3e716_seed.rootSeed.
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
Local Notation nextAt := lin3i22_rear.nextAt.
Local Notation mk2 := (lin3e259_index.markerAt 2).
Local Notation Wk := lin3v05_end.Wk.
Local Notation stopPass := lin3xs6_z_v14_face.stopPass.
Local Notation guardsF := lin3xs6_z_v14_face.guardsF.
Local Notation frontF := lin3v14_face.frontF.
Local Notation shapeF := lin3v14_face.shapeF.
Local Notation CrossOne := lin3e787_stop.CrossOne.
Local Notation uOne := lin3v16_modes.uOne.
Local Notation qeOneP := lin3v16_modes.qeOneP.
Local Transparent upperP.
Theorem one_reading_any n rear (src:Q*tape) :
 let m:=S n in let k:=level n in let q:=lastTurn k in let gs:=previousGaps k q in
 k mod 4=2 -> 7<=k -> lin3e787_stop.chooseStop k q=CrossOne ->
 Nat.even (uOne n)=true -> 4<=uOne n -> qeOneP n+length gs<=lin3e714_train.limit (upperP k) ->
 lin3f01_site.tailSite n q rear CrossOne src ->
 exists dst,src -[tm]->+ dst /\
  lin3i03_meter.metAt (lin3i08_pass.startMeter m (Fb1R m)) m
   (lin3xs6_z_h97_link.frontS 9 (upperP k) lin3f27_link.FE (qeOneP n+length gs)) (den rear) dst.
Proof.
 cbv zeta. intros K4 K7 Stop Pr U4 Lim (h & a & t & g & R & TD & Pay & At).
 destruct (lin3i05_law.two_left n K4) as (Ev & Two).
 pose proof (lin3e700_space.room_to_cross n K7) as Room.
 pose proof TD as (Ea & s & mm & CD & TDm). cbv zeta in TDm. destruct TDm as (Hh & Ht & Hg & HR).
 pose proof (lin3f16_gates.previous_gates (level n) _ K7 eq_refl (proj1 Room)) as Gt.
 destruct (lin3f16_price.carried_token (level n) _ _ s mm ltac:(lia) Gt CD) as ((T1 & T2) & T3).
 assert (Eg:Z.of_N g=(Z.of_N (bigToken s mm)-2)%Z).
 { rewrite Hg. rewrite N2Z.inj_sub;[reflexivity|]. unfold bigToken. lia. }
 rewrite <-Eg in T1,T2,T3.
 assert (Rg:lin3e105_skel.rN g=3).
 { unfold lin3e105_skel.rN. apply Nat2Z.inj. rewrite N_nat_Z,N2Z.inj_mod. exact T3. }
 pose proof (lin3e787_stop.stop_exact (level n) _ K7 eq_refl) as Bad. rewrite Stop in Bad.
 cbv beta iota zeta delta [lin3e787_stop.stopSpec] in Bad.
 pose proof (proj1 (lin3e707_token.large_scale (level n) ltac:(lia))) as Big.
 pose proof (lin3e213_train.four_pos (upperP (level n))) as Fp.
 subst h t a.
 destruct (lin3xs6_z_xp1_pass.one_pass_even n (lastTurn (level n)) (Fb1R (S n)) g R src Ev Two Room
   (lin3f01_site.last_room n K7) Gt Bad Pr U4 Pay (conj T1 T2) Rg At)
   as (mid & qe & Run & Sz & (Q64 & Qc) & En).
 destruct (lin3e715_saved.saved_gaps (level n) (lastTurn (level n)) K7) as (_ & Tg).
 assert (P0:128<=upperP (S (S n)+2)).
 { change (S (S n)+2) with (level n). unfold upperP,Pnx,PK. lia. }
 change (upperP (level n)) with (upperP (S (S n)+2)) in Tg,Lim|-*.
 rewrite HR in En.
 unfold qeOneP,uOne in *. cbv zeta in *.
 rewrite <-Sz in Lim|-*.
 destruct (lin3xs6_z_i47_metfront.met_entered_any _ (S n) false qe 3 _ _ mid P0 Tg Q64 Lim (or_introl eq_refl) En) as (dst & R1 & At1).
 exists dst. split;[exact (progress_evstep_trans _ _ _ _ Run R1)|exact At1].
Qed.

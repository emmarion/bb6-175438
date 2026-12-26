(* lin3ya3_z_xt4_oread: lin3xt4_oread over the base of lin3ya0: NO LEVEL CAP.  Written by work/lin3ya3/gen.py: only the items that depend on them and that the base lacks; the rest is imported. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3e227_upper lin3e573_order lin3e594_prefix lin3e669_align lin3e678_scale lin3e696_room lin3e699_pin lin3e716_seed lin3e786_switch lin3e787_pair lin3e787_shift lin3e787_visit lin3e83_law lin3f01_enter lin3f01_trail.
From L3 Require lin3ya3_z_xt4_opass lin3xt4_ohead lin3xs6_z_i08_root lin3xs6_z_i03_front lin3v16_modes lin3e105_skel lin3e213_train lin3e259_index lin3e456_mar lin3e671_law lin3e700_space lin3e707_token lin3e714_train lin3e715_saved lin3e787_stop lin3f01_site lin3f16_gates lin3f16_price lin3f27_link lin3xs6_z_h97_link lin3i03_meter lin3i05_law lin3i08_pass lin3i22_rear lin3v05_end lin3v14_face lin3xs6_z_v14_face.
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
From L3 Require Import lin3xt4_oread.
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
Theorem one_reading_odd n rear (src:Q*tape) :
 let m:=S n in let k:=level n in let q:=lastTurn k in let gs:=previousGaps k q in
 k mod 4=2 -> 7<=k -> lin3e787_stop.chooseStop k q=CrossOne -> (15*lin3e699_pin.measured k q<4*2^lin3e83_law.pK k)%Z ->
 Nat.even (uOne n)=false -> 4<=uOne n -> qeOneP n+length gs<=lin3e714_train.limit (upperP k) -> gs<>[] ->
 lin3f01_site.tailSite n q rear CrossOne src ->
 exists dst,src -[tm]->+ dst /\
  lin3i03_meter.metAt (lin3i08_pass.startMeter m (Fb1R m)) m
   (lin3xs6_z_h97_link.frontS 9 (upperP k) lin3f27_link.FE (qeOneP n+length gs)) (den rear) dst.
Proof.
 cbv zeta. intros K4 K7 Stop Edge Pr U4 Lim Ne (h & a & t & g & R & TD & Pay & At).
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
 pose proof (lin3xt4_ohead.lean_head_one n K7 Stop Edge) as Lh.
 subst h t a.
 destruct (lin3ya3_z_xt4_opass.one_pass_odd n (lastTurn (level n)) (Fb1R (S n)) g R src Ev Two Room
   (lin3f01_site.last_room n K7) Gt Bad Lh Pr U4 Pay (conj T1 T2) Rg At)
   as (mid & qq & Run & Sz & (Q64 & Qc) & Pa).
 destruct (lin3e715_saved.saved_gaps (level n) (lastTurn (level n)) K7) as (_ & Tg).
 assert (P0:128<=upperP (S (S n)+2)).
 { change (S (S n)+2) with (level n). unfold upperP,Pnx,PK. lia. }
 change (upperP (level n)) with (upperP (S (S n)+2)) in Tg,Lim|-*.
 rewrite HR in Pa.
 unfold qeOneP,uOne in *. cbv zeta in *.
 destruct (previousGaps (level n) (lastTurn (level n))) as [|g0 gs'] eqn:Eg0;[exfalso;exact (Ne eq_refl)|].
 inversion Tg as [|x xs Tg1 Tg2]. subst x xs. cbn [length] in *.
 destruct (lin3xs6_z_i08_root.met_turn _ (S n) qq g0 gs' rear mid P0 Tg1 Q64 ltac:(lia) Pa) as (d1 & R1 & Pa1).
 destruct (lin3xs6_z_i08_root.met_gaps _ (S n) qq gs' rear d1 P0 Tg2 Q64 ltac:(lia) Pa1) as (d2 & R2 & Pa2).
 exists d2. split;[exact (progress_evstep_trans _ _ _ _ Run (evstep_trans _ _ _ _ R1 R2))|].
 unfold lin3xs6_z_i03_front.passedM in Pa2.
 replace (lin3e456_mar.sweep_size (S n)+PK (level n)+3+turnsLeft (S n) (18+4*lastTurn (level n))*(PK (level n)+3)+(3+2*(lastTurn (level n)+2))+S (length gs'))
   with (qq+length gs') by lia.
 exact Pa2.
Qed.

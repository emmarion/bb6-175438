(* lin3xu0_arr (stage lin3xu0, ROWGEN): ARRIVAL FROM ONE LIST OF ROW STATES, row two first.
   arrT (boolean): which lists have an arrival law: rows four and up quiet; row two Carry only over a paid row three; row three Carry only with price <= 4 tops, over a paid row four; row two not Tie
   entry_plain: row two not Carry -> SecondLaw and TailLaw (the two factors of lin3xs4_parts); entry_zero: row two Carry -> EntryOK *)
From L3 Require lin3xu0_row lin3xu0_walk lin3xu0_state lin3xu0_cancel lin3xu0_arrive lin3xe2_rows lin3xs4_parts lin3xs4_rows lin3xs4_roots lin3xt0_tall lin3xt0_rows lin3xe2_num lin3xe2_row lin3x05_pass lin3x05_guard lin3xi2_visit lin3e786_test lin3exv_dates lin3e767_fund lin3e767_walk lin3e767_resume lin3w36_row lin3e288_reserve lin3e729_slots lin3e774_residue lin3e774_inside lin3e772_index lin3e647_price lin3e653_find lin3e584_plan lin3e566_law lin3f10_guard.
From L3 Require lin3xu0_cap lin3xu0_level lin3xs4_tails lin3w36_row lin3xi2_num lin3exv_num lin3w48_fast lin3w11_rows lin3w48_pow lin3w11_mass lin3xt3_two.
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3b2_rle lin3e137_cnt lin3e20_zone lin3e221_loop lin3e223_place lin3e257_budget lin3e257_measured lin3e259_index lin3e35_kap lin3e41_fin lin3e41_tow lin3e437_six lin3e504_hist lin3e554_source lin3e565_tail lin3e570_row lin3e572_depth lin3e572_real lin3e584_row lin3e653_start lin3e659_bound lin3e668_law lin3e670_initial lin3e671_law lin3e690_price lin3e695_law lin3e699_guard lin3e705_end lin3e714_train lin3e716_iter lin3e720_land lin3e729_inner lin3e756_wide lin3e766_view lin3e768_choose lin3e769_width lin3e774_inside lin3e785_join lin3e786_fields lin3e786_switch lin3e787_site lin3e83_law lin3ex4_pass lin3ex4_root lin3f27_fold lin3f27_link lin3f34_rows lin3f49_tail lin3i08_join lin3i14_e756_wide lin3i14_e785_join lin3i14_f49_tail lin3i21_kind lin3i22_rear lin3i42_link lin3i42_low lin3i44_tape lin3i48_level lin3i48_shape lin3i49_final lin3i49_form lin3i49_rows lin3r_rules lin3v05_band lin3v05_end lin3v05_front lin3v05_step lin3v06_coarse lin3v06_grow lin3v08_fold lin3v10_fold lin3v11_rear lin3v11_tielevel lin3v13_link lin3v13_scan lin3v14_face lin3v15_empty lin3v15_faceg lin3v15_root lin3v18_facew lin3v18_second lin3w03_size lin3w11_size lin3w12_guards lin3w12_rowg lin3w48_c_w12_level lin3w48_c_w17_rest lin3x05_pass lin3xb7_link lin3xe2_rows lin3xi2_face lin3xi2_gone lin3xi2_link lin3xi2_num lin3xi2_rear lin3xi2_seed lin3xi2_shift lin3xi2_site lin3xi2_spent lin3xi2_visit lin3xs4_parts lin3xs4_product lin3xs4_roots lin3xs4_stop.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e20_zone lin3e41_tow lin3e659_bound.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL.
From L3 Require Import lin3e716_iter lin3e221_loop lin3e223_place lin3e257_measured lin3e259_index lin3e504_hist lin3e668_law lin3e671_law.
Local Open Scope nat_scope.
Local Opaque rootDate.
From L3 Require Import lin3e670_initial lin3e695_law.
Local Open Scope nat_scope.
Local Opaque lin3e669_align.rootLen lin3e594_prefix.passGaps.
From L3 Require Import lin3e699_guard.
Local Open Scope nat_scope.
Local Opaque lin3e696_room.lastRoom lastTurn rearAfter lin3e716_seed.rootSeed.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e41_tow lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e35_kap lin3e223_place.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque upperP.
From L3 Require Import lin3e699_guard lin3e671_law.
Local Open Scope nat_scope.
Local Opaque lastTurn lin3e787_visit.lastRear lin3e712_rest.previousGaps.
From L3 Require Import lin3e786_switch.
Local Open Scope nat_scope.
Local Opaque secondToll lin3e787_pair.pairSite lin3e787_shift.beforeShift.
From L3 Require Import lin3e137_cnt lin3e223_place lin3e35_kap lin3e705_end lin3e787_site.
Local Open Scope nat_scope.
Local Transparent lin3e787_pair.pairSite lin3e787_shift.beforeShift.
Local Opaque lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
From L3 Require Import lin3e504_hist lin3e137_cnt lin3e787_site lin3e716_iter.
Local Open Scope nat_scope.
Local Notation profile := lin3e584_row.profile.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation gfront := lin3i42_link.gfront.
Local Notation nextAt := lin3i22_rear.nextAt.
Local Notation Inner := lin3e756_wide.Inner.
Local Notation mk2 := (lin3e259_index.markerAt 2).
Local Notation Wk := lin3v05_end.Wk.
Local Notation jxOf := lin3v05_end.jxOf.
Local Notation lastPass := lin3v15_faceg.lastPass.
Local Notation secondLow := lin3v18_second.secondLow.
From L3 Require Import lin3xu0_state.
Local Notation horizonX := lin3e653_start.horizonX.
Local Notation horizonY := lin3e653_start.horizonY.
Local Notation finalK k := (lin3e668_law.finalCall (lin3e671_law.rootDate k)).
Local Notation thirdLength := lin3e565_tail.thirdLength.
Local Notation rowPrice := lin3e570_row.rowPrice.
Local Notation rowsRuns := lin3f27_fold.rowsRuns.
Local Notation rowsGrow := lin3f27_fold.rowsGrow.
Local Notation rowGrow := lin3f27_link.rowGrow.
Local Notation savedCount := lin3e716_iter.savedCount.
Local Notation rowD := lin3f27_fold.rowD.
Local Notation rD := lin3xu0_row.rD.
Local Notation rR := lin3xu0_row.rR.
Local Notation rU := lin3xu0_row.rU.
Local Notation rM := lin3xu0_row.rM.
Local Notation F1 := lin3f27_link.F1.
Local Notation FV := lin3f27_link.FV.
Local Notation tollL := lin3e227_upper.tollL.
Local Notation quiet := lin3xu0_arrive.quiet.
Local Notation valueAt := lin3e573_order.valueAt.
Local Opaque lin3e653_start.horizonX lin3e653_start.horizonY lin3e570_row.rowPrice lin3e729_caller.returnFields lin3e653_find.limitAt.

Local Open Scope nat_scope.
From L3 Require Import lin3w48_fast.
Definition okPaid (st:rstate) : bool := match st with Paid | Tall => true | _ => false end.
Definition arrT (X:Z) (e3:lin3w48_fast.ent) (rows:list (Z*rstate)) : bool := match rows with
 | (_,s2)::(U3,s3)::us => List.forallb (fun p=>quiet (snd p)) us &&&
   match s2,s3 with
   | Tie,_ => false | Carry,_ => okPaid s3
   | _,Carry => lin3xu0_cap.cap4E e3 U3 (U3/2)%Z X &&& match us with (_,s4)::_ => okPaid s4 | nil => false end
   | _,_ => true end
 | _ => false end.
Section Arr.
Variables (n0 z:nat).
Local Notation n := (S n0).
Local Notation k := (level n).
Local Notation C := (rootDate k).
Local Notation P := (upperP k).
Local Notation T := (dP (profile k (S z))).
Hypothesis Kz : k=z+7.
Hypothesis Z1 : 1<=z.
Hypothesis Zb : (Z.of_nat z+16<=1073741824)%Z.
Lemma k7 : 7<=k. Proof. clear - Kz. lia. Qed.
Local Notation EntryOK := lin3xs4_product.EntryOK.
Local Notation SecondLaw := lin3xs4_parts.SecondLaw.
Local Notation TailLaw := lin3xs4_parts.TailLaw.
Local Notation RootLawB := lin3xs4_roots.RootLawB.
Local Notation x := (horizonX k).
Local Notation d2 := (lin3e437_six.secondD k).
Local Notation r2 := (lin3e554_source.initialUpper k).
(* ROW TWO, not Carry *)
Local Transparent lin3e786_switch.secondToll.
Lemma toll_cheap : (rowPrice d2 r2 x<tollL (dP d2))%Z -> lin3e786_switch.secondToll k=false.
Proof. intro H. unfold lin3e786_switch.secondToll. cbv zeta. apply Z.leb_gt. exact H. Qed.
Theorem head_paid : Fact k 0 Paid -> lin3e786_test.secondOK k=true /\ lin3e786_switch.secondToll k=true.
Proof.
 intros (_ & Pd). assert (Tl:lin3e786_switch.secondToll k=true) by (unfold lin3e786_switch.secondToll;cbv zeta;apply Z.leb_le;exact Pd).
 split;[|exact Tl]. unfold lin3e786_test.secondOK. cbv zeta. rewrite Tl. reflexivity.
Qed.
Local Opaque lin3e786_switch.secondToll.
Theorem head_law s2 : s2<>Tie -> s2<>Carry -> Fact k 0 s2 -> SecondLaw n0 C (rowV k 0 false s2).
Proof.
 intros N1 N2 F. pose proof k7 as K. destruct s2;try (exfalso;exact (N1 eq_refl));try (exfalso;exact (N2 eq_refl)).
 1,2:destruct (head_paid F) as (Ok & Tl);exact (lin3xs4_rows.second_law_tight n0 z Kz Ok Tl).
 - cbn [Fact] in F. cbv zeta in F. destruct F as (_ & O). change (lin3xe2_row.oddRow d2 r2 x (S (finalK k))) in O. destruct O as (Od & J & Cap & Tl & _ & W & _). split.
   + unfold lin3e786_test.secondOK. cbv zeta. rewrite Od. rewrite (toll_cheap Tl). reflexivity.
   + intro U. assert (Hf:S x/2=S (x/2)) by (pose proof (Nat.div_mod_eq x 2);pose proof (Nat.div_mod_eq (S x) 2);pose proof (Nat.mod_upper_bound (S x) 2 ltac:(lia));lia).
     pose proof (lin3v18_second.second_low_odd k C U (toll_cheap Tl) Od ltac:(lia) Cap (fun _=>or_introl (eq_ind _ (fun a=>_<=a) W _ Hf))) as E.
     rewrite E. reflexivity.
 - cbn [Fact] in F. cbv zeta in F. destruct F as (O & M4 & Ch). change (lin3xu0_walk.evenRow d2 r2 x (S (finalK k))) in O. change (15*lin3e772_index.chargeAt (dP d2) (rowPrice d2 r2 x)<=352*4^Z.of_nat (dP d2))%Z in Ch. destruct O as (Ev & _ & _ & _ & Tl & _). split.
   + unfold lin3e786_test.secondOK. cbv zeta. rewrite (toll_cheap Tl). change (rU k 0) with x in M4. rewrite M4. unfold lin3e774_residue.scale. rewrite (proj2 (Z.leb_le _ _) Ch). apply Bool.orb_true_r.
   + intro U. rewrite (lin3v18_second.second_low_even k C U (toll_cheap Tl) Ev). reflexivity.
Qed.
Theorem head_occ s2 : 12<=C -> C mod 4=3 -> okPaid s2=true -> Fact k 0 s2 -> SecondLaw n0 (S C) (rowV k 0 true s2).
Proof.
 intros L M O F. assert (F':Fact k 0 Paid) by (destruct s2;try discriminate O;exact F). destruct (head_paid F') as (Ok & Tl).
 assert (E:rowV k 0 true s2=lin3x05_pass.secondOcc k) by (unfold lin3x05_pass.secondOcc;cbv zeta;rewrite (lin3xs4_rows.final_more n0 L M);destruct s2;try discriminate O;reflexivity).
 rewrite E. exact (lin3xs4_rows.second_law_three n0 z Kz Z1 Ok Tl).
Qed.
(* ROWS THREE AND UP *)
Theorem tail_quiet U3 s3 us : length us=S z -> s3<>Carry -> List.forallb (fun p=>quiet (snd p)) us=true -> Facts k 1 ((U3,s3)::us) -> TailLaw n0 z (rowsV k 1 false ((U3,s3)::us)).
Proof. intros Ln N Q F. destruct (lin3xu0_arrive.arr_tail k z U3 s3 us k7 Ln N Q F) as (E & O). rewrite E. exact (lin3xs4_tails.tail_law n0 z Kz O). Qed.
Theorem tail_carry U3 U4 s4 us : length us=z -> okPaid s4=true -> List.forallb (fun p=>quiet (snd p)) us=true -> lin3xu0_arrive.cap4 k 1 -> Facts k 1 ((U3,Carry)::(U4,s4)::us) ->
 TailLaw n0 z (rowsV k 1 false ((U3,Carry)::(U4,s4)::us)).
Proof.
 intros Ln O4 Q C4 F. cbn [Facts] in F. destruct F as (F3 & _ & _ & F4 & V4 & N4 & F).
 assert (Q4:quiet s4=true) by (destruct s4;try discriminate O4;reflexivity).
 destruct (lin3xu0_arrive.ups_same k ((U4,s4)::us) 0 ltac:(cbn [List.forallb snd];rewrite Q4,Q;reflexivity) (conj F4 (conj V4 (conj N4 F)))) as (_ & Up).
 destruct (lin3xu0_arrive.ups_same k us 1 Q F) as (E & _). cbn [length] in Up. rewrite Ln in E,Up.
 assert (P4:(tollL (dP (rD k 2))<=rowPrice (rD k 2) (rR k 2) (rU k 2))%Z) by (destruct s4;try discriminate O4;exact (proj2 F4)).
 assert (Up':lin3xe2_rows.okUp k (S z)) by (intros i Hi;exact (Up i ltac:(lia))).
 assert (Et:rowsV k 1 false ((U3,Carry)::(U4,s4)::us)=lin3xu0_arrive.carryTail k z).
 { unfold lin3xu0_arrive.carryTail,lin3xu0_arrive.behindUp. rewrite <-E. destruct s4;try discriminate O4;reflexivity. }
 rewrite Et. split;[exact (lin3xu0_arrive.carry_entry k z Kz F3 Up')|]. split.
 - intros t u r0 R U I. exact (lin3xu0_arrive.carry_info k z Kz F3 C4 Up' P4 t u r0 R U I).
 - intros u r0 R U I. exact (lin3xu0_arrive.carry_info_ice k z Kz F3 C4 Up' P4 u r0 R U I).
Qed.
(* ROW TWO CARRY *)
Theorem entry_zeroP R U2 U3 us : length us=S z -> List.forallb (fun p=>quiet (snd p)) us=true -> Facts k 0 ((U2,Carry)::(U3,Paid)::us) -> RootLawB n0 R ->
 EntryOK n0 z R (rowsV k 0 false ((U2,Carry)::(U3,Paid)::us)).
Proof.
 intros Ln Q F Rl src Start Nx. pose proof k7 as K. cbn [Facts] in F. destruct F as (F2 & _ & _ & F).
 pose proof (tail_quiet U3 Paid us Ln ltac:(discriminate) Q F) as Tl. destruct F as ((Yh & Pd) & _).
 destruct (lin3xs4_parts.to_two n0 z Kz Z1 Zb _ Tl src Nx) as (mid & X0 & R1 & Top & Bt).
 cbn [Fact] in F2. cbv zeta in F2. destruct F2 as (O & M4 & C5 & Ch). change (lin3xu0_walk.evenRow d2 r2 x (S (finalK k))) in O. destruct O as (Ev & _ & X12 & _ & Toll & _). change (rU k 0) with x in M4.
 pose proof (proj2 (lin3e786_test.second_train k K) Ch) as Tp.
 change (horizonY k<thirdLength x) in Yh.
 assert (Ce:forall m,lin3i48_shape.cutOK (lin3e572_depth.desc (lin3e572_real.thirdData k 0)) (lin3e572_depth.base (lin3e572_real.thirdData k 0)) (horizonY k) m) by (intro m;right;rewrite (lin3i49_final.third_base k K);exact Pd).
 set (A:=rowsRuns (rowsV k 2 false us) X0).
 assert (Row:forall b,rowsRuns (rowV k 1 b Paid::rowsV k 2 false us) X0=
   lin3e766_view.retryRow (lin3e572_depth.desc (lin3e572_real.thirdData k 0)) (lin3e572_depth.base (lin3e572_real.thirdData k 0)) (horizonY k) (if b then S (thirdLength x) else thirdLength x) A).
 { intro b. rewrite (lin3i48_shape.retry_row _ _ _ _ A (Ce _)),(lin3i49_final.third_base k K). destruct b;reflexivity. }
 change (rowsV k 1 false ((U3,Paid)::us)) with (rowV k 1 false Paid::rowsV k 2 false us) in Bt. rewrite (Row false) in Bt.
 assert (X3:(3<=4^Z.of_nat (dP d2))%Z) by (change 3%Z with (Z.pred (4^1))%Z;assert (4^1<=4^Z.of_nat (dP d2))%Z by (apply Z.pow_le_mono_r;[lia|unfold lin3e437_six.secondD;cbn;unfold Pnx;lia]);lia).
 destruct (lin3xi2_visit.two_arrival n C A mid K (lin3e671_law.root_date k K) (lin3xi2_spent.date40 _ M4 X12) ltac:(change (2*rowPrice d2 r2 x<=11*4^Z.of_nat (dP d2))%Z in C5;clear - C5 X3;lia) Tp Toll Yh Bt) as ((m1 & Run1 & Ar) & Re).
 assert (Ex:lin3xi2_visit.extraTwo k (S (finalK k)) A=rowsRuns (rowsV k 0 false ((U2,Carry)::(U3,Paid)::us)) X0).
 { change (rowsV k 0 false ((U2,Carry)::(U3,Paid)::us)) with (rowV k 0 false Carry::(rowV k 1 true Paid::rowsV k 2 false us)).
   change (rowV k 0 false Carry::(rowV k 1 true Paid::rowsV k 2 false us)) with ([rowV k 0 false Carry]++(rowV k 1 true Paid::rowsV k 2 false us)).
   rewrite lin3f34_rows.rowsRuns_app,(Row true). unfold lin3xi2_visit.extraTwo. cbv zeta.
   rewrite (lin3f34_rows.extra_row _ _ _ _ _ _ (lin3xi2_spent.mod40 _ M4)). reflexivity. }
 rewrite Ex in Ar,Re.
 destruct (Rl _ m1 (conj Ar (conj Re Logic.I))) as (c & R3 & Site).
 exists c,X0. split;[exact (progress_trans _ _ _ _ (progress_trans _ _ _ _ R1 Run1) R3)|]. split;[exact Top|exact Site].
Qed.
Theorem entry_zero R U2 U3 s3 us : length us=S z -> okPaid s3=true -> List.forallb (fun p=>quiet (snd p)) us=true -> Facts k 0 ((U2,Carry)::(U3,s3)::us) -> RootLawB n0 R ->
 EntryOK n0 z R (rowsV k 0 false ((U2,Carry)::(U3,s3)::us)).
Proof. intros Ln O Q F Rl. destruct s3;try discriminate O;exact (entry_zeroP R U2 U3 us Ln Q F Rl). Qed.
End Arr.

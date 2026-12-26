From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3b2_rle lin3e137_cnt lin3e20_zone lin3e221_loop lin3e223_place lin3e257_budget lin3e257_measured lin3e259_index lin3e35_kap lin3e41_tow lin3e437_six lin3e504_hist lin3e554_source lin3e584_row lin3e653_start lin3e659_bound lin3e668_law lin3e670_initial lin3e671_law lin3e690_price lin3e695_law lin3e699_guard lin3e705_end lin3e714_train lin3e716_iter lin3e720_land lin3e729_inner lin3e756_wide lin3e769_width lin3e774_inside lin3e785_join lin3e786_fields lin3e786_switch lin3e786_test lin3e787_site lin3e83_law lin3ex4_pass lin3ex4_root lin3f10_guard lin3f27_fold lin3f27_link lin3f34_rows lin3f49_tail lin3i03_meter lin3i08_join lin3i08_ten lin3i14_e756_wide lin3i14_e785_join lin3i14_f49_tail lin3i21_kind lin3i22_rear lin3i42_link lin3i42_low lin3i44_tape lin3i48_level lin3i48_shape lin3i49_final lin3i49_form lin3r_rules lin3v05_band lin3v05_end lin3v05_front lin3v05_step lin3v06_coarse lin3v06_grow lin3v08_fold lin3v10_fold lin3v11_rear lin3v11_tie lin3v11_tielevel lin3v11_tierows lin3v13_link lin3v13_scan lin3v14_face lin3v15_empty lin3v15_faceg lin3v15_root lin3v18_facew lin3v18_second lin3v18_slot lin3w03_size lin3w11_rows lin3w11_size lin3w12_guards lin3w12_rowg lin3w24_tight lin3w35_link lin3w35_second lin3w48_c_w11_tests lin3w48_c_w12_level lin3w48_c_w16_occrow lin3w48_c_w17_rest lin3w48_c_w18_low lin3x05_one lin3x05_pass lin3x05_slot lin3xb7_link lin3xe2_num lin3xi2_face lin3xi2_gone lin3xi2_link lin3xi2_num lin3xi2_rear lin3xi2_seed lin3xi2_shift lin3xi2_site lin3xi2_spent lin3xi2_visit lin3xp7_gone lin3xs4_gone lin3xs4_parts lin3xs4_product lin3xs4_stop.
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
(* lin3xs4_rows (gen_product.py rows, stage lin3xs4): THE ROW PARTS: second row paid / unpaid / tight / with one more visit (paid, marker gone, unpaid odd), the rows above in any form lin3xe2 proves, and the zero second row *)
Local Transparent lin3e786_switch.secondOut.
Local Notation F1 := lin3f27_link.F1.
Local Notation FE := lin3f27_link.FE.
Local Notation FV := lin3f27_link.FV.
Local Notation rowsRuns := lin3f27_fold.rowsRuns.
Local Notation rowsGrow := lin3f27_fold.rowsGrow.
Local Notation rowGrow := lin3f27_link.rowGrow.
Local Notation savedCount := lin3e716_iter.savedCount.
Local Notation limit := lin3e714_train.limit.
Local Notation botG := lin3i42_link.botG.
Local Notation linkOK := lin3xb7_link.linkOK.
Local Notation atRoot := lin3e786_fields.atRoot.
Local Notation secondOut := lin3e786_switch.secondOut.
Local Notation siteR := lin3xs4_stop.siteR.
Local Notation rootD := lin3xs4_product.rootD.
Local Notation mkRoot := lin3xs4_product.mkRoot.
Local Notation rF := lin3xs4_product.rF.
Local Notation rearOf := lin3xs4_product.rearOf.
Local Notation RootOK := lin3xs4_product.RootOK.
Local Notation EntryOK := lin3xs4_product.EntryOK.
Local Notation RowsOK := lin3xs4_product.RowsOK.
Local Notation topOK := lin3xs4_product.topOK.
Local Notation StopOK := lin3xs4_stop.StopOK.
Local Notation rowD := lin3f27_fold.rowD.
Local Notation finalK k := (lin3e668_law.finalCall (lin3e671_law.rootDate k)).
Local Notation secondRow := lin3i48_shape.secondRow.
Local Notation secondOcc := lin3x05_pass.secondOcc.
Local Notation slots := lin3e720_land.slots.
Local Notation SecondLaw := lin3xs4_parts.SecondLaw.
Local Notation SecondOK := (lin3xs4_parts.SecondOK).
Local Notation secondIs := lin3xe2_num.secondIs.
Local Notation horizonX := lin3e653_start.horizonX.
Local Notation d2 := lin3e437_six.secondD.
Local Notation r2 := lin3e554_source.initialUpper.
Local Notation freeAt := lin3w12_guards.freeAt.
Local Notation secondToll := lin3e786_switch.secondToll.
(* one row whose guard is lin3v13_link.rowGuardV (the tight row), then a link *)
Theorem link_tight mg d r u m v f f1 fl lo hi ws :
 lin3v13_link.rowGuardV mg d r u (u/2) m v f (lo+2*length ws) hi -> u<m -> botG (FE,3) v=f1 ->
 linkOK (mg+1)%Z (Pnx (dP d)) f1 fl lo (hi+rowGrow d r u m) ws -> linkOK mg (dP d) f fl lo hi ((d,r,u,m,v)::ws).
Proof.
 intros G Um Ev Rest q s Q H. cbn [length] in Q.
 destruct (lin3w35_link.row_linkV_lo mg d r u m v f _ hi q s G Um ltac:(lia) H) as (o1 & l1 & e1 & q1 & Run1 & M1 & W1 & W1' & V1 & D1).
 rewrite Ev in M1.
 destruct (Rest q1 e1 ltac:(lia) M1) as (o2 & l2 & e2 & q2 & Run2 & M2 & W2 & W2' & V2 & D2).
 exists (fun x:side=>o1 (o2 x)),(l1+l2),e2,q2. cbn [length lin3f27_fold.liftP lin3f27_fold.rowsGrow lin3f27_fold.rowsRuns lin3i42_low.rowsLowG].
 split;[exact (lin3i03_meter.StepM_trans _ _ _ _ _ _ _ Run1 Run2)|].
 split;[replace (mg+Z.of_nat (S (length ws)))%Z with (mg+1+Z.of_nat (length ws))%Z by lia;exact M2|].
 split;[lia|]. split;[lia|]. split;[lia|].
 intro T. rewrite D1,D2. reflexivity.
Qed.
Lemma link_nil mg P f lo hi : linkOK mg P f f lo hi [].
Proof. exact (lin3xb7_link.link_rows mg P f lo hi [] I). Qed.
Section Rows.
Variables (n0 z:nat).
Local Notation n := (S n0).
Local Notation k := (level n).
Local Notation q := (lastTurn k).
Local Notation C := (rootDate k).
Local Notation P := (upperP k).
Local Notation T := (dP (profile k (S z))).
Hypothesis Kz : k=z+7.
Hypothesis Z1 : 1<=z.
Lemma k7 : 7<=k. Proof. clear - Kz. lia. Qed.
(* SECOND ROW: what the visit leaves *)
Theorem second_law U2 f2 w2 : secondIs k U2 f2 w2 -> SecondLaw n0 C w2.
Proof.
 intros (E2 & S2 & _ & _ & _ & [(-> & Tl)|(-> & Tl & Ok)]);(split;[exact S2|]);intro U.
 - exact (lin3i08_ten.second_row k C U Tl (lin3v18_second.horizon_final k k7)).
 - exact (lin3v18_second.second_low k C U eq_refl Tl (lin3v18_second.horizon_final k k7) Ok).
Qed.
Theorem second_law_one w2 : 12<=C -> C mod 4<>3 -> SecondLaw n0 C w2 -> SecondLaw n0 (S C) w2.
Proof. intros L M (S2 & E). split;[exact S2|]. intro U. rewrite (lin3x05_one.second_same k C U L M). exact (E U). Qed.
Theorem second_law_three : lin3e786_test.secondOK k=true -> secondToll k=true -> SecondLaw n0 (S C) (secondOcc k).
Proof.
 intros S2 Tl. split;[exact S2|]. intro U.
 exact (lin3i08_ten.second_row k (S C) U Tl ltac:(pose proof (lin3v18_second.horizon_final k k7);pose proof (lin3x05_pass.final_le C);lia)).
Qed.
Definition secondLowOcc : rowD := (d2 k,r2 k,S (horizonX k),S (lin3e668_law.finalCall (S C)),lin3v18_second.lowSlot k).
Theorem second_law_three_low : lin3e786_test.secondOK k=true -> secondToll k=false -> horizonX k mod 2=1 -> lin3v18_second.lowOK k -> horizonX k<finalK k -> SecondLaw n0 (S C) secondLowOcc.
Proof.
 intros S2 Tl Od Ok J. split;[exact S2|]. intro U. destruct (Ok Od) as (Cap & Lay).
 pose proof (lin3v18_second.second_low_odd k (S C) U Tl Od ltac:(pose proof (lin3x05_pass.final_le C);lia) Cap (fun _=>Lay J)) as E.
 rewrite E. unfold secondLowOcc,lin3v18_second.lowSlot. rewrite (proj2 (Nat.eqb_eq _ _) Od). reflexivity.
Qed.
(* SECOND ROW: walkable *)
Theorem second_ok_free f w2 f2 : (let '(d,_,_,_,_):=w2 in dP d=Pnx P) -> 16*rowsGrow [w2]<=16*rowsGrow [secondRow k]+T -> freeAt 10 w2 (f,3) (f2,3) -> SecondOK n0 z f w2 f2.
Proof.
 destruct w2 as [[[[d r] u] m] v]. intros Ed Gr (Fa & Fb). split;[exact Gr|]. intros lo hi Lo Hi. cbn [lin3f27_fold.rowsGrow] in Hi. rewrite <-Ed in Lo,Hi|-*.
 apply (lin3xi2_link.link_cons 10 d r u m v (f,3) (f2,3)).
 - apply Fa;[cbn [length];clear - Lo;lia|clear - Hi;lia].
 - exact Fb.
 - apply link_nil.
Qed.
Theorem second_ok f U2 f2 w2 : secondIs k U2 f2 w2 -> SecondOK n0 z f w2 f2.
Proof. intros (_ & _ & Ed & Gr & Fr & _). apply second_ok_free;[exact Ed|exact (Nat.le_trans _ _ _ (Nat.mul_le_mono_l _ _ 16 Gr) (Nat.le_add_r _ _))|exact (Fr f)]. Qed.
Theorem second_ok_tight f U2 : Z.of_nat (horizonX k)=U2 -> (2*(8*Z.of_nat k+64)<=U2)%Z -> 5<=S (finalK k-horizonX k) -> lin3w24_tight.endsPaid k C ->
 SecondOK n0 z f (secondRow k) (lin3w12_rowg.frontOf (lin3w48_c_w12_level.slotOf U2)).
Proof.
 intros V2 B2 J5 Ends. split;[apply Nat.le_add_r|]. pose proof k7 as K.
 destruct (lin3w48_c_w12_level.slot_at (horizonX k) U2 V2 ltac:(clear - B2 V2;lia)) as (S3 & Es).
 destruct (lin3w35_second.second_tight k 10%Z f _ _ K ltac:(unfold lin3f10_guard.rOK;lia) ltac:(unfold lin3f10_guard.rOK;lia)
   ltac:(clear - B2 V2;lia) ltac:(clear - J5;lia) S3 Es Ends) as (G2 & F2).
 intros lo hi Lo Hi. unfold secondRow. cbv zeta. cbn [lin3f27_fold.rowsGrow] in Hi. unfold secondRow in Hi. cbv zeta in Hi.
 apply (link_tight 10 (d2 k) (r2 k) (horizonX k) (S (finalK k)) _ (f,3) (lin3w12_rowg.frontOf (lin3w48_c_w12_level.slotOf U2),3)).
 - apply G2;[cbn [length];change (dP (d2 k)) with (Pnx P);clear - Lo;lia|change (dP (d2 k)) with (Pnx P);clear - Hi;lia].
 - clear - J5. lia.
 - exact F2.
 - apply link_nil.
Qed.
Theorem second_law_tight : lin3e786_test.secondOK k=true -> secondToll k=true -> SecondLaw n0 C (secondRow k).
Proof. intros S2 Tl. split;[exact S2|]. intro U. exact (lin3i08_ten.second_row k C U Tl (lin3v18_second.horizon_final k k7)). Qed.
(* one more visit costs at most T/16 *)
Lemma scale_big : 64*Pnx (Pnx P)<=T /\ 64*C<=T.
Proof.
 pose proof (lin3v06_grow.coarse_all n z Kz) as (R1 & _). cbv zeta in R1.
 pose proof (lin3v05_band.top_facts k z Kz) as (HF & _ & HT & _ & _ & F1k & _). cbv zeta in HF,HT,F1k.
 assert (TP:64*Pnx (Pnx P)<=T).
 { rewrite <-(lin3i48_shape.scale_top k z). destruct z as [|z0];[lia|]. cbn [Nat.add lin3f27_fold.liftP].
   pose proof (lin3i49_form.lift_le z0 (Pnx (Pnx (Pnx (Pnx (Pnx P)))))) as L. unfold Pnx in *. lia. }
 split;[exact TP|].
 assert (FT:1024*4^(5+z)<=T).
 { refine (Nat.le_trans _ _ _ _ HT). rewrite Nat.mul_comm. apply Nat.mul_le_mono_l. lia. }
 revert FT R1. generalize T,(4^(5+z)). intros T0 F0 FT R1. lia.
Qed.
Lemma grow_more d r u v v' : u<=finalK k -> dP d=Pnx P -> 16*rowsGrow [(d,r,u,S (S (finalK k)),v)]<=16*rowsGrow [(d,r,u,S (finalK k),v')]+T.
Proof.
 intros J Ed. destruct scale_big as (TP & TC).
 cbn [lin3f27_fold.rowsGrow]. unfold lin3f27_link.rowGrow. rewrite Ed.
 replace (S (S (finalK k))-u) with (S (S (finalK k)-u)) by lia. rewrite (Nat.mul_succ_l (S (finalK k)-u)).
 cbn [lin3e716_iter.savedCount]. replace (u+(S (finalK k)-u)) with (S (finalK k)) by lia.
 pose proof (lin3w11_size.wide_half d r (S (finalK k))) as W3.
 assert (Hf:finalK k<=C/4) by (unfold lin3e668_law.finalCall;apply Nat.Div0.div_le_mono;lia).
 pose proof (Nat.div_mod_eq C 4) as D1. pose proof (Nat.div_mod_eq (S (finalK k)) 2) as D2.
 revert TP TC W3 Hf D1 D2. unfold Pnx. generalize T,C,(finalK k),(C/4),(C mod 4),(S (finalK k)/2),(S (finalK k) mod 2). intros.
 generalize dependent ((S n2-u)*(4*P+8+3)). intros. generalize dependent (savedCount d r u (u/2) (S n2-u)). intros. lia.
Qed.
Lemma final_more : 12<=C -> C mod 4=3 -> lin3e668_law.finalCall (S C)=S (finalK k).
Proof. exact (lin3x05_slot.final_next C). Qed.
Theorem second_ok_three f X F U2 : 12<=C -> C mod 4=3 -> lin3e83_law.pK k=X -> Z.of_nat (finalK k)=F -> Z.of_nat (horizonX k)=U2 ->
 lin3w48_c_w12_level.cutT k 0 U2 (F+2) X=true -> lin3w48_c_w12_level.bigT k U2=true -> SecondOK n0 z f (secondOcc k) (lin3w12_rowg.frontOf (lin3w48_c_w12_level.slotOf U2)).
Proof.
 intros L M EX EF V2 T2 B2. pose proof (lin3w48_c_w16_occrow.row_twoG k X (S (lin3e668_law.finalCall (S C))) (F+2)%Z U2 k7 EX V2
   ltac:(rewrite (final_more L M);clear - EF;lia) (lin3v18_second.horizon_final k k7) T2 B2 f) as R2.
 apply second_ok_free;[reflexivity| |exact R2].
 unfold lin3x05_pass.secondOcc,secondRow. cbv zeta. rewrite (final_more L M). apply grow_more;[exact (lin3v18_second.horizon_final k k7)|reflexivity].
Qed.
Theorem second_ok_gone f X F U2 : f<>FV -> 12<=C -> C mod 4=3 -> lin3e83_law.pK k=X -> Z.of_nat (finalK k)=F ->
 lin3w48_c_w12_level.cutT k 0 U2 (F+1) X=true -> lin3w48_c_w12_level.bigT k U2=true -> Z.of_nat (horizonX k)=U2 -> lin3xp7_gone.goneTwoT k (F+1)%Z X=true -> SecondOK n0 z f (secondOcc k) (lin3w12_rowg.frontOf (lin3w48_c_w12_level.slotOf U2)).
Proof.
 intros Nf L M EX EF Lv B2 V2 G. destruct (lin3xs4_gone.two_gone2 k X F U2 k7 EX EF Lv B2 V2 G) as (_ & Bf & Gd).
 split.
 - unfold lin3x05_pass.secondOcc,secondRow. cbv zeta. rewrite (final_more L M). apply grow_more;[exact (lin3v18_second.horizon_final k k7)|reflexivity].
 - intros lo hi Lo Hi. unfold lin3x05_pass.secondOcc in Hi|-*. cbv zeta in Hi|-*. rewrite (final_more L M) in Hi|-*. cbn [lin3f27_fold.rowsGrow] in Hi.
   apply (lin3xi2_link.link_gone 10 (d2 k) _ _ _ _ (f,3)).
   + apply Gd;[exact Nf|change (dP (d2 k)) with (Pnx P);cbn [length];clear - Lo;lia|change (dP (d2 k)) with (Pnx P);clear - Hi;lia].
   + rewrite Bf. apply link_nil.
Qed.
(* unpaid at an odd date under one more visit: lin3w48_c_w18_low.odd_free with the deadline one later *)
Theorem odd_free_more X F U2 mg fr : 12<=C -> C mod 4=3 -> lin3e83_law.pK k=X -> Z.of_nat (finalK k)=F -> lin3w48_c_w18_low.oddT k X F U2=true -> lin3w48_c_w11_tests.zeroT k 0 (F+1) X=true ->
 lin3f10_guard.rOK mg -> lin3f10_guard.rOK (mg+1) -> freeAt mg secondLowOcc (fr,3) (lin3w48_c_w18_low.lowFront (lin3w48_c_w12_level.slotOf U2),3).
Proof.
 intros L M EX EF T0 Zr R0 R1. pose proof k7 as K. destruct (lin3w48_c_w18_low.odd_facts k X F U2 K EX EF T0) as (E2 & Toll & _ & Od & Ok & J & Big & Pd & Ma & _).
 unfold secondLowOcc. rewrite (final_more L M). set (m:=S (S (finalK k))).
 assert (Mb':0<wideMarker (d2 k) (r2 k) (m-1)).
 { replace (m-1) with (S (finalK k)) by (unfold m;lia).
   apply (lin3w11_rows.row_wide k 0 _ _ (S (finalK k)) K (lin3w11_rows.row_second k K));[clear - J Big;lia|].
   exact (lin3w48_c_w11_tests.zero_test k 0 (S (finalK k)) (F+1)%Z X K EX ltac:(clear - EF;lia) Zr). }
 destruct (lin3w48_c_w18_low.low_form k m K Od Big ltac:(unfold m;lia) (proj1 (Ok Od)) Pd Ma Mb') as (Rk & Gd & Pf & Sv).
 assert (Pos:0<savedCount (d2 k) (r2 k) (S (horizonX k)) (S (horizonX k)/2) (m-S (horizonX k))) by (rewrite Sv;exact Mb').
 assert (Fr:botG (FE,3) (lin3v18_second.lowSlot k)=(lin3w48_c_w18_low.lowFront (lin3w48_c_w12_level.slotOf U2),3)).
 { pose proof (lin3w48_c_w18_low.odd_free k X F U2 mg fr K EX EF T0 R0 R1) as Old. unfold lin3w12_guards.freeAt,lin3v18_second.secondLow in Old. cbv zeta in Old. destruct Old as (_ & Old).
   pose proof (proj1 (lin3v18_slot.low_slot_odd k K Od Ok)) as Bg.
   assert (J0:S (horizonX k)<S (finalK k)) by (clear - J;lia).
   unfold lin3v11_tierows.rowFrontG2 in Old. replace (S (finalK k)-S (horizonX k)) with (S (finalK k-S (horizonX k))) in Old by lia. cbn [lin3i42_link.midG] in Old.
   exact (eq_trans (eq_sym (lin3v11_tie.botG_2 _ _ _ Bg)) Old). }
 unfold lin3w12_guards.freeAt. cbv zeta. fold m.
 assert (Bg:lin3i42_link.botOKG (dP (d2 k)) (FE,3) (lin3v18_second.lowSlot k)) by exact (proj1 (lin3v18_slot.low_slot_odd k K Od Ok)).
 assert (J1:S (horizonX k)<m) by (unfold m;lia).
 exact (lin3w03_size.cut_gen mg _ _ _ m _ fr _ J1 Bg Fr
   (fun lo hi Lo Hi=>proj1 (lin3i49_form.guard_form mg _ _ _ m _ fr lo hi R0 R1 J1 Rk Gd Pf Pos Bg Lo Hi))).
Qed.
End Rows.

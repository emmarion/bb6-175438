(* lin3ya0_z_xi2_face: lin3xi2_face, NO LEVEL CAP and THE NUMBER WIDTH A PARAMETER (class lin3ya0_width.Width).  Written by work/lin3ya0/gen.py: only the items that depend on them; the rest is imported. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3xi2_visit lin3xi2_seed lin3xi2_rear lin3xi2_shift lin3xi2_site lin3xi2_spent lin3xs6_z_xi2_spent lin3xi2_num lin3ya0_z_xi2_num lin3xi2_link lin3xs6_z_xi2_link lin3xi2_gone lin3ya0_z_xi2_gone lin3xb7_link lin3xs6_z_xb7_link lin3v18_facew lin3xs6_z_v18_facew lin3w03_size lin3xs6_z_w03_size lin3w11_size lin3xs6_z_w11_size lin3w12_guards lin3xs6_z_w12_guards lin3w12_rowg lin3xs6_z_w12_rowg lin3w48_c_w12_level lin3ya0_z_w48_c_w12_level lin3w48_c_w17_rest lin3ya0_z_w48_c_w17_rest lin3ex4_root lin3ya0_z_ex4_root lin3ex4_pass lin3xs6_z_ex4_pass lin3f34_rows lin3i49_final lin3i49_form lin3xs6_z_i49_form lin3v05_step lin3v06_coarse lin3b2_rle lin3e137_cnt lin3e20_zone lin3e221_loop lin3e223_place lin3e257_budget lin3e257_measured lin3e259_index lin3e35_kap lin3e41_tow lin3e504_hist lin3e584_row lin3e653_start lin3e659_bound lin3e668_law lin3e670_initial lin3e671_law lin3e690_price lin3e695_law lin3e699_guard lin3e705_end lin3e714_train lin3xs6_z_e714_train lin3e716_iter lin3e720_land lin3e756_wide lin3e769_width lin3e785_join lin3e786_switch lin3e787_site lin3f27_fold lin3f27_link lin3xs6_z_f27_link lin3f49_tail lin3i08_join lin3i14_e756_wide lin3i14_e785_join lin3i14_f49_tail lin3i21_kind lin3i22_rear lin3i42_link lin3xs6_z_i42_link lin3i42_low lin3i44_tape lin3xs6_z_i44_tape lin3i48_level lin3i48_shape lin3r_rules lin3v05_band lin3v05_end lin3v05_front lin3v06_grow lin3v08_fold lin3xs6_z_v08_fold lin3v10_fold lin3v11_rear lin3xs6_z_v11_rear lin3v11_tielevel lin3xs6_z_v11_tielevel lin3v13_link lin3xs6_z_v13_link lin3v13_scan lin3xs6_z_v13_scan lin3v14_face lin3xs6_z_v14_face lin3v15_empty lin3xs6_z_v15_empty lin3v15_faceg lin3xs6_z_v15_faceg lin3v15_root lin3xs6_z_v15_root lin3v18_second.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e20_zone lin3e41_tow lin3e659_bound.
Import ListNotations.
From L3 Require Import lin3e716_iter lin3e221_loop lin3e223_place lin3e257_measured lin3e259_index lin3e504_hist lin3e668_law lin3e671_law.
From L3 Require Import lin3e670_initial lin3e695_law.
From L3 Require Import lin3e699_guard.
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
From L3 Require Import lin3e699_guard lin3e671_law.
From L3 Require Import lin3e786_switch.
From L3 Require Import lin3e137_cnt lin3e223_place lin3e35_kap lin3e705_end lin3e787_site.
From L3 Require Import lin3e504_hist lin3e137_cnt lin3e787_site lin3e716_iter.
From L3 Require lin3xs6_rel lin3ya0_width.
From L3 Require Import lin3xi2_face.
Section WidthS.
Context {wdt:lin3ya0_width.Width}.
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
Local Opaque lastTurn lin3e787_visit.lastRear lin3e712_rest.previousGaps.
Local Open Scope nat_scope.
Local Opaque secondToll lin3e787_pair.pairSite lin3e787_shift.beforeShift.
Local Open Scope nat_scope.
Local Transparent lin3e787_pair.pairSite lin3e787_shift.beforeShift.
Local Opaque lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
Local Open Scope nat_scope.
Local Notation profile := lin3e584_row.profile.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation gfront := lin3i42_link.gfront.
Local Notation nextAt := lin3i22_rear.nextAt.
Local Notation Inner := lin3e756_wide.Inner.
Local Notation mk2 := (lin3e259_index.markerAt 2).
Local Notation Wk := lin3v05_end.Wk.
Local Notation jxOf := lin3v05_end.jxOf.
Local Notation lastPass := lin3xs6_z_v15_faceg.lastPass.
Local Notation secondLow := lin3v18_second.secondLow.
Local Notation FE := lin3f27_link.FE.
Local Notation FV := lin3f27_link.FV.
Local Notation F1 := lin3f27_link.F1.
Local Notation horizonX := lin3e653_start.horizonX.
Local Notation horizonY := lin3e653_start.horizonY.
Local Notation finalK k := (lin3e668_law.finalCall (lin3e671_law.rootDate k)).
Local Notation secondZ := lin3xi2_spent.secondZ.
Local Notation zeroTwo := lin3xi2_spent.zeroTwo.
Local Notation rowsRuns := lin3f27_fold.rowsRuns.
Local Notation rowsGrow := lin3f27_fold.rowsGrow.
Local Notation rowGrow := lin3f27_link.rowGrow.
Local Notation savedCount := lin3e716_iter.savedCount.
Local Notation thirdLength := lin3e565_tail.thirdLength.
Local Notation restT := lin3ya0_z_w48_c_w17_rest.restT.
Local Notation fronts := lin3w48_c_w12_level.fronts.
Local Notation slotOf := lin3w48_c_w12_level.slotOf.
Local Notation frontOf := lin3w12_rowg.frontOf.
Definition threeOK k (U2 X:Z) : bool := if lin3ya0_z_xi2_gone.goneT k ((U2-9)/4)%Z X then true else lin3ya0_z_w48_c_w11_tests.zeroT k 1 ((U2-9)/4)%Z X.
Theorem third_cut k z X U2 U3 U4 us : 7<=k -> k=z+7 -> lin3e83_law.pK k=X -> Z.of_nat (horizonX k)=U2 -> restT k z X U2 U3 U4 us=true ->
 horizonY k<thirdLength (horizonX k) /\ lin3i48_shape.cutOK (lin3e572_depth.desc (lin3e572_real.thirdData k 0)) (lin3e572_depth.base (lin3e572_real.thirdData k 0)) (horizonY k) (S (thirdLength (horizonX k))).
Proof.
 intros K Kz EX E2 T. pose proof (lin3ya0_z_w48_c_w17_rest.third_facts k z X U2 U3 U4 us) as TF.
 repeat match type of TF with ?A -> _ => specialize (TF ltac:(assumption)) end. destruct TF as (_ & J & _ & _ & Pd & _).
 split;[exact J|]. unfold lin3i48_shape.cutOK. right. rewrite (lin3i49_final.third_base k K). exact Pd.
Qed.
Theorem link_rowsZ k z X U2 U3 U4 us fr lo hi : 7<=k -> k=z+7 -> lin3e83_law.pK k=X -> Z.of_nat (horizonX k)=U2 -> zeroTwo k -> restT k z X U2 U3 U4 us=true -> threeOK k U2 X=true ->
 fronts U4 us z=F1 -> Z.to_nat (13+Z.of_nat z-536870912)+(dP (profile k (S z))+39)<=lo -> hi+2*rowsGrow (rowsZ k z)+4<=lin3e714_train.limit (Pnx (upperP k)) ->
 lin3xs6_z_xb7_link.linkOK 10 (Pnx (upperP k)) (fr,3) (F1,3) lo hi (rowsZ k z).
Proof.
 intros K Kz EX E2 Sp T Th Fl Lo Hi.
 pose proof (lin3xs6_z_xi2_spent.zero_free2 k K Sp 10 fr ltac:(unfold lin3xs6_z_f10_guard.rOK;lia) ltac:(unfold lin3xs6_z_f10_guard.rOK;lia)) as A.
 destruct (lin3ya0_z_w48_c_w17_rest.row4 k z X U2 U3 U4 us K Kz EX E2 T) as (_ & _ & C). specialize (C (frontOf (slotOf U3))).
 pose proof (lin3xs6_z_w12_guards.above_all k (fun i=>(fronts U4 us i,3)) z 13
   (fun i Hi=>proj2 (proj2 (lin3ya0_z_w48_c_w17_rest.above_at k z X U2 U3 U4 us K Kz EX E2 T i Hi)))) as Ab.
 pose proof (lin3i48_shape.scale_top k 0) as S0. cbn [Nat.add lin3f27_fold.liftP] in S0. rewrite <-S0 in Ab.
 pose proof (lin3i49_rows.dp4 k (k-7) ltac:(clear - K;lia)) as E4.
 pose proof (lin3w12_guards.aboveF_last (fun i=>(fronts U4 us i,3)) z) as La. cbv beta in La. rewrite Fl in La.
 pose proof (lin3i48_shape.scale_top k z) as St. rewrite <-St in Lo. clear St.
 pose proof (lin3i48_shape.above_len k z) as Al.
 unfold rowsZ in Hi|-*. rewrite (third_same k K) in Hi|-*. unfold secondZ,lin3xi2_spent.secondZ,lin3xs6_z_w12_guards.freeAt in *. cbv zeta in *.
 change (Pnx (upperP k)) with (dP (lin3e437_six.secondD k)) in Lo,Hi|-*.
 cbn [lin3f27_fold.rowsGrow] in Hi. cbn [Nat.add lin3f27_fold.liftP] in Lo.
 set (P2:=dP (lin3e437_six.secondD k)) in *.
 assert (P3:dP (lin3e41_fin.d4K k 0 0 0)=Pnx P2) by reflexivity.
 pose proof (lin3i49_form.lift_le z (Pnx (Pnx P2))) as L0. pose proof (lin3i49_form.lift_le (S z) (Pnx (Pnx P2))) as L1.
 pose proof (lin3i49_form.limit_mono P2 (Pnx P2) ltac:(unfold Pnx;clear;lia)) as M1. pose proof (lin3i49_form.limit_mono (Pnx P2) (Pnx (Pnx P2)) ltac:(unfold Pnx;clear;lia)) as M2.
 cbn [lin3f27_fold.liftP] in L1.
 destruct A as (A1 & A2).
 apply (lin3xs6_z_xi2_link.link_cons 10 _ _ _ _ _ (fr,3) (FE,3) (F1,3) lo hi).
 { apply A1;[fold P2;unfold Pnx in *;clear - Lo L0 L1;lia|fold P2;clear - Hi;lia]. }
 { exact A2. }
 fold P2. change (10+1)%Z with 11%Z.
 assert (Rest:forall lo hi, Z.to_nat (12+Z.of_nat (S z)-536870912)+(lin3f27_fold.liftP (S z) (Pnx (Pnx P2))+39)<=lo -> hi+2*rowsGrow (lin3i48_shape.fourthRow k::lin3i48_shape.aboveRows k z)+4<=lin3e714_train.limit (Pnx (Pnx P2)) ->
   lin3xs6_z_xb7_link.linkOK 12 (Pnx (Pnx P2)) (frontOf (slotOf U3),3) (F1,3) lo hi (lin3i48_shape.fourthRow k::lin3i48_shape.aboveRows k z)).
 { intros lo1 hi1 Lo1 Hi1.
   assert (Rw:lin3xs6_z_w03_size.rowsAll2 12 (Pnx (Pnx P2)) (frontOf (slotOf U3),3) (lin3i48_shape.fourthRow k::lin3i48_shape.aboveRows k z)
     ((fronts U4 us 0,3)::lin3w12_guards.aboveF (fun i=>(fronts U4 us i,3)) z)).
   { unfold lin3i48_shape.fourthRow in *. cbv zeta in *. destruct C as (C1 & C2). cbn [lin3xs6_z_w03_size.rowsAll2].
     split;[exact E4|]. split;[rewrite E4 in C1;exact C1|]. split;[exact C2|exact Ab]. }
   pose proof (lin3xs6_z_w03_size.all_okL2 _ _ _ _ _ lo1 (hi1+rowsGrow (lin3i48_shape.fourthRow k::lin3i48_shape.aboveRows k z)) Rw) as Ok.
   cbn [length] in Ok. rewrite Al in Ok.
   destruct (lin3xs6_z_v11_tielevel.okL2_ok _ _ _ _ _ lo1 hi1 _ (Ok Lo1 ltac:(clear - Hi1;lia)) (le_n _)) as (G & Fr).
   rewrite lin3i48_level.last_cons in Fr. rewrite <-(eq_trans Fr La). exact (lin3xs6_z_xb7_link.link_rows _ _ _ _ _ _ G). }
 unfold threeOK in Th. destruct (lin3ya0_z_xi2_gone.goneT k ((U2-9)/4)%Z X) eqn:Gn.
 - destruct (lin3ya0_z_xi2_gone.three_gone k z X U2 U3 U4 us K Kz EX E2 T Gn) as (_ & _ & Bf & G).
   rewrite <-P3. apply (lin3xs6_z_xi2_link.link_gone 11 _ _ _ _ _ (FE,3) (F1,3) lo).
   + apply G;[discriminate|rewrite P3;cbn [length];rewrite Al;unfold Pnx in *;clear - Lo L0 L1;lia|rewrite P3;clear - Hi M1;lia].
   + rewrite Bf,P3. change (11+1)%Z with 12%Z. apply Rest;[cbn [lin3f27_fold.liftP];clear - Lo;lia|cbn [lin3f27_fold.rowsGrow];clear - Hi M1 M2;lia].
 - destruct (lin3ya0_z_xi2_num.three_up k z X U2 U3 U4 us K Kz EX E2 T Th) as (_ & _ & G). specialize (G FE). rewrite (third_same k K) in G. unfold lin3xs6_z_w12_guards.freeAt in G. destruct G as (G1 & G2).
   rewrite <-P3. apply (lin3xs6_z_xi2_link.link_cons 11 _ _ _ _ _ (FE,3) (frontOf (slotOf U3),3) (F1,3) lo _).
   + apply G1;[rewrite P3;cbn [length];rewrite Al;unfold Pnx in *;clear - Lo L0 L1;lia|rewrite P3;clear - Hi M1;lia].
   + exact G2.
   + rewrite P3. change (11+1)%Z with 12%Z. apply Rest;[cbn [lin3f27_fold.liftP];clear - Lo;lia|cbn [lin3f27_fold.rowsGrow];clear - Hi M1 M2;lia].
Qed.
End WidthS.

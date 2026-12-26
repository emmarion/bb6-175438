(* lin3xr8_w48_c_w32_wide: lin3w48_c_w32_wide WITH THE BASE WIDTH A PARAMETER (class lin3xr8_width.Width). Written by work/lin3xr8/gen.py: only the items that depend on the width, text unchanged; the rest is imported from lin3w48_c_w32_wide. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3b2_rle lin3e137_cnt lin3e196_num lin3e196_train lin3e20_zone lin3e212_short lin3e221_loop lin3e223_place lin3e257_measured lin3e259_index lin3e35_kap lin3e41_tow lin3e456_mar lin3e504_hist lin3e525_plan lin3e56_memo lin3e570_row lin3e584_row lin3e594_prefix lin3e659_bound lin3e663_drift lin3e663_rate lin3e664_prefix lin3e664_solid lin3e668_law lin3e669_origin lin3e671_law lin3e672_lean lin3e675_zero lin3e695_base lin3e699_guard lin3e700_space lin3e705_end lin3e705_gate lin3e707_train lin3e712_rest lin3e714_train lin3e715_saved lin3e716_iter lin3e716_rear lin3e716_turn lin3e720_land lin3e725_tag lin3e729_slots lin3e72_ind lin3e774_residue lin3e786_switch lin3e787_pair lin3e787_stop lin3e83_law lin3e91_chain lin3f10_guard lin3f16_older lin3f27_fold lin3f27_link lin3h97_link lin3i03_meter lin3i05_law lin3i08_pass lin3i09_trail lin3i18_cap lin3i22_rear lin3i39_rows lin3i42_link lin3i42_low lin3i45_ascent lin3i45_band lin3i45_tail lin3i47_metfront lin3i47_put lin3i48_level lin3i48_shape lin3i49_form lin3r_rules lin3v05_band lin3v05_end lin3v05_front lin3v05_step lin3v06_coarse lin3v06_grow lin3v08_fold lin3v10_fold lin3v13_link lin3v13_scan lin3v15_faceg lin3v16_mfour lin3v18_facew lin3v18_second lin3w01_gen lin3w03_size lin3w11_size lin3w13_rootg lin3w23_marker lin3w48_c_w12_level lin3xr8_w48_c_w12_level lin3w48_c_w13_fold lin3w48_c_w16_fold lin3xr8_w48_c_w16_fold lin3w48_c_w16_occrow lin3xr8_w48_c_w16_occrow lin3x01_empty lin3x01_last lin3x05_case lin3x05_cross lin3x05_face lin3x05_guard lin3x05_last lin3x05_pass lin3x05_shape lin3x05_site lin3x05_slot.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e20_zone lin3e41_tow lin3e570_row lin3e594_prefix lin3e659_bound lin3e663_drift lin3e664_solid lin3e664_prefix lin3e672_lean lin3e675_zero.
Import ListNotations.
From L3 Require Import lin3e716_rear lin3e716_turn lin3e716_iter lin3e221_loop lin3e223_place lin3e257_measured lin3e259_index lin3e504_hist lin3e525_plan lin3e668_law lin3e669_origin lin3e671_law.
From L3 Require Import lin3e695_base.
From L3 Require Import lin3e91_chain lin3e699_guard lin3e700_space lin3e712_rest.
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
From L3 Require Import lin3e35_kap lin3e223_place lin3e672_lean lin3e91_chain.
Import ListNotations.
From L3 Require Import lin3e700_space.
From L3 Require Import lin3e91_chain lin3e699_guard lin3e671_law lin3e712_rest.
From L3 Require Import lin3e786_switch lin3e787_stop lin3e787_pair.
From L3 Require Import lin3e137_cnt lin3e223_place lin3e83_law lin3e35_kap lin3e700_space lin3e705_end lin3e91_chain lin3e787_stop lin3e787_pair.
From L3 Require Import lin3e672_lean lin3e570_row lin3e504_hist lin3e137_cnt lin3e91_chain lin3e669_origin lin3e695_base lin3e525_plan lin3e787_pair lin3e700_space lin3e705_gate lin3e716_turn lin3e716_rear lin3e716_iter lin3e712_rest lin3i45_band lin3i45_ascent lin3i45_tail.
From L3 Require lin3xr8_width.
From L3 Require Import lin3w48_c_w32_wide.
Section WidthS.
Context {wdt:lin3xr8_width.Width}.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL.
Local Open Scope nat_scope.
Local Opaque rootDate.
Local Open Scope nat_scope.
Local Opaque lin3e669_align.rootLen passGaps.
Local Open Scope nat_scope.
Local Opaque lin3e696_room.lastRoom lastTurn rearAfter lin3e716_seed.rootSeed.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque upperP.
Local Open Scope nat_scope.
Local Opaque lastTurn lin3e787_visit.lastRear previousGaps.
Local Open Scope nat_scope.
Local Opaque secondToll pairSite lin3e787_shift.beforeShift.
Local Open Scope nat_scope.
Local Transparent pairSite lin3e787_shift.beforeShift.
Local Opaque lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
Local Open Scope nat_scope.
Local Notation profile := lin3e584_row.profile.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation mk2 := (lin3e259_index.markerAt 2).
Local Notation finalK k := (lin3e668_law.finalCall (lin3e671_law.rootDate k)).
Local Notation levelT := lin3xr8_w48_c_w12_level.levelT.
Local Notation secondOcc := lin3x05_pass.secondOcc.
Local Notation rowsW := lin3v18_facew.rowsW.
Local Notation guardsFW := lin3v18_facew.guardsFW.
Local Notation winFW := lin3v18_facew.winFW.
Local Notation frontFW := lin3v18_facew.frontFW.
Local Notation slots := lin3e720_land.slots.
Local Notation occCase := lin3x05_site.occCase.
Local Notation occRear := lin3x05_site.occRear.
Local Notation occSite := lin3x05_site.occSite.
Local Notation uWide := lin3v16_mfour.uWide.
Local Open Scope nat_scope.
Theorem occ_rowsO2 n z X F U2 U3 U4 us qe h :
 let k:=level n in let q:=lastTurn k in let u:=turnsLeft (S n) h in
 7<=k -> k=z+7 -> rootDate k mod 4=3 -> (lin3x05_guard.contact k<=4*4^Z.of_nat (upperP k))%Z ->
 pK k=X -> Z.of_nat (finalK k)=F -> levelT k z X F U2 U3 U4 us=true -> lin3xr8_w48_c_w12_level.cutT k 0 U2 (F+2)%Z X=true ->
 lin3w48_c_w12_level.fronts U4 us z=lin3f27_link.F1 ->
 18+4*q<=h<=18+4*q+4 -> PK k+3+u*(PK k+3)<=qe -> qe<=lin3e456_mar.sweep_size (S n)+4*PK k+11+u*(PK k+3)+2*q+20 ->
 let C:=S (rootDate k) in let gr:=lin3f27_link.rowGrow (lowD k 3) (lin3e504_hist.due k 0) C (S (S q)) in
 Pnx (upperP k)+39<=qe-(2*(3+z)+1)+2*(3+z)+1 /\ qe+gr+3<=lin3e714_train.limit (upperP k) /\
 lin3x05_last.rowsO n z (lin3i42_link.botG (lin3f27_link.FE,3) (slots k C)) qe (qe-(2*(3+z)+1)) qe (qe+gr+lin3f27_fold.rowsGrow (rowsW k z (secondOcc k))) gr (lin3w48_c_w13_fold.rowFs U2 U3 U4 us z).
Proof.
 intros k q u K Kz M3 Band EX EF T T2 Fl Hh Q1 Q2.
 destruct (occ_sizes2 n z qe h Kz Hh Q1 Q2) as (S1 & S2 & S3 & _). fold k in S1,S2,S3. fold q in S1,S2,S3.
 pose proof (lin3w03_size.root_floor k z) as Rf.
 assert (C12:12<=rootDate k).
 { pose proof (lin3x05_shape.root_big n z Kz) as Bg. fold k in Bg. clear - Bg;lia. }
 assert (Fr:lin3i42_link.botG (lin3f27_link.FE,3) (slots k (S (rootDate k)))=(lin3f27_link.FE,3)).
 { destruct (lin3x05_guard.occ_slots k K C12 ltac:(clear - M3;pose proof (Nat.div_mod_eq (rootDate k) 4);pose proof (Nat.div_mod_eq (rootDate k) 2);pose proof (Nat.mod_upper_bound (rootDate k) 2 ltac:(lia));lia) Band) as (_ & [(M1 & _)|(_ & A)]);[|exact A].
   exfalso. clear - M1 M3. lia. }
 destruct (lin3xr8_w48_c_w12_level.parts k z X F U2 U3 U4 us K Kz T) as (_ & B2 & _).
 destruct (lin3xr8_w48_c_w12_level.row2 k z X F U2 U3 U4 us K Kz EX EF T) as (V2 & _).
 pose proof (lin3xr8_w48_c_w16_occrow.row_twoG k X (S (lin3e668_law.finalCall (S (rootDate k)))) (F+2)%Z U2 K EX V2
   ltac:(rewrite (lin3x05_slot.final_next _ C12 M3);clear - EF;lia) (lin3v18_second.horizon_final k K) T2 B2) as R2.
 cbv zeta. fold k. fold q.
 split;[|split;[exact S3|]].
 { revert S1 Rf. clear. generalize (dP (profile k (S z))) (Pnx (upperP k)). intros. lia. }
 rewrite Fr. unfold lin3x05_last.rowsO. cbv zeta. fold k.
 split;[|split;[apply le_n|split;[clear - S1;lia|]]].
 - apply (lin3w03_size.all_okL2 (rowsW k z (secondOcc k)) (lin3w48_c_w13_fold.rowFs U2 U3 U4 us z) 10%Z (Pnx (upperP k)) (lin3f27_link.FE,3)).
   + pose proof (lin3xr8_w48_c_w12_level.level_rows k z X F U2 U3 U4 us K Kz EX EF T lin3f27_link.FE) as Rows.
     unfold lin3i48_shape.rowsOf,lin3i48_shape.secondRow in Rows. cbv zeta in Rows. cbn [lin3w03_size.rowsAll2] in Rows. destruct Rows as (_ & _ & _ & Rest).
     destruct (R2 lin3f27_link.FE) as (G2 & E2).
     unfold lin3v18_facew.rowsW,secondOcc,lin3w48_c_w13_fold.rowFs. cbv zeta. cbn [lin3w03_size.rowsAll2].
     split;[reflexivity|]. split;[exact G2|]. split;[exact E2|exact Rest].
   + rewrite lin3v18_facew.rowsW_len,(lin3i48_shape.scale_top k z). clear - S1. lia.
   + clear - S2. lia.
 - exact (lin3w48_c_w13_fold.last_front U2 U3 U4 us z _ Fl).
Qed.
Theorem occ_wide_level n0 z (src:Q*tape) X F U2 U3 U4 us :
 let n:=S n0 in let k:=level n in let q:=lastTurn k in
 k=z+7 -> k mod 4=2 -> 1<=z -> (Z.of_nat z+16<=1073741824)%Z ->
 wideFour k q -> rootDate k mod 4=3 -> lin3x05_case.lowBand k \/ lin3e774_residue.middle (dP (lowD k 3)) (lin3x05_guard.contact k) ->
 (64<=pK k)%Z -> pK k=X -> Z.of_nat (finalK k)=F -> levelT k z X F U2 U3 U4 us=true -> lin3xr8_w48_c_w12_level.cutT k 0 U2 (F+2)%Z X=true ->
 lin3w48_c_w12_level.fronts U4 us z=lin3f27_link.F1 ->
 c0 -[tm]->+ src -> lin3i22_rear.nextAt n0 z false (lin3v05_end.Wk n z) src ->
 exists dst,src -[tm]->+ dst /\ lin3i22_rear.nextAt n (S z) false (lin3v05_end.Wk (S n) (S z)) dst.
Proof.
 intros n k q Kz K4 Z1 Zb W M3 Band X64 EX EF T T2 Fl Start Nx. assert (K:7<=k) by (clear - Kz Z1;lia).
 pose proof (lin3w13_rootg.zero_wide k K X64 W) as Pos.
 pose proof (lin3w23_marker.last_marker k K X64) as Lq.
 destruct (lin3xr8_w48_c_w12_level.row2 k z X F U2 U3 U4 us K Kz EX EF T) as (_ & Tl & _).
 assert (Rt:lin3x05_cross.occRoot k).
 { destruct Band as [L|M];[exact (lin3x05_shape.occ_root_low n z Kz M3 L Tl Lq)|exact (lin3x05_shape.occ_root_middle n z Kz M3 M Tl Lq)]. }
 pose proof (lin3xr8_w48_c_w16_fold.occ_entry n z X F U2 U3 U4 us K Kz EX EF T Rt) as Ew.
 destruct Rt as (Case & X4 & Big & _ & _).
 destruct (lin3x01_last.wide_turns n z Kz) as [_ _].
 assert (Eu:uWide n=turnsLeft (S n) (18+4*q+4)).
 { unfold uWide,lin3v16_mfour.uWide,lin3e705_gate.tailPairs. fold k q. f_equal. clear. lia. }
 assert (Eq:lin3i48_level.qeOf n=lin3e456_mar.sweep_size (S n)+PK k+3+turnsLeft (S n) (18+4*q+4)*(PK k+3)+tailWait q).
 { rewrite <-Eu. reflexivity. }
 assert (Hh:18+4*q<=18+4*q+4<=18+4*q+4) by (clear;lia).
 assert (Q1:PK k+3+turnsLeft (S n) (18+4*q+4)*(PK k+3)<=lin3i48_level.qeOf n) by (rewrite Eq;clear;lia).
 assert (Q2:lin3i48_level.qeOf n<=lin3e456_mar.sweep_size (S n)+4*PK k+11+turnsLeft (S n) (18+4*q+4)*(PK k+3)+2*q+20).
 { rewrite Eq. unfold lin3e705_gate.tailWait. generalize (turnsLeft (S n) (18+4*q+4)*(PK k+3)). clear. intros. lia. }
 destruct (occ_rowsO2 n z X F U2 U3 U4 us _ _ K Kz M3 X4 EX EF T T2 Fl Hh Q1 Q2) as (Lo & Hi & (Ok & Sum & Win & Fs)). fold k q in Lo,Hi,Ok,Sum,Win,Fs.
 assert (Nf:lin3i48_level.frOf n<>lin3f27_link.FV).
 { unfold lin3i48_level.frOf,lin3i39_rows.entryFront. cbv zeta. destruct (negb _);discriminate. }
 destruct (occ_guard2 k (lin3i48_level.frOf n) _ _ K Case X4 Big Pos Nf Lo Hi) as (Cq & Hm & G).
 assert (Gd:guardsFW n z (lin3i48_level.frOf n) (lin3i48_level.qeOf n) (S (rootDate k)) (slots k (S (rootDate k))) (S (S q)) (mk2 (S (rootDate k))) (secondOcc k)
   (lin3i48_level.qeOf n-(2*(3+z)+1)) (lin3i48_level.qeOf n)
   (lin3i48_level.qeOf n+lin3f27_link.rowGrow (lowD k 3) (lin3e504_hist.due k 0) (S (rootDate k)) (S (S q))+lin3f27_fold.rowsGrow (rowsW k z (secondOcc k))) (lin3w48_c_w13_fold.rowFs U2 U3 U4 us z)).
 { unfold guardsFW,lin3v18_facew.guardsFW. cbv zeta. fold k q.
   split;[clear - Cq;lia|]. split;[exact Hm|]. split;[exact Nf|]. split;[exact G|]. split;[exact Ok|]. split;[exact Sum|]. split;[exact Win|exact Fs]. }
 assert (N4:4<=n) by (clear - Kz Z1;unfold k,level in Kz;lia).
 assert (O:Nat.odd (S n)=true).
 { apply lin3v05_step.odd_two. replace (n+4) with k by (unfold k,level;lia). exact K4. }
 pose proof (lin3v16_mfour.turns_wide n) as (T1 & T1').
 assert (QW:uWide n*(PK k+3)+2*q+7<=lin3i48_level.qeOf n /\ lin3i48_level.qeOf n<=uWide n*(PK k+3)+2*q+16*(PK k+3)+40).
 { rewrite Eq,<-Eu. pose proof (lin3i18_cap.scale_rel (S n) ltac:(clear - N4;lia)) as S1.
   replace (S n+4) with (S (level n)) in S1 by (unfold level;clear;lia).
   rewrite (lin3e212_short.next_scale (level n) ltac:(unfold level;clear;lia)) in S1.
   assert (EP:PK (level n)=2*P0K (level n)+2) by reflexivity.
   unfold lin3e456_mar.sweep_size,lin3e196_train.shortP,lin3e196_num.sizeC,lin3e705_gate.tailWait. fold k in S1,EP.
   revert S1 EP. generalize (lin3e56_memo.lp (lin3e72_ind.seqL (S n))) (uWide n*(PK k+3)). clear. intros. lia. }
 pose proof (front_bandO2 n z _ _ _ _ _ _ _ _ _ (uWide n) Kz (conj (le_S _ _ (le_n _)) (le_n _)) Gd T1 T1' (proj1 QW) (proj2 QW)) as Fr.
 exact (lin3x05_face.face_stepO n0 z _ _ _ _ _ _ _ _ src _ _ _ _ Kz N4 Z1 Zb Ew
   (lin3xr8_w48_c_w12_level.shape_of n z X F U2 U3 U4 us K Kz EX EF T)
   (occ_wide_stop n z Kz K4 W Case Pos Tl) Gd Fr
   (lin3v05_end.cap_step n (S z) ltac:(clear - N4;lia) O) Start Nx).
Qed.
End WidthS.

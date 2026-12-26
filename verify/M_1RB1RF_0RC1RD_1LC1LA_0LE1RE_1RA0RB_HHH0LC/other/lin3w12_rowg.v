From L3 Require lin3e20_zone lin3e227_upper lin3e38_lvl lin3e40_w4 lin3e41_fin lin3e41_tow lin3e42_fast lin3e437_six lin3e554_source lin3e565_seed lin3e565_tail lin3e566_law lin3e570_row lin3e584_plan lin3e584_row lin3e641_begin lin3e653_find lin3e653_site lin3e653_start lin3e659_bound lin3e668_law lin3e671_law lin3e714_train lin3e716_iter lin3e722_price lin3e725_tag lin3e729_caller lin3e735_plain lin3f10_guard lin3f26_base lin3f27_link lin3f59_rows lin3h97_row lin3h97_scan lin3i12_fee lin3i12_outer lin3i12_rows lin3i17_zone lin3i42_link lin3i49_form lin3i49_rows lin3v11_tierows lin3w01_ties lin3w03_rows lin3w03_size.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone lin3e38_lvl lin3e41_tow lin3e227_upper lin3e659_bound lin3e671_law lin3e714_train.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque rootDate lin3e573_order.valueAt wideMarker.
From L3 Require Import lin3e716_iter.
Local Open Scope nat_scope.
Local Opaque lin3e27_geo.lam2.
Local Open Scope nat_scope.
Local Opaque rootDate lin3e573_order.valueAt wideMarker.
From L3 Require Import lin3e653_find lin3e671_law.
Local Open Scope nat_scope.
Local Opaque rootDate lin3e573_order.valueAt wideMarker.
From L3 Require Import lin3e668_law lin3e42_fast lin3e722_price lin3f10_guard.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
From L3 Require Import lin3e41_fin lin3e437_six lin3e554_source lin3e42_fast lin3e653_start lin3e565_tail lin3e565_seed lin3e570_row lin3e714_train lin3e725_tag lin3e722_price.
Local Open Scope nat_scope.
Local Opaque horizonX initialUpper lin3e93_sweep.p4 lin3e111_marg.BQ.
From L3 Require Import lin3f26_base.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
From L3 Require Import lin3e41_tow lin3e42_fast.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e227_upper lin3e671_law.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured.
From L3 Require Import lin3f10_guard lin3e659_bound lin3e716_iter lin3e714_train lin3e653_find.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate wideMarker lin3e137_cnt.cntA lin3e786_fields.rootBottom.
From L3 Require Import lin3e38_lvl lin3e653_start lin3e437_six lin3e554_source lin3e725_tag lin3e668_law.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate wideMarker lin3e137_cnt.cntA lin3e786_fields.rootBottom rearAfter horizonX.
From L3 Require Import lin3f26_base lin3e729_caller lin3f27_link.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
From L3 Require Import lin3e653_start lin3e20_zone lin3f27_link.
Import ListNotations.
From L3 Require Import lin3e584_row.
Local Open Scope nat_scope.
Local Opaque horizonX lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e35_kap.P0K lin3e137_cnt.cntA Z.pow.
From L3 Require Import lin3e570_row lin3f27_link lin3e659_bound lin3e729_caller lin3e716_iter lin3e725_tag lin3e566_law lin3e41_fin lin3e40_w4 lin3f59_rows lin3e735_plain lin3e653_site lin3e653_find lin3e653_start lin3e565_tail.
Local Open Scope nat_scope.
Local Opaque horizonX horizonY lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e35_kap.P0K lin3e137_cnt.cntA Z.pow wideMarker lin3e573_order.valueAt rowPrice tollL rowFund returnFields rowGrow midLow rowFront botMg limitAt fourthAge.
From L3 Require Import lin3e566_law lin3e641_begin lin3e722_price.
Local Open Scope nat_scope.
Local Notation FE := lin3f27_link.FE.
Local Notation FV := lin3f27_link.FV.
Local Notation F1 := lin3f27_link.F1.
Local Notation profile := lin3e584_row.profile.
Local Notation amount := lin3e584_plan.amount.
Local Notation rowGuardG2 := lin3v11_tierows.rowGuardG2.
Local Notation rowFrontG2 := lin3v11_tierows.rowFrontG2.
Local Notation rOK := lin3f10_guard.rOK.
Definition frontOf (s:nat) : lin3f27_link.front := match s with 0=>FE | 1=>FV | _=>F1 end.
Definition freeRow (mg:Z) (d:ldat) (r:Z) (u m:nat) (fr:lin3f27_link.front) (s:nat) : Prop :=
 (forall lo hi,Pnx (dP d)+39<=lo -> hi+lin3f27_link.rowGrow d r u m+4<=lin3e714_train.limit (dP d) ->
   rowGuardG2 mg d r u m (returnFields d r u) (fr,3) lo hi) /\
 rowFrontG2 d r u m (returnFields d r u) (fr,3)=(frontOf s,3).
Lemma slot_any d r j s u : RegA (dP d) -> dP d mod 4=0 -> (2<=dlam d)%Z -> s<=3 -> u=thirdDate j+s ->
 (forall i,1<=i<u -> earlyPrice (dP d) (rowPrice d r i)) ->
 lin3i42_link.botOKG (dP d) (FE,3) (returnFields d r u) /\
 lin3i42_link.botG (FE,3) (returnFields d r u)=(frontOf s,3).
Proof.
 intros R D4 L S -> Pay. destruct s as [|[|[|[|s]]]].
 - rewrite Nat.add_0_r in *. exact (lin3i49_form.slot_none d r j R D4 L Pay).
 - refine (lin3i49_form.slot_fee d r R D4 L (thirdDate j+1) _ Pay).
   rewrite (lin3w01_ties.len_of _ j 1) by (unfold thirdDate;lia). lia.
 - exact (lin3i49_form.slot_word d r j R D4 L Pay).
 - exact (lin3i49_form.slot_pair d r j R D4 L Pay).
 - exfalso. lia.
Qed.
Lemma cut_core mg d r u m fr j s :
 rOK mg -> rOK (mg+1) -> RegA (dP d) -> dP d mod 4=0 -> (2<=dlam d)%Z -> s<=3 -> u=thirdDate j+s -> u<m ->
 (forall i,1<=i<u -> earlyPrice (dP d) (rowPrice d r i)) ->
 lin3h97_row.rowOK d r u -> lin3h97_scan.guardsW d r u (u/2) (m-u) ->
 pricesFit d r m (savedCount d r u (u/2) (m-u)) -> savedCount d r u (u/2) (m-u)=wideMarker d r (m-1) ->
 0<wideMarker d r (m-1) -> freeRow mg d r u m fr s.
Proof.
 intros R0 R1 R D4 L S U J Pay Ok Gd Pf Sv Last.
 destruct (slot_any d r j s u R D4 L S U Pay) as (Bg & Fb).
 assert (Pos:0<savedCount d r u (u/2) (m-u)) by (rewrite Sv;exact Last).
 exact (lin3w03_size.cut_gen mg d r u m _ fr _ J Bg Fb
   (fun lo hi Lo Hi=>proj1 (lin3i49_form.guard_form mg d r u m _ fr lo hi R0 R1 J Ok Gd Pf Pos Bg Lo Hi))).
Qed.
Theorem cut_two k mg fr j s :
 let d:=secondD k in let r:=initialUpper k in let u:=horizonX k in let m:=S (lin3e668_law.finalCall (lin3e671_law.rootDate k)) in
 7<=k -> rOK mg -> rOK (mg+1) -> s<=3 -> u=thirdDate j+s -> u<m -> 2*(8*k+64)<=u ->
 (tollL (dP d)<=rowPrice d r u)%Z -> wideMarker d r u+2<=u/2 -> 0<wideMarker d r (m-1) -> freeRow mg d r u m fr s.
Proof.
 intros d r u m K R0 R1 S U J Big Toll A Last.
 destruct (lin3i12_outer.second_form k K Big ltac:(fold u;unfold m in J;clear - J;lia) Toll A Last) as (Ok & Gd & Pf & Sv).
 refine (cut_core mg d r u m fr j s R0 R1 (regA_PL k 2 ltac:(clear - K;lia)) (proj1 (proj2 (plain_second k K)))
   (lin3e40_w4.lamT_ge 1) S U J _ Ok Gd Pf Sv Last).
 intros i I. exact (lin3f26_base.second_early k i K (proj1 I) (proj2 I)).
Qed.
Theorem cut_three k mg fr j s :
 let d:=d4K k 0 0 0 in let r:=thirdValue k 0 in let u:=horizonY k in let m:=thirdLength (horizonX k) in
 7<=k -> rOK mg -> rOK (mg+1) -> s<=3 -> u=thirdDate j+s -> u<m -> 2*(8*k+64)<=u ->
 (tollL (PL k 3)<=rowPrice d r u)%Z -> wideMarker d r u+2<=u/2 -> 0<wideMarker d r (m-1) -> freeRow mg d r u m fr s.
Proof.
 intros d r u m K R0 R1 S U J Big Toll A Last.
 destruct (lin3i12_rows.third_form k K Big J Toll A Last) as (Ok & Gd & Pf & Sv).
 refine (cut_core mg d r u m fr j s R0 R1 (regA_PL k 3 ltac:(clear - K;lia)) (proj1 (proj2 (plain_third k K)))
   third_growth S U J _ Ok Gd Pf Sv Last).
 intros i I. exact (lin3i49_rows.third_early k i K (proj1 I) (proj2 I)).
Qed.
Theorem cut_four k a mg fr j s :
 let d:=profile k 0 in let r:=amount k 0 in let u:=fourthAge k in let m:=thirdLength (horizonY k) in
 k=a+7 -> rOK mg -> rOK (mg+1) -> s<=3 -> u=thirdDate j+s -> u<m -> 2*(8*k+80)<=u ->
 (tollL (PL k 4)<=rowPrice d r u)%Z -> wideMarker d r u+2<=u/2 -> 0<wideMarker d r (m-1) -> freeRow mg d r u m fr s.
Proof.
 intros d r u m Ek R0 R1 S U J Big Toll A Last. assert (K:7<=k) by (clear - Ek;lia).
 destruct (lin3i12_outer.fourth_form k a Ek Big J Toll A Last) as (Ok & Gd & Pf & Sv).
 pose proof (lin3w03_rows.fourth_basic k K) as B. pose proof B as (_ & R & Pl & _).
 destruct (fourth_credit k a Ek) as (_ & Lm & _).
 refine (cut_core mg d r u m fr j s R0 R1 R (proj1 (proj2 Pl)) _ S U J _ Ok Gd Pf Sv Last).
 - unfold d. rewrite Lm. exact (lin3e40_w4.lamT_ge _).
 - intros i I. exact (lin3i12_fee.basic_early _ _ _ _ _ i B I).
Qed.
Theorem cut_prof k z a m mg fr j s :
 let d:=profile k z in let r:=amount k z in let u:=limitAt d r m in
 1<=z -> k=z+a+6 -> rOK mg -> rOK (mg+1) -> s<=3 -> u=thirdDate j+s -> u<m -> 2*(8*k+64+8*S (S (S z)))<=u ->
 (tollL (dP d)<=rowPrice d r u)%Z -> wideMarker d r u+2<=u/2 -> 0<wideMarker d r (m-1) -> freeRow mg d r u m fr s.
Proof.
 intros d r u m' Ek R0 R1 S U J Big Toll A Last. assert (K:7<=k) by (clear - Ek m';lia).
 destruct (lin3i49_form.profile_form k z a m m' Ek Big J Toll A Last) as (Ok & Gd & Pf & Sv).
 pose proof (lin3f59_rows.profile_basic k z m K ltac:(clear - Ek;lia)) as B.
 change (lin3f59_rows.basicRow (d,r,u,m,returnFields d r u)) in B. pose proof B as (_ & R & Pl & _).
 refine (cut_core mg d r u m fr j s R0 R1 R (proj1 (proj2 Pl)) (lin3i17_zone.lam_profile k z a m' Ek) S U J _ Ok Gd Pf Sv Last).
 intros i I. exact (lin3i12_fee.basic_early _ _ _ _ _ i B I).
Qed.

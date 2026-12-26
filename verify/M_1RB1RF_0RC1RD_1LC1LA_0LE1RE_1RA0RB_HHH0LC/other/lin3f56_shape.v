From L3 Require lin3e20_zone lin3e41_tow lin3e42_fast lin3e565_seed lin3e565_tail lin3e566_core lin3e570_block lin3e570_row lin3e659_bound lin3e695_drop lin3e714_train lin3e716_iter lin3e722_price lin3e725_tag lin3e729_caller lin3e735_fee lin3e735_only lin3e735_read lin3e735_train lin3e736_bare lin3f10_guard lin3f23_bottom lin3f26_generic lin3f27_link lin3f54_fee lin3f55_rows.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone lin3e41_tow lin3e659_bound lin3e714_train.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt wideMarker.
From L3 Require Import lin3e716_iter lin3e695_drop.
Local Open Scope nat_scope.
Local Opaque lin3e27_geo.lam2.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt wideMarker.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt wideMarker.
From L3 Require Import lin3e42_fast lin3e722_price lin3f10_guard.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
From L3 Require Import lin3e42_fast lin3e565_tail lin3e566_core lin3e565_seed lin3e570_row lin3e570_block lin3e714_train lin3e725_tag lin3e722_price lin3e736_bare.
Local Open Scope nat_scope.
Local Opaque lin3e653_start.horizonX lin3e554_source.initialUpper lin3e93_sweep.p4 lin3e111_marg.BQ.
From L3 Require Import lin3f23_bottom lin3f26_generic.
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
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e699_pin.measured.
From L3 Require Import lin3f10_guard lin3e659_bound lin3e716_iter lin3e714_train.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate wideMarker lin3e137_cnt.cntA.
From L3 Require Import lin3e725_tag lin3f23_bottom.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate wideMarker lin3e137_cnt.cntA rearAfter lin3e653_start.horizonX.
From L3 Require Import lin3e729_caller lin3f26_generic lin3f27_link.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
From L3 Require Import lin3f27_link lin3f54_fee lin3f55_rows lin3e735_only lin3e735_train lin3e735_read lin3e735_fee lin3e725_tag lin3e729_caller lin3f23_bottom lin3e736_bare lin3e570_block lin3e722_price lin3e695_drop.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
Lemma bot_none d r u fr :
 let P:=dP d in let j:=thirdLength u in
 RegA P -> P mod 4=0 -> (2<=dlam d)%Z -> u=thirdDate j ->
 (forall i,localDate j<i<u -> earlyPrice P (rowPrice d r i)) ->
 botGuard2 P fr (returnFields d r u).
Proof.
 intros P j R D Lm U Pay.
 pose proof (gap_reserve d r (localDate j) R D ltac:(intros i I;apply Pay;unfold thirdDate,localDate in *;lia)) as T.
 rewrite (kept_gap d r j Lm) in T.
 unfold returnFields. cbv zeta. fold j. replace (u-thirdDate j) with 0 by lia. exact T.
Qed.
Lemma bot_word d r u :
 let P:=dP d in let j:=thirdLength u in
 RegA P -> P mod 4=0 -> (2<=dlam d)%Z -> u=S (S (thirdDate j)) ->
 (forall i,localDate j<i<u -> earlyPrice P (rowPrice d r i)) ->
 botGuard2 P FE (returnFields d r u).
Proof.
 intros P j R D Lm U Pay. pose proof (proj1 (proj1 R)) as L976.
 assert (H4:thirdDate j=localDate j+4) by (unfold thirdDate,localDate;lia).
 assert (L128:128<=P) by lia.
 destruct (middle_paid d r (localDate j) R D ltac:(intros i I;apply Pay;lia)) as (_ & Pb & Rb).
 rewrite (kept_gap d r j Lm),<-H4 in Pb,Rb.
 unfold returnFields. cbv zeta. fold j. replace (u-thirdDate j) with 2 by lia.
 rewrite (just_two d r (thirdDate j) _ ltac:(unfold thirdDate;replace (9+4*j) with (1+(j+2)*4) by lia;rewrite Nat.Div0.mod_add;reflexivity)).
 cbn. split;[reflexivity|]. split.
 - fold P. unfold bigGap,middleFee.
   pose proof (fun q Q=>gap_large P (rowPrice d r (S (thirdDate j))) q R D L128 (Pay (S (thirdDate j)) ltac:(lia)) Q) as G.
   cbv zeta in G. split;[intros q Q;exact (proj1 (proj1 (G q Q)))|].
   assert (Z0:0<=lin3e714_train.limit (2*P+1)) by lia.
   split;[exact (proj2 (proj1 (G 0 Z0)))|exact (proj2 (G 0 Z0))].
 - fold P. unfold wordOK. cbv zeta.
   pose proof (fun q Q=>merged_word P _ q R L128 Pb Rb Q) as H. cbv zeta in H.
   assert (Z0:0<=lin3e714_train.limit (2*P+1)) by lia.
   destruct (H 0 Z0) as (B & _ & N).
   split;[exact B|]. split;[|split;[exact (proj2 (proj1 (proj2 (H 0 Z0))))|exact N]].
   intros q Q. exact (proj1 (proj1 (proj2 (H q Q)))).
Qed.
Definition frontFits fr u :=
 match u mod 4 with 1=>True | 2=>fr<>FV | 3=>fr=FE | _=>False end.
Theorem quiet_guard mg d r u fr lo hi :
 let P:=dP d in
 rOK mg -> rOK (mg+2) -> RegA P -> plainRow d r -> (4*dM d<=4^Z.of_nat P)%Z -> linedUp d ->
 9<=u -> (forall i,i<u -> rowFund d r i) ->
 frontFits (afterGaps fr (u/2)) u ->
 64<=lo -> Pnx P+37<=lo+u/2 -> hi+(u/2+u/2+3*P+10)+3<=limit P ->
 rowGuard2 mg d r u u (returnFields d r u) fr lo hi.
Proof.
 intros P R0 R2 R A M Ln U9 Fund Fr Lo Mid Hi.
 pose proof (proj1 (proj1 R)) as L976. pose proof (proj1 (proj2 A)) as D. fold P in D.
 pose proof (proj1 (proj2 (proj1 (proj1 A)))) as Lm.
 set (j:=thirdLength u).
 assert (J:thirdDate j<=u<thirdDate j+4).
 { unfold j,thirdLength,thirdDate. pose proof (Nat.div_mod (u-9) 4 ltac:(lia)).
   pose proof (Nat.mod_upper_bound (u-9) 4 ltac:(lia)). lia. }
 assert (Pay:forall i,localDate j<i<u -> earlyPrice P (rowPrice d r i)).
 { intros i I. destruct (lin3e570_block.price_bounds _ _ _ (Fund i ltac:(lia))) as [L0 U0].
   split;[exact L0|]. split;[lia|].
   exact (plain_digit d r i (i/2) A ltac:(pose proof (Nat.Div0.mul_div_le i 2);unfold localDate in I;lia)). }
 unfold rowGuard2. cbv zeta. unfold midLow,rowGrow. rewrite Nat.sub_diag. cbn [savedCount midFront].
 split;[exact R0|]. split;[exact R2|]. split;[fold P;lia|]. split;[exact Ln|].
 split;[intro F;lia|]. split;[intros a F;lia|].
 split;[exact (original_prices d r u A ltac:(lia) (marker_room d R M) (Fund (u-1) ltac:(lia)))|].
 split;[intro F;lia|].
 split;[|fold P;lia].
 fold P. unfold frontFits in Fr. unfold thirdDate in J.
 pose proof (Nat.div_mod u 4 ltac:(lia)) as Eu. pose proof (Nat.mod_upper_bound u 4 ltac:(lia)) as Bu.
 assert (Ej:thirdDate j=9+4*j) by reflexivity.
 destruct (u mod 4) as [|[|[|[|s]]]] eqn:Em;try contradiction;try lia.
 - exact (bot_none d r u _ R D Lm ltac:(fold j;lia) Pay).
 - exact (proj1 (phase_one_guard d r u _ R D Lm ltac:(fold j;lia) ltac:(intros i I;apply Pay;fold j in I;unfold localDate in *;lia)) Fr).
 - rewrite Fr. exact (bot_word d r u R D Lm ltac:(fold j;lia) Pay).
Qed.
Lemma bot_returned d r u fr :
 let P:=dP d in
 RegA P -> plainRow d r -> (4*dM d<=4^Z.of_nat P)%Z -> 9<=u -> (forall i,i<u -> rowFund d r i) ->
 frontFits fr u -> botGuard2 P fr (returnFields d r u).
Proof.
 intros P R A M U9 Fund Fr.
 pose proof (proj1 (proj2 A)) as D. fold P in D.
 pose proof (proj1 (proj2 (proj1 (proj1 A)))) as Lm.
 set (j:=thirdLength u).
 assert (J:thirdDate j<=u<thirdDate j+4).
 { unfold j,thirdLength,thirdDate. pose proof (Nat.div_mod (u-9) 4 ltac:(lia)).
   pose proof (Nat.mod_upper_bound (u-9) 4 ltac:(lia)). lia. }
 assert (Pay:forall i,localDate j<i<u -> earlyPrice P (rowPrice d r i)).
 { intros i I. destruct (lin3e570_block.price_bounds _ _ _ (Fund i ltac:(lia))) as [L0 U0].
   split;[exact L0|]. split;[lia|].
   exact (plain_digit d r i (i/2) A ltac:(pose proof (Nat.Div0.mul_div_le i 2);unfold localDate in I;lia)). }
 unfold frontFits in Fr. unfold thirdDate in J.
 pose proof (Nat.div_mod u 4 ltac:(lia)) as Eu. pose proof (Nat.mod_upper_bound u 4 ltac:(lia)) as Bu.
 assert (Ej:thirdDate j=9+4*j) by reflexivity.
 destruct (u mod 4) as [|[|[|[|s]]]] eqn:Em;try contradiction;try lia.
 - exact (bot_none d r u _ R D Lm ltac:(fold j;lia) Pay).
 - exact (proj1 (phase_one_guard d r u _ R D Lm ltac:(fold j;lia) ltac:(intros i I;apply Pay;fold j in I;unfold localDate in *;lia)) Fr).
 - rewrite Fr. exact (bot_word d r u R D Lm ltac:(fold j;lia) Pay).
Qed.
Theorem lean_guard mg d r u m fr lo hi :
 let P:=dP d in
 rOK mg -> rOK (mg+2) -> RegA P -> plainRow d r -> (4*dM d<=4^Z.of_nat P)%Z -> linedUp d ->
 9<=u -> u<m -> (forall i,i<u -> rowFund d r i) -> u mod 4<>0 ->
 paidOK d r u -> midOK d r u -> leanOK d r u -> row_guards d r u (u/2) (m-u) ->
 afterGaps fr (wideMarker d r (m-1))<>FV ->
 64<=lo -> Pnx P+37<=lo+midLow d r u m -> hi+rowGrow d r u m+3<=limit P ->
 rowGuard2 mg d r u m (returnFields d r u) fr lo hi.
Proof.
 intros P R0 R2 R A M Ln U9 Um Fund Nz Hp Hm He Gd Fr Lo Mid Hi.
 pose proof (proj1 (proj1 R)) as L976.
 unfold rowGuard2. cbv zeta.
 destruct (m-u) as [|a] eqn:Et;[lia|]. cbn [savedCount midFront].
 replace (u+a) with (m-1) by lia.
 split;[exact R0|]. split;[exact R2|]. split;[fold P;lia|]. split;[exact Ln|].
 split;[intros _;exact (conj Hp (conj Hm He))|]. split;[exact Gd|].
 split. { pose proof (emitted_tags d r (m-1) A) as E. replace (S (m-1)) with m in E by lia. exact E. }
 split;[intros _;exact Fr|].
 split;[|exact (conj Lo (conj Mid Hi))].
 apply (bot_returned d r u FE R A M U9 Fund). unfold frontFits.
 pose proof (Nat.mod_upper_bound u 4 ltac:(lia)).
 destruct (u mod 4) as [|[|[|[|s]]]];try lia;try exact I;try reflexivity;discriminate.
Qed.

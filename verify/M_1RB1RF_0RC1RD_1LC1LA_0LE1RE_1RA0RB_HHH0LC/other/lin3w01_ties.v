From L3 Require lin3e20_zone lin3e41_tow lin3e565_tail lin3e584_row lin3e684_depth lin3f27_link lin3i42_link.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone lin3e41_tow.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
Local Open Scope nat_scope.
Local Opaque lin3e27_geo.lam2.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
From L3 Require Import lin3e565_tail.
Local Open Scope nat_scope.
Local Opaque lin3e653_start.horizonX lin3e554_source.initialUpper lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
From L3 Require Import lin3e41_tow.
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
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e659_bound.wideMarker lin3e137_cnt.cntA.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e659_bound.wideMarker lin3e137_cnt.cntA lin3e716_iter.rearAfter lin3e653_start.horizonX.
From L3 Require Import lin3f27_link.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
From L3 Require Import lin3e20_zone lin3f27_link.
Import ListNotations.
From L3 Require Import lin3e584_row lin3e684_depth.
Local Open Scope nat_scope.
Local Opaque lin3e653_start.horizonX lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e35_kap.P0K lin3e137_cnt.cntA Z.pow.
From L3 Require Import lin3f27_link lin3e684_depth lin3e565_tail.
Local Open Scope nat_scope.
Local Opaque lin3e653_start.horizonX lin3e653_start.horizonY lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e35_kap.P0K lin3e137_cnt.cntA Z.pow lin3e659_bound.wideMarker lin3e573_order.valueAt lin3e570_row.rowPrice lin3e227_upper.tollL lin3e570_row.rowFund lin3e729_caller.returnFields rowGrow midLow rowFront botMg lin3e653_find.limitAt.
Local Open Scope nat_scope.
Local Notation FE := lin3f27_link.FE.
Local Notation FV := lin3f27_link.FV.
Local Notation F1 := lin3f27_link.F1.
Local Notation profile := lin3e584_row.profile.
Local Notation gapsG := lin3i42_link.gapsG.
Lemma gaps_fv c : 1<=c -> gapsG (FV,3) c=(FE,3).
Proof. destruct c as [|c];[intro H;exfalso;lia|reflexivity]. Qed.
Lemma gaps_f1 c : gapsG (F1,3) c=(F1,3).
Proof. destruct c as [|c];reflexivity. Qed.
Lemma gok_fv c : lin3i42_link.gapsOKG (FV,3) c.
Proof. destruct c;[exact I|left;reflexivity]. Qed.
Lemma gok_f1 c : lin3i42_link.gapsOKG (F1,3) c.
Proof. destruct c;exact I. Qed.
Lemma half_pos u : 2<=u -> 1<=u/2.
Proof. intro H. apply Nat.div_le_lower_bound;lia. Qed.
Lemma len_of x m r : r<4 -> x=9+4*m+r -> thirdLength x=m.
Proof. intros R ->. unfold thirdLength. symmetry. apply (Nat.div_unique _ 4 m r);lia. Qed.
Lemma scale_next k z : dP (profile k (S z))=Pnx (dP (profile k z)).
Proof. rewrite !lin3e684_depth.price_at. replace (4+S z) with (S (4+z)) by lia. reflexivity. Qed.

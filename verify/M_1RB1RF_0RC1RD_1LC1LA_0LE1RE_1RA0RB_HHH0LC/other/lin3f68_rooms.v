From L3 Require lin3e257_budget lin3e41_tow lin3e565_seed lin3e565_tail lin3e716_iter lin3e729_caller lin3e729_quiet lin3f27_link.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e41_tow.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
From L3 Require Import lin3e716_iter.
Local Open Scope nat_scope.
Local Opaque lin3e27_geo.lam2.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
From L3 Require Import lin3e565_tail lin3e565_seed.
Local Open Scope nat_scope.
Local Opaque lin3e653_start.horizonX lin3e554_source.initialUpper lin3e93_sweep.p4 lin3e111_marg.BQ.
From L3 Require Import lin3e257_budget.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
From L3 Require Import lin3e41_tow.
From BusyCoq Require Import Individual62 ES_v3.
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
From L3 Require Import lin3e716_iter.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e659_bound.wideMarker lin3e137_cnt.cntA.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e659_bound.wideMarker lin3e137_cnt.cntA rearAfter lin3e653_start.horizonX.
From L3 Require Import lin3e257_budget lin3e729_caller lin3f27_link.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
From L3 Require Import lin3f27_link.
Import ListNotations.
Local Open Scope nat_scope.
Local Opaque lin3e653_start.horizonX lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e35_kap.P0K lin3e137_cnt.cntA Z.pow.
From L3 Require Import lin3f27_link lin3e729_caller lin3e716_iter lin3e565_tail.
Local Open Scope nat_scope.
Local Opaque lin3e653_start.horizonX lin3e653_start.horizonY lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e35_kap.P0K lin3e137_cnt.cntA Z.pow lin3e659_bound.wideMarker lin3e573_order.valueAt lin3e570_row.rowPrice lin3e227_upper.tollL lin3e570_row.rowFund returnFields rowGrow midLow rowFront botMg lin3e653_find.limitAt.
From L3 Require Import lin3e257_budget lin3e729_quiet lin3e729_caller.
Local Open Scope nat_scope.
Local Transparent returnFields rowGrow midLow rowFront botMg lin3e659_bound.wideMarker.
Definition fshape (v:lin3e257_budget.fields) : bool*bool :=
 let '(_,_,a,b):=v in
 (match a with Some _=>true | None=>false end,match b with Some _=>true | None=>false end).
Definition stepShape (s:bool*bool) : bool*bool :=
 match s with (false,b)=>(true,b) | (true,false)=>(false,true) | (true,true)=>(false,false) end.
Fixpoint iterShape n s := match n with 0=>s | S a=>iterShape a (stepShape s) end.
Lemma next_shape d x v : fshape (localNext d x v)=stepShape (fshape v).
Proof. destruct v as [[[c G] [a|]] [b|]];reflexivity. Qed.
Lemma advance_shape d r n : forall h v,fshape (advanceFields d r h n v)=iterShape n (fshape v).
Proof.
 induction n as [|n IH];intros h v;[reflexivity|].
 cbn [advanceFields iterShape]. rewrite IH,next_shape. reflexivity.
Qed.
Lemma return_shape d r m :
 fshape (returnFields d r m)=iterShape (m-thirdDate (thirdLength m)) (false,false).
Proof. unfold returnFields. cbv zeta. rewrite advance_shape. reflexivity. Qed.
Local Opaque lin3e659_bound.wideMarker returnFields.
Lemma grow_end d r u : rowGrow d r u u=u/2+u/2+3*dP d+10.
Proof. unfold rowGrow. rewrite Nat.sub_diag. cbn [savedCount]. lia. Qed.

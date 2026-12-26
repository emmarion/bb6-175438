From L3 Require lin3e267_class lin3e38_lvl lin3e41_tow lin3e42_fast lin3e565_tail lin3e570_row lin3e584_plan lin3e584_row lin3e591_orbit lin3e644_row lin3e648_initial lin3e648_rules lin3e653_find lin3e653_start lin3e695_drop lin3e695_line lin3e725_tag lin3e729_caller lin3e736_profile lin3e762_edge lin3e763_facts lin3e765_back lin3f27_fold lin3f34_rows.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e38_lvl lin3e41_tow.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
From L3 Require Import lin3e695_drop.
Local Open Scope nat_scope.
Local Opaque lin3e27_geo.lam2.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
From L3 Require Import lin3e653_find.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
From L3 Require Import lin3e42_fast.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
From L3 Require Import lin3e42_fast lin3e653_start lin3e565_tail lin3e570_row lin3e725_tag.
Local Open Scope nat_scope.
Local Opaque horizonX lin3e554_source.initialUpper lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
From L3 Require Import lin3e41_tow lin3e42_fast.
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
From L3 Require Import lin3e653_find.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e659_bound.wideMarker lin3e137_cnt.cntA.
From L3 Require Import lin3e38_lvl lin3e653_start lin3e725_tag.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e659_bound.wideMarker lin3e137_cnt.cntA lin3e716_iter.rearAfter horizonX.
From L3 Require Import lin3e729_caller lin3f27_fold.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
From L3 Require Import lin3f27_fold lin3e584_plan lin3e584_row.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ lin3e107_sweep.vfrzX lin3e93_sweep.vmk lin3e93_sweep.vend.
From L3 Require Import lin3e570_row lin3e695_drop lin3e729_caller lin3e725_tag lin3e653_start lin3e653_find lin3e695_line lin3f34_rows lin3e736_profile lin3e648_rules lin3e648_initial lin3e763_facts lin3e644_row lin3e584_row lin3e762_edge lin3e267_class lin3e591_orbit lin3e765_back.
Local Open Scope nat_scope.
Local Opaque lin3e659_bound.wideMarker lin3e573_order.valueAt rowPrice lin3e227_upper.tollL rowFund returnFields lin3f27_link.rowGrow lin3f27_link.midLow lin3f27_link.rowFront lin3f27_link.botMg limitAt.
Definition basicRow (w:rowD) : Prop :=
 let '(d,r,u,m,v):=w in
 v=returnFields d r u /\ RegA (dP d) /\ plainRow d r /\ (4*dM d<=4^Z.of_nat (dP d))%Z /\
 linedUp d /\ forall i,i<u -> rowFund d r i.
Lemma profile_money k z : (4*dM (profile k z)<=4^Z.of_nat (dP (profile k z)))%Z.
Proof.
 unfold profile,descriptor. cbn [dM dP].
 set (P:=PL k (S (S (rowIndex z)))).
 pose proof (Z.mul_div_le (4^Z.of_nat P-(12*Z.of_nat P+16)) 4 ltac:(lia)). lia.
Qed.
Lemma facts_basic k z a B m :
 7<=k -> z<=k -> rowFacts k z (amount k z) a B -> (z=0 -> B=adjustment z) ->
 basicRow (rowOf (profile k z) (amount k z) (limitAt (profile k z) (amount k z) m) m).
Proof.
 intros K Z0 F E. unfold rowOf,basicRow.
 split;[reflexivity|]. split;[exact (proj1 (both_regular k z K))|].
 split;[exact (profile_plain k z a _ B K Z0 F E)|]. split;[exact (profile_money k z)|].
 split;[exact (profiles_lined k z K Z0)|].
 intros i I.
 destruct (profile_rules k z a _ B 5 K Z0 F E) as (_ & _ & Fund & _).
 exact (Fund i (proj2 (proj2 (limit_spec (profile k z) (amount k z) m)) i I)).
Qed.
Theorem profile_basic k z m :
 7<=k -> z+6<=k -> basicRow (rowOf (profile k z) (amount k z) (limitAt (profile k z) (amount k z) m) m).
Proof.
 intros K Z0. destruct z as [|z].
 - exact (facts_basic k 0 (S (k-7)) (adjustment 0) m K ltac:(lia) (fourth_facts k (k-7) ltac:(lia)) (fun _=>eq_refl)).
 - refine (facts_basic k (S z) (k-S z-6) (adjustment (S z)) m K ltac:(lia)
     (generated_facts k (S z) (k-S z-6) ltac:(lia) ltac:(lia)) _). intro H. discriminate H.
Qed.
Lemma fourth_basic k : 7<=k -> basicRow (fourthRow k).
Proof. intro K. exact (profile_basic k 0 (thirdLength (horizonY k)) K ltac:(lia)). Qed.
Lemma behind_basic k z : 7<=k -> z+6<=k -> List.Forall basicRow (behindRows k z).
Proof.
 intros K Z0. unfold behindRows. apply List.Forall_forall. intros w W.
 apply List.in_map_iff in W. destruct W as (i & <- & I). apply List.in_seq in I.
 exact (profile_basic k (S i) (indexAge k i) K ltac:(lia)).
Qed.
Theorem origin_basic k z :
 7<=k -> z+7<=k ->
 let d:=profile k (S z) in let D:=dP d in
 plainRow d (originR k z) /\ (4*dM d<=4^Z.of_nat D)%Z /\ 128<=D /\ RegA D /\ linedUp d.
Proof.
 intros K Z0 d D.
 destruct (profile_basic k (S z) 0 K ltac:(lia)) as (_ & R & A & M & L & _).
 pose proof (proj1 (proj1 R)).
 refine (conj A (conj M (conj _ (conj R L)))). unfold D,d. lia.
Qed.

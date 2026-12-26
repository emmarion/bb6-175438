From BusyCoq Require Individual62 TM.
From L3 Require lin3b2_rle lin3e107_cfold lin3e20_zone lin3e331_unit lin3e41_tow lin3e570_block lin3e570_row lin3e573_order lin3e608_fold lin3e714_train lin3e715_saved lin3e725_prefix lin3e725_tag lin3e727_object lin3e727_six lin3e729_row lin3e729_slots lin3e96_ind lin3e9_unit lin3r_rules.
From Coq Require Import List Arith Lia NArith ZArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e9_unit lin3e20_zone lin3e96_ind lin3e107_cfold lin3e608_fold lin3e714_train.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
From L3 Require Import lin3e727_six.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ lin3e107_sweep.vfrzX lin3e93_sweep.vmk lin3e93_sweep.vend.
From L3 Require Import lin3e41_tow lin3e570_row lin3e570_block lin3e725_tag.
Local Open Scope nat_scope.
Local Opaque lin3e257_div.token rowPrice lin3e271_full.train_cost lin3e93_sweep.p4.
From L3 Require Import lin3e729_slots lin3e727_object.
Local Open Scope nat_scope.
Local Opaque lin3e554_source.initialUpper lin3e653_start.horizonX.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate.
From L3 Require Import lin3e331_unit lin3e573_order lin3e715_saved lin3e725_prefix lin3e729_row.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.vtrain lin3e566_law.thirdValue rowFund lin3e653_start.horizonY lin3e565_tail.thirdLength.
Lemma original_prices d r x :
 plainRow d r -> 0<x -> (dM d<=AP (dP d))%Z ->
 rowFund d r (x-1) -> pricesFit d r x (x/2).
Proof.
 intros D X M F. pose proof (proj2 (price_bounds _ _ _ F)) as T.
 pose proof (proj1 D) as [Lv [_ [Pos _]]]. set (v:=x-1) in *.
 change (valueAt d r v (v/2)<=dM d)%Z in T.
 pose proof (Nat.div_mod x 2 ltac:(lia)).
 pose proof (Nat.mod_upper_bound x 2 ltac:(lia)).
 pose proof (Nat.div_mod v 2 ltac:(lia)).
 pose proof (Nat.mod_upper_bound v 2 ltac:(lia)).
 assert (B:x/2<=v /\ x/2<=S (v/2)) by (unfold v in *;lia).
 replace x with (S v) at 1 by (unfold v;lia).
 apply tags_before;[exact D|lia|].
 intros i I. exact (Z.le_trans _ _ _ (mark_order d r v i v (v/2) Lv Pos ltac:(lia)
    ltac:(lia) (le_n _) ltac:(lia)) (Z.le_trans _ _ _ T M)).
Qed.
Theorem scan_marks n b f P q gs T c :
 (1<=b)%Z -> 128<=P -> 64<=q -> q+length gs<=limit P -> Forall (taggedGap P) gs ->
 scanning n b f P q (trailRuns gs T) c ->
 exists dst,c -[tm]->* dst /\ scanning n b f P (q+length gs) T dst.
Proof.
 intros B L Q C X (s & W & G & t & H & A & ->).
 destruct (same_train b _ _ _ gs B L (activeK f) X q s Q C H) as (d & E & V).
 destruct (vtrainC_ok _ _ _ E _ _ A (Lpin n) t (den T 0inf)) as (W1 & G1 & t1 & F & Run & _).
 rewrite <-markers in Run. unfold counted. rewrite trailRuns_den.
 eexists. split;[exact Run|]. exists d,W1,G1,t1. exact (conj V (conj F eq_refl)).
Qed.
Theorem scan_unspent n b f d r u q T c :
 let P:=dP d in
 (1<=b)%Z -> 128<=P -> 64<=q -> q+u/2<=limit P ->
 plainRow d r -> 0<u -> (dM d<=AP P)%Z -> rowFund d r (u-1) ->
 scanning n b f P q (wrapRow d r u u T) c ->
 exists dst,c -[tm]->* dst /\ scanning n b f P (q+u/2) (oldSlots d r u T) dst.
Proof.
 intros P B L Q U A H M F S0.
 destruct (original_prices _ _ _ A H M F) as [D Tags].
 unfold wrapRow in S0. rewrite Nat.sub_diag in S0.
 rewrite <-D. exact (scan_marks _ _ _ _ _ _ _ _ B L Q ltac:(rewrite D;exact U) Tags S0).
Qed.

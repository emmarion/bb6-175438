From L3 Require lin3e263_age lin3e263_rule lin3e264_forecast lin3e264_layout lin3e264_step lin3e268_sizes lin3e273_action lin3e273_turn lin3e283_age lin3e283_request lin3e283_test lin3e284_flow lin3e284_shelf.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e263_age lin3e263_rule lin3e273_action lin3e264_layout lin3e264_step lin3e264_forecast lin3e283_age lin3e283_test lin3e283_request lin3e268_sizes lin3e273_turn lin3e284_shelf lin3e284_flow.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma lost_zero m n : lost (Stamp m n 0)=omitted m.
Proof. destruct n;unfold lost;cbn [source before lag];apply Nat.add_0_r. Qed.
Lemma age_zero m n Q : age (Stamp m n 0) Q=upperTime m Q.
Proof. unfold age. rewrite lost_zero. reflexivity. Qed.
Local Opaque lin3e273_local.payable lin3e258_forecast.forecast lin3e263_scheme.valueAt lin3e261_pay.birthOK.
Lemma zero_fields ds e m n Q r top :
 newFields ds e (Stamp m n 0) Q r top=topAfter ds e m Q r top.
Proof.
 revert m n Q r. induction ds as [|d ds IH];intros m n Q r;[reflexivity|].
 cbn [newFields topAfter source]. rewrite age_zero.
 destruct (fullAt Q);[apply IH|reflexivity].
Qed.
Lemma zero_pay ds e m n Q r top :
 canPay ds e (Stamp m n 0) Q r top <-> permitted ds e m Q r top.
Proof.
 revert m n Q r. induction ds as [|d ds IH];intros m n Q r;[reflexivity|].
 cbn [canPay permitted source]. apply and_iff_compat_l.
 destruct (fullAt Q);[|reflexivity]. destruct ds as [|f ds].
 - rewrite age_zero. reflexivity.
 - rewrite lost_zero,age_zero. apply and_iff_compat_l. apply IH.
Qed.
Lemma keep_height b m Q q i :
 extraCount b Q=m -> extraCount b (Q+q)=m -> i<=q ->
 extraCount b (Q+i)=m.
Proof.
 intros B E H. pose proof (extra_mono b Q (Q+i) ltac:(lia)).
 pose proof (extra_mono b (Q+i) (Q+q) ltac:(lia)). lia.
Qed.
Local Opaque extraCount topAfter newFields permitted canPay.
Lemma same_fields q ka d f p A b m Q top :
 extraCount b Q=m -> extraCount b (Q+q)=m ->
 fields q ka (shelf d f p m) (p m) A (delayed A b m 0) Q top=
 predict q ka d f p A b Q top.
Proof.
 revert Q top. induction q as [|q IH];intros Q top B E;[reflexivity|].
 cbn [fields predict]. rewrite IH.
 - unfold advanceTop,layout,delayed. rewrite B,zero_fields. reflexivity.
 - exact (keep_height b m Q (S q) 1 B E ltac:(lia)).
 - replace (Q+1+q) with (Q+S q) by lia. exact E.
Qed.
Theorem same_cost q ka d f p A b m Q top :
 extraCount b Q=m -> extraCount b (Q+q)=m ->
 (charges q ka (shelf d f p m) (p m) A (delayed A b m 0) Q top <->
  fees q ka d f p A b Q top).
Proof.
 intros B E. split;intros C i I0;specialize (C i I0);cbv zeta in C |- *;
   pose proof (keep_height b m Q q i B E ltac:(lia)) as T.
 - unfold layout. rewrite T. rewrite (same_fields _ _ _ _ _ _ _ _ _ _ B T) in C.
   exact (proj1 (zero_pay _ _ _ _ _ _ _) C).
 - unfold layout in C. rewrite T in C. rewrite (same_fields _ _ _ _ _ _ _ _ _ _ B T).
   exact (proj2 (zero_pay _ _ _ _ _ _ _) C).
Qed.

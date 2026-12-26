From L3 Require lin3e20_zone lin3e257_budget lin3e257_counts lin3e257_forget lin3e257_jump lin3e259_index lin3e263_rule lin3e263_scheme lin3e283_age lin3e283_request lin3e285_group lin3e285_index lin3e287_feed lin3e287_last lin3e287_limit lin3e287_orbit lin3e289_split lin3e297_offer lin3e300_plan lin3e38_up lin3e41_tow.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e38_up lin3e257_budget lin3e257_forget lin3e259_index lin3e257_counts lin3e263_scheme lin3e263_rule lin3e283_age lin3e285_index lin3e257_jump lin3e287_orbit lin3e287_feed lin3e287_limit lin3e287_last lin3e297_offer.
Import ListNotations.
From L3 Require Import lin3e20_zone lin3e285_group lin3e289_split lin3e300_plan lin3e283_request.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition ordered q ds e z Q F v P u post :=
 let i:=q-1 in
 payable_at i ds e z Q F v /\
 transfer_test ds z (Q+i) (F i) (history i ds e z Q F v) P u post.
Local Opaque lin3e258_forecast.forecast lin3e273_local.payable lin3e259_origin.recover history.
Lemma group_transfer p d f ds e z Q F v P u post :
 0<p -> ready_date z Q -> lower_cost (4*p) d z Q F ->
 ordered p (f::ds) e (over z) (age z Q) (pass_up d z Q F) v P u post ->
 ordered (4*p) (d::f::ds) e z Q F v P u post.
Proof.
 intros B L Y [Early End]. split.
 - apply (proj2 (split_any _ _ _ _ _ _ _ _ _ L)).
   rewrite four_floor by exact B. split;[intros i H;apply Y;lia|exact Early].
 - cbv zeta in End |- *. replace (4*p-1) with (4*(p-1)+3) by lia.
   rewrite skip_history by (destruct L;lia). rewrite visit_history by exact L.
   assert (E:fullAt (Q+(4*(p-1)+3))=true).
   { unfold fullAt. rewrite clock_position by (destruct L;lia). reflexivity. }
   cbn [transfer_test]. rewrite upper_position by exact L.
   split;[exact E|]. split;[apply Y;lia|]. split;[|exact End].
   eapply Nat.le_trans;[exact (proj2 L)|]. apply Nat.div_le_mono;lia.
Qed.
Definition new_top d r v :=
 let x:=atR d 3 (r,v) in reset_top d (fst x) (snd x).
Lemma fourth_transfer d e z Q r F s :
 LvD d -> InvLd d s -> Firstd d r (rsOf s) ->
 dated (source z) Q (brief s) -> clockAt Q=0 ->
 affine_feed 4 d r F -> prices d 1 r (brief s) ->
 ordered 4 [d] e z Q F (brief s) (Pnx (dP d))
    (new_offer d r (brief s)) (new_top d r (brief s)).
Proof.
 intros D H R A C M B.
 pose proof (proj1 (proj2 D)) as L.
 pose proof (proj2 (price_equiv d r (brief s) 1 L (input_nonneg _ _ _ D H R)
    (eq_trans (proj1 (proj2 A)) C) (le_n _)) B) as Paid.
 split.
 - intros i I0. apply (proj2 (top_payment d e z Q r F (brief s) i D C M ltac:(lia))).
   split;[apply Paid;lia|lia].
 - change (4-1) with 3. rewrite (top_history d e z Q r F (brief s) 3 D C M (le_n _)),
     (M 3 (le_n _)),<-(balance_index d r (brief s) 3 L).
   split;[unfold fullAt;rewrite quarter_date by exact C;reflexivity|].
   exact (conj (Paid 3 (le_n _)) (conj eq_refl (conj eq_refl eq_refl))).
Qed.

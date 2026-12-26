From L3 Require lin3e257_forget lin3e257_jump lin3e257_peak lin3e259_index lin3e263_rule lin3e263_scheme lin3e283_test lin3e285_index lin3e287_feed lin3e287_limit lin3e289_part lin3e41_tow.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e257_forget lin3e259_index.
Import ListNotations.
From L3 Require Import lin3e263_scheme lin3e263_rule lin3e283_test lin3e285_index lin3e257_jump lin3e257_peak lin3e287_feed lin3e287_limit lin3e289_part.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque atR lin3e257_gate.scaleR lin3e257_budget.localNext lin3e273_local.payable affineAt lin3e261_pay.birthOK.
Lemma before_hit Q i : clockAt Q+i<3 -> fullAt (Q+i)=false.
Proof.
 intro L. unfold fullAt,clockAt in *. apply Nat.eqb_neq.
 rewrite Nat.add_mod by lia. rewrite (Nat.mod_small i 4) by lia.
 rewrite Nat.mod_small by lia. lia.
Qed.
Lemma short_history d e z Q r F v i :
 LvD d -> affine_feed i d r F -> clockAt Q+i<4 ->
 history i [d] e z Q F v=snd (atR d i (r,v)).
Proof.
 intros D. induction i as [|i IH];intros A H;[reflexivity|].
 assert (L:fullAt (Q+i)=false).
 { apply before_hit. lia. }
 change (newFields [d] e z (Q+i) (F i) (history i [d] e z Q F v)=snd (atR d (S i) (r,v))).
 rewrite IH by (try lia;intros j B;apply A;lia). cbn [newFields valueAt]. rewrite L,A by lia.
 rewrite <-(balance_index d r v i (proj1 (proj2 D))). reflexivity.
Qed.
Lemma early_cost d e z Q r F v i q :
 LvD d -> phaseR v=clockAt Q -> affine_feed q d r F -> clockAt Q+q<4 -> i<q ->
 (canPay [d] e z (Q+i) (F i) (history i [d] e z Q F v) <->
   (sizeTest d (atR d i (r,v))<=dM d)%Z).
Proof.
 intros D P A H I0.
 rewrite (short_history d e z Q r F v i D (fun j B=>A j ltac:(lia)) ltac:(lia)),A by lia.
 rewrite <-(balance_index d r v i (proj1 (proj2 D))).
 assert (L:fullAt (Q+i)=false).
 { apply before_hit. lia. }
 cbn [canPay valueAt]. rewrite L,pay_split.
 assert (B:collision d (atR d i (r,v))).
 { apply at_collision. rewrite phase_at,P,Nat.mod_small by lia. lia. }
 tauto.
Qed.
Lemma top_partial d e z Q r F v q :
 LvD d -> phaseR v=clockAt Q -> nonneg d (r,v) ->
 affine_feed q d r F -> clockAt Q+q<4 ->
 (payable_at q [d] e z Q F v <-> maximum d q r v) /\
 history q [d] e z Q F v=snd (jumpR d r v q).
Proof.
 intros D P N A H. pose proof (proj1 (proj2 D)) as L. split.
 - split.
   + intros X T. rewrite jump_exact by exact L.
     exact (proj1 (early_cost d e z Q r F v (q-1) q D P A H ltac:(lia)) (X (q-1) ltac:(lia))).
   + intros M i I0. exact (proj2 (early_cost d e z Q r F v i q D P A H I0)
        (earlier d q r v D N M i I0)).
 - rewrite jump_exact by exact L. exact (short_history _ _ _ _ _ _ _ _ D A H).
Qed.

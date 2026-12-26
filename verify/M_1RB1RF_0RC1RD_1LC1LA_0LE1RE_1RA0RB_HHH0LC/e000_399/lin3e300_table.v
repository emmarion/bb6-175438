From L3 Require lin3e20_zone lin3e257_budget lin3e257_counts lin3e257_free lin3e257_jump lin3e258_forecast lin3e258_scale lin3e259_linked lin3e259_shape lin3e283_age lin3e283_scheme lin3e285_index lin3e287_clock lin3e287_feed lin3e287_limit lin3e287_test lin3e288_table lin3e289_lower lin3e289_part lin3e290_peak lin3e290_sizes lin3e297_offer lin3e298_table lin3e300_group lin3e38_up lin3e41_tow.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e38_up lin3e257_budget lin3e258_forecast lin3e257_free lin3e259_linked lin3e259_shape lin3e258_scale lin3e257_counts lin3e283_age lin3e283_scheme lin3e285_index lin3e257_jump lin3e287_feed lin3e287_limit lin3e287_clock lin3e287_test lin3e288_table lin3e297_offer.
Import ListNotations.
From L3 Require Import lin3e298_table lin3e20_zone lin3e300_group lin3e289_lower lin3e289_part lin3e290_peak lin3e290_sizes.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e259_origin.incoming lin3e259_origin.recover jumpR lin3e257_forget.atR lin3e257_peak.sizeTest collision lower_cost partial prices.
Local Transparent prices.
Theorem period_order n (D:nat->ldat) z Q r F v s t :
 let ds:=D 0::row_tail n D in let e:=D (S n) in let q:=4^S n in
 let d:=D n in let a:=terminal_input n D z Q r in
 TowD ds -> fixedClass (D 0) -> TInv ds (s::t) -> Firstd (D 0) r (rsOf s) ->
 scheduled ds (s::t) z Q v -> on_time n z Q -> uniform n D ->
 affine_feed q (D 0) r F -> sized n D z Q r q ->
 collision d (jumpR d a v 3) ->
 prices d 1 a v /\
 ordered q ds e z Q F v (Pnx (dP d)) (new_offer d a v) (new_top d a v).
Proof.
 revert D z Q r F s t. induction n as [|n IH];intros D z Q r F s t ds e q d a L K T R X W G A H Hit.
 - destruct X as [B [_ <-]].
   assert (M:maximum d 4 a (brief s)).
   { exact (proj2 (lin3e290_peak.last_test d (source z) Q a _ 4 (proj1 L) B) H). }
   assert (Y:prices d 1 a (brief s)).
   { split;[apply M;lia|]. intros i I0. replace i with 0 by lia. exact Hit. }
   exact (conj Y (fourth_transfer d e z Q r F s (proj1 L) (proj1 T) R B (proj1 W) A Y)).
 - destruct t as [|b t];[destruct X as [_ X];contradiction|].
   destruct X as [B X]. pose proof (proj1 (proj2 L)) as J.
   destruct (link_exists _ _ _ _ _ _ J T) as [u Init].
   pose proof (linked_summary _ _ _ _ _ (proj1 L) K (proj1 Init) R) as E.
   destruct (proj2 B) as [C M]. rewrite marker_brief in M. rewrite brief_phase in C.
   pose proof (first_date _ _ _ W) as Z0. cbv zeta in E. rewrite C,M,Z0 in E.
   change (start_fields (D 0) z Q r=brief s /\ first_input (D 0) z Q r=u) in E.
   destruct (G 0 ltac:(lia)) as [V Gate]. destruct H as [Fit Rest].
   set (p:=4^S n). assert (Pos:0<p) by (unfold p;pose proof (Nat.pow_nonzero 4 (S n) ltac:(lia));lia).
   assert (Eq:q/4=p) by (change (4*p/4=p);rewrite Nat.mul_comm;apply Nat.div_mul;lia).
   destruct (lower_partial (D 0) (D 1) s r u z Q q F
      (proj1 L) (proj1 (proj2 (proj2 L))) K J (proj1 T) R (proj1 Init) B Z0 V Gate A)
      as [Low Feed].
   pose proof (proj2 (prefix_size (D 0) (D 1) s r u _ Q q
      (proj1 L) (proj1 (proj2 (proj2 L))) K J (proj1 T) R (proj1 Init) B Z0 V Gate) Fit) as Bound.
   specialize (Feed Bound). rewrite Eq in Feed,Rest. rewrite (proj2 E) in Rest.
   unfold a in Hit |- *. cbn [terminal_input] in Hit |- *. rewrite (proj2 E) in Hit |- *.
   destruct (IH (fun i=>D (S i)) (over z) (age z Q) u (pass_up (D 0) z Q F) b t
     (proj2 (proj2 L)) (proj2 (proj2 (proj2 J))) (proj2 (proj2 T))
     (initial_first _ _ _ _ _ J Init) X (proj2 W) (fun i I0=>G (S i) ltac:(lia)) Feed Rest Hit)
      as [Y Plan].
   split;[exact Y|].
   exact (group_transfer p (D 0) (D 1) (row_tail n (fun i=>D (S i))) e z Q F v _ _ _
      Pos (proj1 W) (proj2 Low Bound) Plan).
Qed.

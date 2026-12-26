From L3 Require lin3e257_budget lin3e257_counts lin3e257_free lin3e258_forecast lin3e258_scale lin3e259_compute lin3e259_index lin3e259_linked lin3e259_shape lin3e283_age lin3e283_scheme lin3e285_index lin3e287_feed lin3e287_test lin3e288_table lin3e289_lower lin3e289_split lin3e289_top lin3e38_up lin3e41_tow.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e38_up lin3e257_budget lin3e258_forecast lin3e259_index lin3e257_free.
Import ListNotations.
From L3 Require Import lin3e259_linked lin3e259_shape lin3e258_scale lin3e257_counts lin3e283_age lin3e283_scheme lin3e259_compute lin3e285_index lin3e287_feed lin3e287_test lin3e289_split lin3e288_table lin3e289_top lin3e289_lower.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque forecast lin3e259_origin.incoming lin3e259_origin.recover lin3e289_part.partial lin3e289_part.maximum affine_feed.
Theorem prefix_cost n (D:nat->ldat) z Q r F v s t q :
 let ds:=D 0::row_tail n D in let e:=D (S n) in
 TowD ds -> fixedClass (D 0) -> TInv ds (s::t) -> Firstd (D 0) r (rsOf s) ->
 scheduled ds (s::t) z Q v -> synced n z Q q -> uniform n D ->
 affine_feed q (D 0) r F ->
 (payable_at q ds e z Q F v <-> cost_at n D z Q r v q) /\
 (cost_at n D z Q r v q -> history q ds e z Q F v=result_at n D z Q r v q).
Proof.
 revert D z Q r F s t q. induction n as [|n IH];intros D z Q r F s t q ds e L K T R X W G A.
 - destruct X as [B [Y Z0]]. subst v.
   destruct (top_partial (D 0) e z Q r F (brief s) q (proj1 L)
    (proj1 (proj2 B)) (input_nonneg _ _ _ (proj1 L) (proj1 T) R) A W)
    as [P E]. exact (conj P (fun _=>E)).
 - destruct t as [|b t];[destruct X as [_ X];contradiction|].
   destruct X as [B X]. pose proof (proj1 (proj2 L)) as J.
   destruct (link_exists _ _ _ _ _ _ J T) as [u Init].
   pose proof (linked_summary _ _ _ _ _ (proj1 L) K (proj1 Init) R) as E.
   destruct (proj2 B) as [C M]. rewrite marker_brief in M. rewrite brief_phase in C.
   assert (Z0:clockAt Q=0) by exact (proj1 (proj1 W)).
   cbv zeta in E. rewrite C,M,Z0 in E.
   change (start_fields (D 0) z Q r=brief s /\ first_input (D 0) z Q r=u) in E.
   destruct (G 0 ltac:(lia)) as [V Y].
   destruct (lower_partial (D 0) (D 1) s r u z Q q F
     (proj1 L) (proj1 (proj2 (proj2 L))) K J (proj1 T) R (proj1 Init) B Z0 V Y A)
     as [P Feed].
   pose proof (IH (fun i=>D (S i)) (over z) (age z Q) u (pass_up (D 0) z Q F) b t (q/4)
     (proj2 (proj2 L)) (proj2 (proj2 (proj2 J))) (proj2 (proj2 T))
     (initial_first _ _ _ _ _ J Init) X (proj2 W) (fun i H=>G (S i) ltac:(lia))) as Next.
   unfold ds. cbn [row_tail cost_at result_at]. rewrite (proj1 E),(proj2 E).
   rewrite split_any,history_any by exact (proj1 W). rewrite P. split.
   + apply dependent_pair_iff. intro Paid. exact (proj1 (Next (Feed Paid))).
   + intros [Paid Rest]. exact (proj2 (Next (Feed Paid)) Rest).
Qed.

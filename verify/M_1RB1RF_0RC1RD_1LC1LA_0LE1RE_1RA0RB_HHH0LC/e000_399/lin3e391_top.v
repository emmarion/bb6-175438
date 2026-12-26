From L3 Require lin3e257_budget lin3e257_counts lin3e257_free lin3e257_jump lin3e257_peak lin3e258_forecast lin3e258_scale lin3e259_linked lin3e259_shape lin3e283_age lin3e283_scheme lin3e287_test lin3e289_lower lin3e289_part lin3e290_peak lin3e290_sizes lin3e312_equiv lin3e38_up lin3e390_depth lin3e41_tow.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e38_up lin3e41_tow.
Import ListNotations.
From L3 Require Import lin3e257_budget lin3e257_peak lin3e257_counts lin3e257_free lin3e257_jump lin3e258_scale lin3e258_forecast lin3e259_shape lin3e259_linked lin3e283_age lin3e283_scheme lin3e287_test lin3e289_part lin3e289_lower lin3e290_sizes lin3e290_peak lin3e312_equiv lin3e390_depth.
Local Open Scope nat_scope.
Fixpoint top_input h (D:nat->ldat) z Q (r:Z) {struct h} :=
 match h with
 | 0=>r
 | S k=>top_input k (fun i=>D (S i)) (over z) (age z Q) (first_input (D 0) z Q r)
 end.
Fixpoint visits_up h q :=
 match h with 0=>q | S k=>visits_up k (q/4) end.
Definition top_budget d r v q :=
 nonneg d (r,v) /\ maximum d q r v /\
 exists s,brief s=v /\ InvLd d s /\ Firstd d r (rsOf s).
Local Opaque lin3e259_origin.incoming.
Theorem top_ready h (D:nat->ldat) z Q r s t top q :
 let ds:=descriptors h D in
 TowD ds -> fixedClass (D 0) -> TInv ds (s::t) -> Firstd (D 0) r (rsOf s) ->
 scheduled ds (s::t) z Q top -> zero_dates h z Q -> sized h D z Q r q ->
 top_budget (D h) (top_input h D z Q r) top (visits_up h q).
Proof.
 revert D z Q r s t q. induction h as [|h IH];intros D z Q r s t q ds L K T R X W G.
 - destruct X as [B [Y Z0]]. subst top.
   split;[exact (input_nonneg _ _ _ (proj1 L) (proj1 T) R)|].
   split;[exact (proj2 (last_test (D 0) (source z) Q r (brief s) q (proj1 L) B) G)|].
   exists s. exact (conj eq_refl (conj (proj1 T) R)).
 - destruct t as [|hi t];[destruct X as [_ X];contradiction|].
   destruct X as [B X]. pose proof (proj1 (proj2 L)) as Ch.
   destruct (link_exists _ _ _ _ _ _ Ch T) as [u Init].
   pose proof (linked_summary (D 0) (D 1) s u r (proj1 L) K (proj1 Init) R) as E.
   destruct (proj2 B) as [C M]. rewrite marker_brief in M. rewrite brief_phase in C.
   cbv zeta in E. rewrite C,M,(proj1 W) in E.
   assert (Inc:first_input (D 0) z Q r=u) by exact (proj2 E).
   cbn [top_input]. rewrite Inc.
   apply (IH (fun i=>D (S i)) (over z) (age z Q) u hi t (q/4)
     (proj2 (proj2 L)) (proj2 (proj2 (proj2 Ch))) (proj2 (proj2 T))
     (initial_first _ _ _ _ _ Ch Init) X (proj2 W)).
   rewrite <-Inc. exact (proj2 G).
Qed.
Lemma output_top h (D:nat->ldat) z Q r v q :
 result_at h D z Q r v q=snd (jumpR (D h) (top_input h D z Q r) v (visits_up h q)).
Proof.
 revert D z Q r q. induction h;intros D z Q r q;[reflexivity|].
 exact (IHh (fun i=>D (S i)) (over z) (age z Q) (first_input (D 0) z Q r) (q/4)).
Qed.

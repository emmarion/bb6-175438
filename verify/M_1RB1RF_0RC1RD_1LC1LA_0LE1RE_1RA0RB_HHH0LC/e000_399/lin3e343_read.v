From L3 Require lin3e257_budget lin3e257_gate lin3e258_forecast lin3e258_scale lin3e259_index lin3e259_linked lin3e259_origin lin3e259_shape lin3e263_age lin3e263_rule lin3e263_scheme lin3e273_local lin3e283_age lin3e287_single lin3e313_peel lin3e38_up lin3e41_tow.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e38_up lin3e257_gate.
Import ListNotations.
From L3 Require Import lin3e257_budget lin3e273_local lin3e258_forecast lin3e259_shape lin3e263_scheme lin3e263_age lin3e259_index lin3e258_scale lin3e259_linked lin3e259_origin lin3e263_rule lin3e283_age lin3e313_peel.
From Coq Require Import String.
From L3 Require Import lin3e287_single.
Local Open Scope string_scope.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Definition report d z Q r := recover d (clockAt Q) (countAt (source z) Q) r.
Definition stored (v:lin3e257_budget.fields) := snd (fst (fst v)).
Local Opaque lin3e261_pay.payment recover incoming fixedClass.
Lemma summary_at d e s u z Q r :
 LvD d -> fixedClass d -> betweenD d e s u -> Firstd d r (rsOf s) ->
 dated (source z) Q (brief s) ->
 report d z Q r=brief s /\ next_cash d z Q r=u.
Proof.
 intros D K B F (_ & C & M).
 pose proof (linked_summary _ _ _ _ _ D K B F) as E.
 rewrite brief_phase in C. rewrite marker_brief in M.
 cbv zeta in E. rewrite C,M in E. exact E.
Qed.
Lemma read_after d e s r u z Q :
 LvD d -> fixedClass d -> ChD d e -> InvLd d s ->
 Firstd d r (rsOf s) -> betweenD d e s u -> dated (source z) Q (brief s) ->
 payable d r (brief s) -> fullAt Q=true ->
 forecast d r (brief s)=u /\
 report d z (Q+1) (scaleR d r)=localNext d r (brief s) /\
 next_cash d z (Q+1) (scaleR d r)=scaleR e u.
Proof.
 intros D K J H F B A P Full.
 destruct (single_row _ _ _ _ _ _ _ D K J H F B A P)
   as (W & post & _ & F1 & B1 & E).
 rewrite Full in B1.
 pose proof (dated_step d _ _ r _ A) as Z0. rewrite <- E in Z0.
 pose proof (summary_at d e post _ z _ _ D K B1 F1 Z0) as R.
 rewrite E in R. exact (conj (W Full) R).
Qed.

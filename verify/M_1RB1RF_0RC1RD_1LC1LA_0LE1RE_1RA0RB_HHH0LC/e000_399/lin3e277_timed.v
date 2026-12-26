From L3 Require lin3e257_counts lin3e257_free lin3e258_forecast lin3e258_scale lin3e259_linked lin3e259_shape lin3e263_age lin3e263_scheme lin3e263_tick lin3e273_local lin3e277_lift lin3e277_rows lin3e38_up lin3e41_tow.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e41_tow lin3e273_local.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e38_up lin3e258_forecast lin3e257_counts lin3e257_free lin3e263_scheme lin3e263_age lin3e263_tick lin3e259_shape lin3e259_linked lin3e258_scale lin3e277_rows lin3e277_lift.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque forecast lin3e257_gate.outR lin3e9_unit.KR payable lin3e230_cost.thirdGap lin3e259_origin.recover run_rows last_test.
Theorem timed_stop d ds mode Q r top s t :
 TowD (d::ds) -> fixedClass d -> TInv (d::ds) (s::t) -> Firstd d r (rsOf s) ->
 timed (d::ds) (s::t) mode Q top ->
 stop_checks (d::ds) mode Q r top ->
 run_rows d ds s t r.
Proof.
 revert d mode Q r s t. induction ds as [|f ds IH];intros d mode Q r s t D K T F X B.
 - destruct X as (A & -> & <-).
   cbn [stop_checks valueAt] in B. destruct B as (C & L & V).
   destruct (full_form _ _ _ A C) as (rs & G & g & gf & ->).
   exact (last_stop d r rs G g gf (proj1 D) (proj1 T) F L V).
 - destruct X as [A Y]. destruct t as [|z t];[contradiction|].
   pose proof (proj1 (proj2 D)) as J.
   destruct (link_exists _ _ _ _ _ _ J T) as (u & Init).
   pose proof (proj1 (linked_summary d f s u r (proj1 D) K (proj1 Init) F)) as E.
   destruct (proj2 A) as [P M]. rewrite brief_phase in P. rewrite marker_brief in M.
   rewrite P,M in E.
   cbn [stop_checks valueAt] in B. rewrite E in B.
   destruct B as (C & L & V).
   destruct (full_form _ _ _ A C) as (rs & G & g & gf & ->).
   pose proof (paid_forecast d f rs G g gf z u r (proj1 D) J (proj1 T) F Init L) as W.
   rewrite <-W in Init.
   exact (lift_stop d f ds r rs G g gf z t (proj1 D) J (proj1 T) F L
    (IH f (older mode) (upperTime mode Q) _ z t (proj2 (proj2 D))
       (proj2 (proj2 (proj2 J))) (proj2 (proj2 T)) (initial_first _ _ _ _ _ J Init) Y V)).
Qed.

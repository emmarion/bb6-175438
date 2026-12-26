From L3 Require lin3e257_budget lin3e257_counts lin3e257_free lin3e257_link lin3e258_forecast lin3e258_scale lin3e259_linked lin3e259_shape lin3e263_age lin3e263_scheme lin3e263_tick lin3e273_lift lin3e273_local lin3e277_rows lin3e280_gap lin3e281_clear lin3e282_row lin3e38_up lin3e41_tow.
From Coq Require List. Import Coq.Lists.List.ListNotations.
From L3 Require Import lin3e277_rows lin3e258_forecast lin3e41_tow lin3e263_scheme lin3e263_age.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e38_up lin3e257_budget lin3e273_local lin3e257_free lin3e257_link lin3e280_gap lin3e259_linked lin3e257_counts lin3e263_tick lin3e259_shape lin3e281_clear lin3e273_lift lin3e282_row lin3e258_scale.
Local Open Scope nat_scope.
Local Opaque forecast lin3e257_gate.outR lin3e9_unit.KR payable lin3e230_cost.thirdGap lin3e259_origin.recover empty_row last_test.
Theorem tower_links d ds mode Q r top s t a :
 TowD (d::ds) -> fixedClass d -> TInv (d::ds) (s::t) -> Firstd d r (rsOf s) ->
 timed (d::ds) (s::t) mode Q top ->
 stop_checks (d::ds) mode Q r top ->
 top_reserve (d::ds) a ->
 let out:=cleared (d::ds) (s::t) r a in
 TInv (d::ds) out /\ match out with []=>False | st::_=>begins st r end.
Proof.
 revert d mode Q r s t. induction ds as [|f ds IH];intros d mode Q r s t D K T F X B Z0.
 - destruct X as (A & -> & <-).
   cbn [stop_checks valueAt] in B. destruct B as (C & L & V).
   destruct (full_form _ _ _ A C) as (rs & G & g & gf & ->).
   pose proof (proj1 (paid_room _ _ _ _ _ _ (proj1 D) (proj1 T) F L)) as R.
   destruct (row_link d r _ a (proj1 D) (proj1 T) F R Z0) as (I0 & Hd).
   split;[exact (conj I0 (conj I I))|exact Hd].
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
   destruct (IH f (older mode) (upperTime mode Q) _ z t (proj2 (proj2 D))
       (proj2 (proj2 (proj2 J))) (proj2 (proj2 T)) (initial_first _ _ _ _ _ J Init) Y V Z0)
      as (T1 & Hd1).
   destruct (paid_room _ _ _ _ _ _ (proj1 D) (proj1 T) F L) as (R & Z & Fund & _ & Cap).
   set (s:=(rs,G,Some g,Some gf)) in *.
   destruct (row_link d r s (coin d r s) (proj1 D) (proj1 T) F R Cap) as (I0 & Hd).
   pose proof (proj2 (routed d f rs G g gf z r _ (proj1 D) J Init F R
      (proj1 (proj2 (proj2 Fund))))) as Link. rewrite Z in Link.
   split;[|exact Hd]. split;[exact I0|]. split;[|exact T1].
   cbn [cleared] in Hd1 |- *. apply (outgoing_link d f ds _ _ _ (forecast d r (brief s)) J).
   + exact (Link I0).
   + exact Hd1.
Qed.

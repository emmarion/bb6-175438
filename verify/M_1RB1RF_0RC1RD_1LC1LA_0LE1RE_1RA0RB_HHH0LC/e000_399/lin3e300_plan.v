From L3 Require lin3e20_zone lin3e257_counts lin3e257_free lin3e258_forecast lin3e258_scale lin3e259_linked lin3e259_shape lin3e261_pay lin3e263_rule lin3e263_scheme lin3e263_tick lin3e273_local lin3e281_clear lin3e283_age lin3e283_scheme lin3e299_pay lin3e38_up lin3e41_tow.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e38_up lin3e258_forecast lin3e257_free lin3e261_pay lin3e259_linked lin3e259_shape lin3e258_scale lin3e257_counts lin3e263_scheme lin3e263_rule lin3e273_local lin3e263_tick lin3e283_age lin3e283_scheme.
Import ListNotations.
From L3 Require Import lin3e20_zone lin3e299_pay lin3e281_clear.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Definition reset_top d r v := empty_top v (Z.to_N (payment d r v)).
Fixpoint transfer_test ds mode Q r top P u post {struct ds} : Prop :=
 match ds with
 | []=>False
 | d::tail=>
   let v:=valueAt d tail (source mode) Q r top in
   fullAt Q=true /\ payable d r v /\
   match tail with
   | []=>P=Pnx (dP d) /\ u=forecast d r v /\ post=reset_top d r v
   | _::_=>lost mode<=Q/4 /\
       transfer_test tail (over mode) (age mode Q) (forecast d r v) top P u post
   end
 end.
Local Opaque lin3e257_budget.betweenD lin3e259_origin.recover forecast payable lin3e259_index.clockAt lin3e263_age.countAt age fullAt.
Theorem scheduled_reset d ds mode Q r top s t P u post :
 TowD (d::ds) -> fixedClass d -> TInv (d::ds) (s::t) -> Firstd d r (rsOf s) ->
 scheduled (d::ds) (s::t) mode Q top ->
 transfer_test (d::ds) mode Q r top P u post ->
 full_payment (d::ds) (s::t) r P u /\
 scheduled (d::ds) (reset_rows (d::ds) (s::t) r) mode (Q+1) post.
Proof.
 revert d mode Q r s t. induction ds as [|f ds IH];intros d mode Q r s t D K T F X B.
 - destruct X as (A & -> & <-).
   cbn [transfer_test valueAt] in B. destruct B as (C & L & Eq & E & ->).
   destruct (full_form _ _ _ A C) as (rs & G & g & gf & ->).
   split;[exact (conj L (conj Eq E))|].
   split;[exact (dated_reset d (source mode) Q r rs G g gf A)|].
   split;[reflexivity|exact (empty_fields d r _ _)].
 - destruct X as [A Y]. destruct t as [|z t];[contradiction|].
   pose proof (proj1 (proj2 D)) as J.
   destruct (link_exists _ _ _ _ _ _ J T) as (a & Init).
   pose proof (proj1 (linked_summary d f s a r (proj1 D) K (proj1 Init) F)) as E.
   destruct (proj2 A) as [C0 M]. rewrite brief_phase in C0. rewrite marker_brief in M.
   rewrite C0,M in E. cbn [transfer_test valueAt] in B. rewrite E in B.
   destruct B as (C & L & V & R).
   destruct (full_form _ _ _ A C) as (rs & G & g & gf & ->).
   pose proof (paid_forecast d f rs G g gf z a r (proj1 D) J (proj1 T) F Init L) as W.
   rewrite <-W in Init.
   destruct (IH f (over mode) (age mode Q) _ z t (proj2 (proj2 D))
       (proj2 (proj2 (proj2 J))) (proj2 (proj2 T)) (initial_first _ _ _ _ _ J Init) Y R)
       as [H Next].
   split;[exact (conj L H)|]. split;[exact (dated_reset d (source mode) Q r rs G g gf A)|].
   rewrite (age_full mode Q C V). exact Next.
Qed.

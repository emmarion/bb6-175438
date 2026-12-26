From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e38_up lin3e34_tr lin3e257_budget lin3e257_forget lin3e258_forecast lin3e259_index lin3e257_free.
Import ListNotations.
From L3 Require Import lin3e263_age lin3e259_origin lin3e259_linked lin3e259_trail lin3e259_shape lin3e258_scale lin3e257_counts.
Local Open Scope nat_scope.
Definition dated mode Q v :=
 active mode Q /\ phaseR v=clockAt Q /\ markers v=countAt mode Q.
Fixpoint timed (ds:list ldat) (ss:list lst) mode Q top {struct ds} : Prop :=
 match ds,ss with
 | _::tail,s::t=>
   dated mode Q (brief s) /\
   match tail with
   | []=>t=[] /\ brief s=top
   | _::_=>timed tail t (older mode) (upperTime mode Q) top
   end
 | _,_=>False
 end.
Definition valueAt d (tail:list ldat) mode Q r top :=
 match tail with
 | []=>top
 | _::_=>recover d (clockAt Q) (countAt mode Q) r
 end.
Fixpoint buildAt ds mode Q r top {struct ds} : list lst :=
 match ds with
 | []=>[]
 | d::tail=>rebuildOne d r (valueAt d tail mode Q r top)::
    buildAt tail (older mode) (upperTime mode Q)
          (incoming d (clockAt Q) (countAt mode Q) r) top
 end.
Lemma timed_length ds ss mode Q top :
 timed ds ss mode Q top -> length ds=length ss.
Proof.
 revert ss mode Q. induction ds as [|d ds IH];intros [|s ss] mode Q T;try contradiction.
 destruct T as [_ H]. destruct ds;[destruct H as [-> _];reflexivity|].
 exact (f_equal S (IH ss _ _ H)).
Qed.
Local Opaque incoming recover clockAt countAt rebuildOne betweenD.
Theorem build_correct d ds s t mode Q r top :
 TowD (d::ds) -> fixedClass d -> TInv (d::ds) (s::t) -> Firstd d r (rsOf s) ->
 timed (d::ds) (s::t) mode Q top ->
 buildAt (d::ds) mode Q r top=s::t.
Proof.
 revert d s t mode Q r. induction ds as [|f ds IH];intros d s t mode Q r D K T F X.
 - destruct X as (_ & -> & <-). exact (f_equal (fun z=>[z]) (one_exact d r s (proj1 D) (proj1 T) F)).
 - destruct X as ((_ & P & M) & Y).
   destruct t as [|z t];[contradiction|].
   pose proof (proj1 (proj2 D)) as C.
   destruct (link_exists _ _ _ _ _ _ C T) as (u & L).
   destruct (linked_summary d f s u r (proj1 D) K (proj1 L) F) as [B U].
   rewrite brief_phase in P. rewrite marker_brief in M. rewrite P,M in B,U.
   change (rebuildOne d r (recover d (clockAt Q) (countAt mode Q) r)::
      buildAt (f::ds) (older mode) (upperTime mode Q)
      (incoming d (clockAt Q) (countAt mode Q) r) top=s::z::t).
   rewrite B,U,(one_exact d r s (proj1 D) (proj1 T) F). f_equal.
   exact (IH f z t _ _ _ (proj2 (proj2 D)) (proj2 (proj2 (proj2 C)))
      (proj2 (proj2 T)) (initial_first _ _ _ _ _ C L) Y).
Qed.

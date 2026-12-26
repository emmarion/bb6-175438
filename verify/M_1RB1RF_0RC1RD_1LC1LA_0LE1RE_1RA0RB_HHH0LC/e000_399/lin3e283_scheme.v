From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e38_up lin3e34_tr lin3e257_budget lin3e258_forecast lin3e259_index lin3e257_free.
Import ListNotations.
From L3 Require Import lin3e263_age lin3e259_origin lin3e259_linked lin3e259_trail lin3e259_shape lin3e258_scale lin3e257_counts lin3e263_scheme lin3e283_age.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Fixpoint scheduled (ds:list ldat) (ss:list lst) z Q top {struct ds} : Prop :=
 match ds,ss with
 | _::tail,s::t=>
   dated (source z) Q (brief s) /\
   match tail with
   | []=>t=[] /\ brief s=top
   | _::_=>scheduled tail t (over z) (age z Q) top
   end
 | _,_=>False
 end.
Fixpoint rows_at ds z Q r top {struct ds} : list lst :=
 match ds with
 | []=>[]
 | d::tail=>rebuildOne d r (valueAt d tail (source z) Q r top)::
   rows_at tail (over z) (age z Q)
     (incoming d (clockAt Q) (countAt (source z) Q) r) top
 end.
Lemma schedule_length ds ss z Q top :
 scheduled ds ss z Q top -> length ds=length ss.
Proof.
 revert ss z Q. induction ds as [|d ds IH];intros [|s ss] z Q T;try contradiction.
 destruct T as [_ T]. destruct ds;[destruct T as [-> _];reflexivity|].
 exact (f_equal S (IH _ _ _ T)).
Qed.
Lemma old_dates ds ss m n s Q top :
 length ds<=S n ->
 (scheduled ds ss (Stamp m n s) Q top <-> timed ds ss m Q top).
Proof.
 revert ss m n Q. induction ds as [|d ds IH]; intros [|w t] m n Q L; try reflexivity.
 destruct ds as [|f ds];[reflexivity|].
 destruct n as [|n];[cbn in L;lia|].
 cbn [scheduled timed]. rewrite age_lower. apply and_iff_compat_l.
 exact (IH t (older m) n _ (le_S_n _ _ L)).
Qed.
Local Opaque incoming recover clockAt countAt rebuildOne betweenD.
Theorem rows_exact d ds s t m Q r top :
 TowD (d::ds) -> fixedClass d -> TInv (d::ds) (s::t) -> Firstd d r (rsOf s) ->
 scheduled (d::ds) (s::t) m Q top ->
 rows_at (d::ds) m Q r top=s::t.
Proof.
 revert d s t m Q r. induction ds as [|f ds IH];intros d s t m Q r D K T F X.
 - destruct X as (_ & -> & <-). exact (f_equal (fun z=>[z]) (one_exact d r s (proj1 D) (proj1 T) F)).
 - destruct X as ((_ & P & M) & Y).
   destruct t as [|z t];[contradiction|].
   pose proof (proj1 (proj2 D)) as C.
   destruct (link_exists _ _ _ _ _ _ C T) as (u & L).
   destruct (linked_summary d f s u r (proj1 D) K (proj1 L) F) as [B U].
   rewrite brief_phase in P. rewrite marker_brief in M. rewrite P,M in B,U.
   change (rebuildOne d r (recover d (clockAt Q) (countAt (source m) Q) r)::
      rows_at (f::ds) (over m) (age m Q)
        (incoming d (clockAt Q) (countAt (source m) Q) r) top=s::z::t).
   rewrite B,U,(one_exact d r s (proj1 D) (proj1 T) F). f_equal.
   exact (IH f z t _ _ _ (proj2 (proj2 D)) (proj2 (proj2 (proj2 C)))
      (proj2 (proj2 T)) (initial_first _ _ _ _ _ C L) Y).
Qed.

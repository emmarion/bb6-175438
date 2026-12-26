From L3 Require lin3e257_budget lin3e257_jump lin3e258_forecast lin3e258_scale lin3e259_index lin3e259_linked lin3e259_origin lin3e259_shape lin3e263_age lin3e263_rule lin3e263_scheme lin3e287_orbit lin3e288_class lin3e288_lifts lin3e290_peak lin3e294_gate lin3e38_up lin3e41_tow.
From Coq Require List. Import Coq.Lists.List.ListNotations.
From L3 Require Import lin3e258_forecast lin3e41_tow lin3e263_scheme lin3e263_age.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e38_up lin3e257_budget lin3e259_origin lin3e259_index lin3e263_rule lin3e259_linked lin3e259_shape lin3e258_scale lin3e288_class lin3e288_lifts lin3e294_gate lin3e290_peak lin3e287_orbit lin3e257_jump.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition prior_income d mode Q r := incoming d 0 (countAt mode Q) r.
Fixpoint lower_sizes n (D:nat->ldat) mode Q r i {struct n} :=
 match n with
 | 0=>True
 | S k=>fits_at (D 0) mode Q r (S i) /\
    lower_sizes k (fun j=>D (S j)) (older mode) (upperTime mode Q)
         (prior_income (D 0) mode Q r) (i/4)
 end.
Fixpoint summit n (D:nat->ldat) mode Q r i {struct n} :=
 match n with
 | 0=>affineAt (D 0) r i
 | S k=>summit k (fun j=>D (S j)) (older mode) (upperTime mode Q)
         (prior_income (D 0) mode Q r) (i/4)
 end.
Lemma upper_add mode Q i :
 clockAt Q=0 -> omitted mode<=Q/4 ->
 upperTime mode (Q+i)=upperTime mode Q+i/4.
Proof.
 unfold upperTime,clockAt. intros C L.
 assert (H:(Q+i)/4=i/4+Q/4).
 { replace (Q+i) with (i+Q/4*4) by (pose proof (Nat.div_mod Q 4 ltac:(lia));lia).
   rewrite Nat.div_add by lia. reflexivity. }
 lia.
Qed.
Local Opaque incoming lin3e257_gate.outR affineAt.
Lemma income_step d f mode Q r i s u :
 LvD d -> LvD f -> fixedClass d -> ChD d f -> regular d -> gates d ->
 InvLd d s -> Firstd d r (rsOf s) -> betweenD d f s u ->
 dated mode Q (brief s) -> clockAt Q=0 -> fullAt (Q+i)=true ->
 fits_at d mode Q r (S i) ->
 prior_income d mode Q r=u /\
 rise d mode (Q+i) (affineAt d r i)=affineAt f u (i/4).
Proof.
 intros L V K J W G H F B A C Z0 Test.
 split.
 - pose proof (proj2 (linked_summary _ _ _ _ _ L K B F)) as R.
   destruct (proj2 A) as [P M]. rewrite brief_phase in P. rewrite marker_brief in M.
   rewrite P,M,C in R. exact R.
 - pose proof (proj2 (row_maximum _ _ _ _ _ _ _ _ L V K J H F B A W G) Test) as Paid.
   destruct (orbit d f s r u mode Q i L V K J H F B A C (fun j I0=>Paid j ltac:(lia)))
     as (t & T & R & U & [_ [P M]] & _).
   pose proof (proj2 (linked_summary _ _ _ _ _ L K U R)) as E.
   rewrite brief_phase in P. rewrite marker_brief in M.
   unfold fullAt in Z0. apply Nat.eqb_eq in Z0.
   rewrite P,M,Z0,balance_index in E by exact (proj1 (proj2 L)). exact E.
Qed.

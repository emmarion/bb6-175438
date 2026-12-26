From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e38_up.
Import ListNotations.
From L3 Require Import lin3e259_trail lin3e257_budget lin3e257_counts lin3e258_forecast lin3e259_shape lin3e263_scheme lin3e263_age lin3e259_index lin3e258_scale lin3e259_linked lin3e259_origin lin3e257_jump.
From Coq Require Import String.
From L3 Require Import lin3e288_class lin3e336_rows lin3e42_fast lin3e257_peak lin3e257_forget lin3e345_join lin3e287_orbit lin3e288_group lin3e467_six lin3e287_limit.
Local Open Scope string_scope.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma join_visits d z j k : atR d (j+k) z=atR d k (atR d j z).
Proof. induction k;[rewrite Nat.add_0_r|rewrite Nat.add_succ_r];[reflexivity|].
 change (moveR d (atR d (j+k) z)=moveR d (atR d k (atR d j z))). now rewrite IHk.
Qed.
Local Opaque atR valid_exit row_paid sizeTest betweenD.
Theorem orbit_high d e s r u mode Q q j :
 LvD d -> LvD e -> fixedClass d -> ChD d e -> InvLd d s ->
 Firstd d r (rsOf s) -> betweenD d e s u -> dated mode Q (brief s) ->
 clockAt Q=0 -> row_paid d r (brief s) q -> RegA (dP d) -> residues d ->
 q=4*j+6 -> HighB (dP d) (snd (atR d q (r,brief s))).
Proof.
 intros D E K J H R B A C P Reg M Eq.
 assert (V:forall t,t<q -> valid_exit d (sizeTest d (atR d t (r,brief s)))).
 { intros t T.
   destruct (orbit d e s r u mode Q t D E K J H R B A C (fun i L=>P i ltac:(lia)))
     as (a & Y & F & _ & _ & Z0).
   pose proof (proj1 (proj1 (pay_split _ _) (P t T))) as Cap.
   set (p:=atR d t (r,brief s)) in *.
   rewrite (surjective_pairing p),<-Z0 in Cap |- *. exact (valid_size _ _ _ D Y F Cap). }
 rewrite Eq,join_visits.
 apply six_paid;try assumption.
 - apply phase_zero. exact (eq_trans (proj1 (proj2 A)) C).
 - intros i L. rewrite <-join_visits. apply V. lia.
 - rewrite <- !join_visits. exact (peak d _ (4*j+1) (4*j+3) (proj1 (proj2 D)) (input_nonneg _ _ _ D H R) ltac:(lia)).
Qed.
Local Opaque affineAt incoming recover rebuildOne.
Lemma orbit_end d e s r u mode Q q x :
 LvD d -> LvD e -> fixedClass d -> ChD d e -> InvLd d s ->
 Firstd d r (rsOf s) -> betweenD d e s u -> dated mode Q (brief s) ->
 clockAt Q=0 -> row_paid d r (brief s) q -> x=affineAt d r q ->
 let k:=clockAt (Q+q) in let n:=countAt mode (Q+q) in
 incoming d k n x=affineAt e u (q/4) /\
 brief (rebuildOne d x (recover d k n x))=snd (atR d q (r,brief s)).
Proof.
 intros D E K J H R B A C P Eq.
 destruct (orbit d e s r u mode Q q D E K J H R B A C P) as (a & Y & F & U & (_ & L & M) & Z0).
 rewrite brief_phase in L. rewrite marker_brief in M.
 destruct (linked_summary _ _ _ _ _ D K U F) as [V W].
 rewrite L,M in V,W. rewrite Eq,<- (balance_index d r (brief s) q (proj1 (proj2 D))).
 split;[exact W|]. rewrite V,(one_exact _ _ _ D Y F). exact Z0.
Qed.

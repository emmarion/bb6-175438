From L3 Require lin3e257_budget lin3e257_forget lin3e257_jump lin3e258_forecast lin3e258_scale lin3e259_index lin3e259_linked lin3e259_shape lin3e263_rule lin3e263_scheme lin3e273_local lin3e283_age lin3e285_index lin3e287_orbit lin3e287_single lin3e38_up lin3e41_tow.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e38_up lin3e257_budget lin3e257_forget lin3e258_forecast lin3e259_index.
Import ListNotations.
From L3 Require Import lin3e259_linked lin3e259_shape lin3e258_scale lin3e263_scheme lin3e263_rule lin3e283_age lin3e273_local lin3e285_index lin3e257_jump lin3e287_single lin3e287_orbit.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition affine_feed q d r (F:nat->Z) := forall i,i<q -> F i=affineAt d r i.
Local Opaque atR affineAt betweenD payable lin3e259_origin.recover forecast.
Lemma read_orbit d e s r u z Q i x :
 LvD d -> LvD e -> fixedClass d -> ChD d e -> InvLd d s ->
 Firstd d r (rsOf s) -> betweenD d e s u -> dated (source z) Q (brief s) ->
 clockAt Q=0 -> row_paid d r (brief s) i -> x=affineAt d r i ->
 let v:=atR d i (r,brief s) in
 x=fst v /\ lower_fields d z (Q+i) x=snd v /\
 (fullAt (Q+i)=true -> payable d x (snd v) ->
    forecast d x (snd v)=affineAt e u (i/4)).
Proof.
 intros D V K J H F B A C P X v.
 destruct (orbit d e s r u _ Q i D V K J H F B A C P) as (t & T & R & U & Y & E).
 assert (Eq:x=fst v) by exact (eq_trans X (eq_sym (balance_index d r _ i (proj1 (proj2 D))))).
 split;[exact Eq|]. rewrite Eq. fold v in R,E.
 split.
 - pose proof (proj1 (linked_summary _ _ _ _ _ D K U R)) as L.
   destruct Y as (_ & a & b). rewrite brief_phase in a. rewrite marker_brief in b.
   rewrite a,b in L. exact (eq_trans L E).
 - intros G. rewrite <-E. intro M. exact (proj1 (single_row _ _ _ _ _ _ _ D K J T R U Y M) G).
Qed.
Lemma cost_equiv d e s r u z Q q F :
 LvD d -> LvD e -> fixedClass d -> ChD d e -> InvLd d s ->
 Firstd d r (rsOf s) -> betweenD d e s u -> dated (source z) Q (brief s) ->
 clockAt Q=0 -> affine_feed q d r F ->
 (lower_cost q d z Q F <-> row_paid d r (brief s) q).
Proof.
 intros D V K J H R B A C M.
 split.
 - intro L. induction q as [|q IH];[intros i I0;lia|].
   assert (P:row_paid d r (brief s) q).
   { apply IH;intros i I0;[apply M|apply L];lia. }
   intros i I0. destruct (Nat.eq_dec i q) as [->|N];[|exact (P i ltac:(lia))].
   destruct (read_orbit d e s r u z Q q _ D V K J H R B A C P (M q (le_n _))) as [X [Y _]].
   specialize (L q (le_n _)). rewrite Y,X in L. exact L.
 - intros P i I0.
   destruct (read_orbit d e s r u z Q i _ D V K J H R B A C
      (fun j L=>P j ltac:(lia)) (M i I0)) as [X [Y _]].
   rewrite Y,X. exact (P i I0).
Qed.
Theorem upper_feed d e s r u z Q q F :
 LvD d -> LvD e -> fixedClass d -> ChD d e -> InvLd d s ->
 Firstd d r (rsOf s) -> betweenD d e s u -> dated (source z) Q (brief s) ->
 clockAt Q=0 -> affine_feed (4*q) d r F ->
 row_paid d r (brief s) (4*q) -> affine_feed q e u (pass_up d z Q F).
Proof.
 intros D V K J H R B A C M P i I0.
 set (j:=4*i+3). assert (L:j<4*q) by (unfold j;lia).
 destruct (read_orbit d e s r u z Q j _ D V K J H R B A C (fun k U=>P k ltac:(lia))
    (M j L)) as (X & Y & W).
 assert (T:fullAt (Q+j)=true).
 { unfold fullAt,j. rewrite clock_position by (try exact C;lia). reflexivity. }
 assert (N:j/4=i).
 { unfold j. replace (4*i+3) with (3+i*4) by lia. rewrite Nat.div_add by lia. reflexivity. }
 unfold pass_up. fold j. cbv zeta. rewrite N in W. rewrite Y. apply W;[exact T|rewrite X;exact (P j L)].
Qed.

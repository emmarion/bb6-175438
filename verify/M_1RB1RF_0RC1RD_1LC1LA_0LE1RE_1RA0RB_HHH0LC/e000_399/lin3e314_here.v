From BusyCoq Require TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e38_up lin3e257_budget lin3e263_age lin3e259_shape lin3e263_scheme lin3e283_age.
Import ListNotations.
From L3 Require Import lin3e313_peel lin3e313_entry lin3e313_travel lin3e313_stop.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Definition located x h rows ss Rt c :=
 oversize x ss h /\
 exists dst, trip h c dst /\ at_target x rows ss h Rt dst.
Local Opaque oversize entered due_here.
Lemma here d ds st t z Q r Rt c :
 LvD d -> InvLd d st -> Firstd d r (rsOf st) ->
 dated (source z) Q (brief st) ->
 entered d ds st t r Rt c -> ~due_here d z Q r ->
 located (d,r,countAt (source z) Q) 0 (d::ds) (st::t) Rt c.
Proof.
 intros L I0 R [_ [_ M]] A N. rewrite marker_brief in M.
 split.
 - apply oversize_at;[|exact N]. split;[exact L|].
   exists st. exact (conj eq_refl (conj I0 (conj R M))).
 - exists c. split;[left;auto|]. exists ds,st,t. exact (conj eq_refl (conj eq_refl A)).
Qed.
Lemma located_up x h rows ss Rt c mid d st :
 c -[tm]->+ mid -> located x h rows ss Rt mid ->
 located x (S h) (d::rows) (st::ss) Rt c.
Proof.
 destruct x as [[f a] n]. intros P [B [dst [Y A]]]. split;[exact B|].
 exists dst. split;[|exact A]. right. destruct Y as [[_ <-]|T];[exact P|].
 exact (progress_trans _ _ _ _ P T).
Qed.

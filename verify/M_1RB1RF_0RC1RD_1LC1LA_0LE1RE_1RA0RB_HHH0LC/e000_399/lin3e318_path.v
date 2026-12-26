From BusyCoq Require TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e38_up lin3e9_inv lin3e40_cross lin3e257_gate lin3e315_prefix lin3e315_cut.
Import ListNotations.
From L3 Require Import lin3e316_wide lin3e316_cross lin3e313_entry lin3e313_column lin3e313_travel lin3e314_here lin3e315_join lin3e315_run lin3e318_three lin3e318_probe lin3e318_select.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem reach_choice d ds st t r Rt c :
 let j:=choice d r (length (rsOf st)) in
 LvD d -> InvLd d st -> Firstd d r (rsOf st) -> dM d<outR d r (length (rsOf st)) ->
 wide d -> rapid d -> entered d ds st t r Rt c ->
 decision d r (length (rsOf st)) /\
 exists dst, c -[tm]->* dst /\ entered d ds (remaining st j) t (outR d r j) Rt dst.
Proof.
 intros j D A F N W H0 (l & s & m & G & S0 & R & ->).
 pose proof (decide_place d st r D A F H0 N) as Z0. split;[exact Z0|].
 destruct Z0 as (_ & B & Ext & _).
 pose proof (proj1 (wide_prefix d st r j D W A F B Ext)) as V.
 pose proof (proj1 (prefix_exit _ _ _ j D A F B)) as E.
 destruct D as (HP & _ & (Hok & Hr & He) & _).
 rewrite <-R in V.
 destruct (crossU_run (dcl d) (dP d) Hok Hr ltac:(clear -He;lia) ltac:(clear -HP;lia)
   (prefix_gaps d st j) s m G S0 V) as (Bs & u & n & (_ & H & Path) & X & _).
 rewrite R,E in X. rewrite (den_prefix d ds st t j Rt).
 eexists. split;[exact (Path l _)|].
 exists (ls l (btoks Bs)),u,n,(geOf (dcl d) G (prefix_gaps d st j)).
 exact (conj H (conj X eq_refl)).
Qed.
Local Open Scope nat_scope.
Definition at_choice d r n h rows ss Rt dst :=
 let j:=choice d r n in
 exists ds st t, skipn h rows=d::ds /\ skipn h ss=st::t /\
 length (rsOf st)=n /\ length (rsOf (remaining st j))=n-j /\
 entered d ds (remaining st j) t (outR d r j) Rt dst.
Local Opaque entered decision outR choice.
Theorem reach_decision d r n h rows ss Rt c :
 witnessed (d,r,n) ss h -> located (d,r,n) h rows ss Rt c -> wide d -> rapid d ->
 decision d r n /\
 exists mid dst, trip h c mid /\ at_target (d,r,n) rows ss h Rt mid /\
 mid -[tm]->* dst /\ at_choice d r n h rows ss Rt dst.
Proof.
 intros [L [st [X [A [R B]]]]] [[N _] [mid [P Entry]]] W G.
 pose proof Entry as Y. destruct Y as (ds & u & t & D & E & Start).
 pose proof (row_id ss h u t E) as Z0. rewrite X in Z0. injection Z0 as <-.
 subst n. destruct (reach_choice d ds st t r Rt mid L A R N W G Start) as [F [dst [Run End]]].
 split;[exact F|]. exists mid,dst. refine (conj P (conj Entry (conj Run _))).
 exists ds,st,t. refine (conj D (conj E (conj eq_refl (conj _ End)))).
 destruct st as [[[rs G0] a] b]. cbn [remaining rsOf fst]. rewrite skipn_length. reflexivity.
Qed.

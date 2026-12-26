From BusyCoq Require TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e38_up lin3e34_tr lin3e257_gate.
Import ListNotations.
From L3 Require Import lin3e313_column lin3e313_index lin3e313_entry lin3e313_travel lin3e315_cut lin3e315_run lin3e314_here.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Definition at_limit (x:ldat*Z*nat) h rows ss Rt dst :=
 let '(d,r,n):=x in let j:=first_bad d r n in
 exists ds st t, skipn h rows=d::ds /\ skipn h ss=st::t /\
 length (rsOf st)=n /\ fault d r st j /\
 length (rsOf (remaining st j))=n-j /\
 entered d ds (remaining st j) t (outR d r j) Rt dst.
Lemma row_id (ss:list lst) h st t :
 skipn h ss=st::t -> nth_error ss h=Some st.
Proof.
 revert ss. induction h;intros [|a ss] E;try discriminate.
 - injection E as -> _. reflexivity.
 - exact (IHh ss E).
Qed.
Local Opaque entered fault first_bad outR.
Theorem reach_limit x h rows ss Rt c :
 witnessed x ss h -> located x h rows ss Rt c ->
 exists mid dst, trip h c mid /\ at_target x rows ss h Rt mid /\
 mid -[tm]->* dst /\ at_limit x h rows ss Rt dst.
Proof.
 destruct x as [[d r] n]. intros [L [st [X [A [R B]]]]] [[N _] [mid [P Entry]]].
 pose proof Entry as Y. destruct Y as (ds & u & t & D & E & Start).
 pose proof (row_id ss h u t E) as Z0. rewrite X in Z0. injection Z0 as <-.
 subst n. destruct (reach_fault d ds st t r Rt mid L A R N Start) as [F [dst [Run End]]].
 exists mid,dst. refine (conj P (conj Entry (conj Run _))).
 exists ds,st,t. refine (conj D (conj E (conj eq_refl (conj F (conj _ End))))).
 destruct st as [[[rs G] a] b]. cbn [remaining rsOf fst]. rewrite skipn_length. reflexivity.
Qed.

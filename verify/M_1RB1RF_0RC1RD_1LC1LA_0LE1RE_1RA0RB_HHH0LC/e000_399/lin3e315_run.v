From BusyCoq Require TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e38_up lin3e34_tr lin3e257_gate.
Import ListNotations.
From L3 Require Import lin3e313_index lin3e313_entry lin3e11_inv lin3e40_cross lin3e315_prefix lin3e315_cut lin3e9_inv lin3e20_zone.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition remaining st j : lst :=
 let '(rs,G,a,b):=st in (skipn j rs,G,a,b).
Lemma den_prefix d ds st t j Rt :
 let P:=dP d in
 denZ P (zoneT (d::ds) (st::t) []) Rt =
 trailR (prefix_gaps d st j) (denZ P (zoneT (d::ds) (remaining st j::t) []) Rt).
Proof.
 intros P. destruct st as [[[rs G] a] b].
 cbn [zoneT remaining lvOf prefix_gaps rsOf fst].
 rewrite !denZ_cons. unfold prefix_gaps,gapsOf. cbn [rsOf fst].
 rewrite <-trailR_app,app_assoc,<-map_app,firstn_skipn. reflexivity.
Qed.
Theorem reach_fault d ds st t r Rt c :
 let j:=first_bad d r (length (rsOf st)) in
 LvD d -> InvLd d st -> Firstd d r (rsOf st) -> dM d<outR d r (length (rsOf st)) ->
 entered d ds st t r Rt c ->
 fault d r st j /\
 exists dst, c -[tm]->* dst /\ entered d ds (remaining st j) t (outR d r j) Rt dst.
Proof.
 intros j D A F N (l & s & m & G & S0 & R & ->).
 destruct (cut_row d st r D A F N) as [B V]. fold j in B,V.
 split;[exact B|].
 pose proof (proj1 (prefix_exit _ _ _ j D A F (proj1 B))) as E.
 destruct D as (HP & _ & (Hok & Hr & He) & _).
 rewrite <-R in V.
 destruct (crossU_run (dcl d) (dP d) Hok Hr ltac:(clear -He;lia) ltac:(clear -HP;lia)
   (prefix_gaps d st j) s m G S0 V) as (Bs & u & n & (_ & H & Path) & X & _).
 rewrite R,E in X. rewrite (den_prefix d ds st t j Rt).
 eexists. split;[exact (Path l _)|].
 exists (ls l (btoks Bs)),u,n,(geOf (dcl d) G (prefix_gaps d st j)).
 exact (conj H (conj X eq_refl)).
Qed.

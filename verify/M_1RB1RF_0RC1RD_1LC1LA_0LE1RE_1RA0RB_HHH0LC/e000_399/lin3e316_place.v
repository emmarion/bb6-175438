From L3 Require lin3e0_fastphi.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e38_up lin3e34_tr lin3e9_inv lin3e11_inv lin3e20_zone lin3e30_carry lin3e40_cross lin3e257_gate lin3e315_prefix lin3e315_cut lin3e315_run.
Import ListNotations.
From L3 Require Import lin3e316_wide lin3e316_cross lin3e227_upper.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition place_guard d r j :=
 extends_to d r j /\ tollL (dP d)<=outR d r j.
Definition incoming_zone d st j : list lev := [(prefix_gaps d st j,None,None)].
Definition replacement d r st j : lst :=
 (written d r st j,(6*lin3e0_fastphi.LpF (dP d))%N,
  Some (Z.to_N (outR d r j-tollL (dP d))),None).
Definition placed_zone d r st j := [lvOf (dP d) (replacement d r st j)].
Theorem partial_place d st r j :
 LvD d -> wide d -> InvLd d st -> Firstd d r (rsOf st) ->
 (j<=length (rsOf st))%nat -> place_guard d r j ->
 valid_writes d (written d r st j) /\ length (written d r st j)=j /\
 forall X, AscV (dP d) X r (incoming_zone d st j) (Z.to_N X) (placed_zone d r st j).
Proof.
 intros L W A F J [C T].
 destruct (wide_prefix _ _ _ _ L W A F J C) as (Y & U & E & _).
 split;[exact U|]. split;[exact E|]. intro X.
 pose proof (proj1 (prefix_exit _ _ _ j L A F J)) as O.
 destruct L as (B & _ & (Ok & Run & H) & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Pos & _).
 assert (P:(1<=dP d)%nat) by lia.
 pose proof (ascV_placeG _ _ X _ _ None [] Ok Run ltac:(lia) P Y) as V.
 cbv zeta in V. rewrite O,<- (KR_KU _ P) in V. unfold tollL in T.
 exact (V ltac:(lia) ltac:(lia)).
Qed.
Definition behind d ds st t j Rt :=
 runsZ (dP d) (zoneT (d::ds) (remaining st j::t) []) Rt.
Lemma split_zone d ds st t j Rt :
 runsZ (dP d) (zoneT (d::ds) (st::t) []) Rt =
 runsZ (dP d) (incoming_zone d st j) (behind d ds st t j Rt).
Proof.
 assert (Ap:forall a b R,trailRuns (a++b) R=trailRuns a (trailRuns b R)).
 { induction a;intros;[reflexivity|]. cbn [app trailRuns]. rewrite IHa. reflexivity. }
 destruct st as [[[rs G] a] b].
 unfold incoming_zone,behind,prefix_gaps,gapsOf.
 cbn [zoneT remaining lvOf rsOf fst runsZ runsA runsB].
 unfold gapsOf. rewrite <-Ap,app_assoc,<-map_app,firstn_skipn. reflexivity.
Qed.

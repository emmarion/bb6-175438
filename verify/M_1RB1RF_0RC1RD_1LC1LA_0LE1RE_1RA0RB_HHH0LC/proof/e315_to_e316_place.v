(* 2 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require TM.
From L3 Require Import d0_to_e12_ret e17_to_f74_low e184_to_e227_upper e232_to_e493_land e27_to_e38_up e27_to_xv8_fall e313_entry_to_entry
 e313_to_e593_input e40_to_e108_tow.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e315_run.
Import lin3r_rules lin3r_round lin3e41_tow lin3e38_up lin3e34_tr lin3e257_gate lin3e313_index lin3e313_entry lin3e11_inv lin3e40_cross lin3e315_prefix
 lin3e315_cut lin3e9_inv lin3e20_zone.
Local Open Scope nat_scope. Local Open Scope Z_scope.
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
End lin3e315_run.

Module lin3e316_place.
Import lin3e41_tow lin3e38_up lin3e34_tr lin3e9_inv lin3e11_inv lin3e20_zone lin3e30_carry lin3e40_cross lin3e257_gate lin3e315_prefix lin3e315_cut
 lin3e315_run lin3e316_wide lin3e316_cross lin3e227_upper.
Local Open Scope Z_scope.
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
End lin3e316_place.

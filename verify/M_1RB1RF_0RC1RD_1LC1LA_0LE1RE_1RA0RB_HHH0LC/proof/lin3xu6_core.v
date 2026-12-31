From L3 Require Import f01_to_xw2_walk b2_to_s3_walk d0_to_e18_cycle e112_to_e216_room e122_to_i44_rear e17_to_e54_endl e221_to_e308_gate
 e331_to_e709_stage e450_to_xw2_fold e708_to_v21_tight e126_to_e402_gate h95_to_xx3_read xv3_to_ya5_walk.
From BusyCoq Require Import Individual62 ES_v3.
Import lin3b2_rle.
From Coq Require Import List Arith Lia NArith ZArith Bool.
From L3 Require lin3e35_kap lin3e105_skel lin3e93_sweep.
Import lin3e35_kap lin3e20_zone lin3i03_meter lin3e105_skel lin3e223_place lin3e93_sweep lin3xt6_core lin3xs8_wcore.
Import lin3e126_read.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
(* The first word of the trail ends at the gap gl and has lost extra markers.
   The train behind it has the p that are left. *)
Theorem two_trains r k x f w0 t u n gl extra p path closed w d0 :
 x<=1 -> (1<=r<=536870911)%Z -> 3<=k ->
 firstWord k gl n t u extra path closed -> extra+p=PK k -> P0K k<p ->
 4<=u<=P0K k -> n<=P0K k -> t<=8 -> 64<=w0<=3*PK k+20 ->
 (p4 (P0K k)<=Z.of_N gl<=64*p4 (PK k))%Z -> rN gl=2 ->
 (p4 (P0K k)<=Z.of_N w<=64*p4 (upperP k))%Z ->
 frontAt x r (p4 (PK k)) (facing f) w0 2 d0 ->
 exists b obj len e,StepM d0 obj len e /\
  frontAt x (r+1) (p4 (upperP k)) (past b) (w0+u*(PK k+3)+n-t+PK k+2) (rN w) e /\
  (forall R,den (path (runsA p (Some w) R)) 0inf=obj (den R 0inf)).
Proof.
 intros X R0 K First Sum P U N T W0 Gl Gl2 Wb D0.
 destruct (lin3h96_series.scales k u K U) as ((Big & B1 & B2) & PKe & UPe & Mu & Mu4 & Sq & Mv & Cl).
 pose proof (lin3e216_room.compare_p4 (PK k) (upperP k) ltac:(lia)) as Up.
 destruct (trail_front r k x f w0 n t u extra path gl closed d0 X R0 K U N T W0 ltac:(lia) ltac:(lia) First D0) as (c & obj & len & d & Step & M & C & Eq).
 set (fr:=if closed then _ else _) in M,C. rewrite Gl2 in C. change (4+2 mod 2) with 4 in C.
 pose proof (lag_le fr x) as Lg.
 destruct (lin3xx3_read.payment fr (PK k) (P0K k) x (w0+u*(PK k+3)+n+extra-t) c p w (r+1) d (lin3ya5_price.level_floor k K) ltac:(lia) Wb X ltac:(lia)
   ltac:(apply (Nat.le_trans _ (lin3e707_train.ceiling k));[lia|apply Nat.pow_le_mono_l;lia]) C M) as (e & V & D).
 exists (match fr with F1=>false | _=>true end). do 2 eexists. exists e. split;[exact (StepM_trans _ _ _ _ _ _ _ Step V)|]. split.
 - replace (w0+u*(PK k+3)+n-t+PK k+2) with (w0+u*(PK k+3)+n+extra-t+p+2) by lia. destruct fr;exact D.
 - intro R. rewrite (Eq _),denA_some,lin3e51_sweepv.train_A,N2Nat.id. reflexivity.
Qed.

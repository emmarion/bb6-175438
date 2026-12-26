From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e35_kap lin3e41_tow lin3e41_fin lin3e38_lvl.
Import ListNotations.
From L3 Require Import lin3e229_hit lin3e39_inst lin3e268_profile lin3e272_lift lin3e229_window lin3e9_inv lin3e288_lifts lin3e245_window lin3e288_table lin3e40_w3 lin3e40_w4 lin3e272_residue lin3e288_profile lin3e267_class lin3e267_law.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque cT PL hitY target mZ hitValue hitCost.
Theorem higher_residue ka w i :
 (3<=ka)%nat -> (2*S (width ka i)<=PbK ka)%nat ->
 (width ka i<=PL ka 2)%nat ->
 baseY (higher ka (ka+9) (ka+10) w i)=
 (5*target ka (S i)+19) mod mZ (width ka i).
Proof.
 intros K L H.
 set (d:=higher ka (ka+9) (ka+10) w i).
 set (b:=cT ka (S (S i))).
 assert (W:(S (dh d)<=dP d)%nat).
 { exact (proj1 (proj2 (standard_regular ka 0 0 w (S (S i)) K))). }
 assert (J:dh d=width ka i).
 { unfold d,width. destruct i as [|[|i]];[change ((ka+9)%nat=(ka+9+2*0)%nat)|
   change ((ka+11)%nat=(ka+9+2*1)%nat)|reflexivity];lia. }
 assert (B:b mod mZ (dh d)=dc d).
 { unfold b,d. destruct i as [|[|i]];
   cbv [higher d4K d5K descriptor dc dh lin3e267_law.residue c4h];reflexivity. }
 rewrite <- (residueY d b b 0 W B B),J.
 pose proof (collision_residue ka (S i) (width ka i) b b 0 K L H eq_refl eq_refl) as T.
 rewrite hit_closed in T by exact (regPL ka _ K).
 unfold d. rewrite higher_size. exact T.
Qed.
Local Open Scope nat_scope.
Theorem upper_gates ka w i :
 3<=ka -> 2*S (width ka i)<=PbK ka -> width ka i<=PL ka 2 ->
 let d:=higher ka (ka+9) (ka+10) w i in
 frozenLifts (2*S (dP d)+2) (width ka i) (dkk d) (target ka (S i)) ->
 gates d.
Proof.
 intros K L H d F a A. apply orb_true_iff. right.
 assert (E:dh d=width ka i /\ dkc d=width ka i /\ djc d=S (width ka i)).
 { unfold d. destruct i as [|[|i]].
   - change (ka+9=width ka 0 /\ ka+9=width ka 0 /\ ka+10=S (width ka 0)). unfold width. lia.
   - change (ka+11=width ka 1 /\ ka+11=width ka 1 /\ ka+12=S (width ka 1)). unfold width. lia.
   - repeat split;reflexivity. }
 destruct E as [E [J R]]. rewrite E,J,R. unfold d.
 rewrite higher_residue by assumption. exact (F a A).
Qed.
Theorem three_rows_five : uniform 3 (standard 5 3 3 0).
Proof.
 apply standard_uniform;[lia|exact four_lifts|exact front_lifts|].
 intros i I0. replace i with 0 by lia.
 apply upper_gates;[lia| | |exact lifts_at_five].
 - replace (width 5 0) with (5+9) by reflexivity. exact (Hj9 5 ltac:(lia)).
 - replace (width 5 0) with (5+9) by reflexivity. pose proof (P3_ka 5 ltac:(lia)). lia.
Qed.

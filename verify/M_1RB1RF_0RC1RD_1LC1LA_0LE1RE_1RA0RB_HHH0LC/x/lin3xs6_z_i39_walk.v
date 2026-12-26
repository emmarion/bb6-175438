(* lin3xs6_z_i39_walk: lin3i39_walk WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3i39_walk. *)
From Coq Require Import Arith List ZArith NArith Lia.
From L3 Require Import lin3e105_skel lin3e111_marg lin3e123_tg.
Import ListNotations.
From L3 Require Import lin3e35_kap.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e707_train lin3e93_sweep lin3f10_guard lin3xs6_z_f10_guard lin3f10_stage lin3xs6_z_f10_stage lin3e714_reserve lin3xs6_z_e714_reserve lin3e707_cost lin3e707_token.
From L3 Require lin3xs6_rel.
From L3 Require Import lin3i39_walk.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma markers_Y r Y j h B xs g :
 rOK r -> (64<=Y)%Z -> j<>KV ->
 forall q b s,64<=q ->
 (forall x,q<=x<=q+length xs -> (BQ x<=B)%Z) ->
 Forall (fun g=>(B<=Z.of_N g<=64*Y)%Z) (xs++[g]) ->
 lin3xs6_z_e714_reserve.margin r Y j h q b s ->
 exists d,vtrain s (xs++[g])=Some d /\ lin3xs6_z_e714_reserve.margin r Y j h (q+length xs+1) (rN g) d.
Proof.
 intros R0 Y0 J. induction xs as [|x xs IH];intros q b s Q Bd F M.
 - cbn [length app vtrain] in *. inversion F as [|? ? (Lo & Hi) T];subst.
   assert (C:(mkGc j b q<=Z.of_N g)%Z).
   { pose proof (BQ_ge q). pose proof (Bd q ltac:(lia)). unfold mkGc. destruct j,b as [|[|[|[|[|b]]]]];lia. }
   destruct (marker_r r Y j h q b s g R0 Y0 Q J M C Hi) as (a & E & A).
   exists a. rewrite E. split;[reflexivity|]. replace (q+0+1) with (S q) by lia. exact A.
 - cbn [length app] in *. inversion F as [|? ? (Lo & Hi) T];subst.
   assert (C:(mkGc j b q<=Z.of_N x)%Z).
   { pose proof (BQ_ge q). pose proof (Bd q ltac:(lia)). unfold mkGc. destruct j,b as [|[|[|[|[|b]]]]];lia. }
   destruct (marker_r r Y j h q b s x R0 Y0 Q J M C Hi) as (a & E & A).
   destruct (IH (S q) (rN x) a ltac:(lia) ltac:(intros y Hy;apply Bd;lia) T A) as (d & V & D).
   exists d. cbn [vtrain]. rewrite E. split;[exact V|].
   replace (q+S (length xs)+1) with (S q+length xs+1) by lia. exact D.
Qed.
Definition entryR r Y (b:bool) q c :=
 if b then lin3xs6_z_e714_reserve.margin r Y K1 0 q c else lin3xs6_z_e714_reserve.margin r Y KE 1 q c.
Theorem gap_entryR r k b w xs g Y s :
 rOK r -> rOK (r+1) -> 3<=k -> 65<=w -> w+length xs+1<=lin3e707_train.ceiling k ->
 Forall (broad k) xs -> (p4 (PK k)<=Y)%Z -> (lin3xs6_rel.liftR r (Y) w) ->
 (p4 (P0K k)<=Z.of_N g<=64*Y)%Z ->
 leaving_r r k b w s ->
 exists d,vtrain s (xs++[g])=Some d /\
 entryR (r+1) Y b (w+length xs+(if b then 0 else 1)) (resE b xs g) d.
Proof.
 intros R0 R1 K Q C Bx Yp Lf (Glo & Ghi) L.
 destruct (large_scale k K) as (A & P & H).
 assert (Y0:(64<=Y)%Z) by lia.
 assert (X0:(0<=p4 (PK k))%Z) by lia.
 assert (Bd:forall x,x<=w+length xs+1 -> (BQ x<=p4 (P0K k))%Z).
 { intros x Hx. apply small_cost;[lia|]. unfold lin3e707_train.ceiling in C. lia. }
 assert (F:Forall (fun g=>(p4 (P0K k)<=Z.of_N g<=64*Y)%Z) (xs++[g])).
 { apply Forall_app. split.
   - revert Bx. apply Forall_impl. intros a (U & V). lia.
   - constructor;[lia|constructor]. }
 destruct b;cbn [leaving_r entryR resE] in *;unfold snugR in L.
 - pose proof (lift_reserve r _ Y _ _ _ _ _ ltac:(unfold rOK in R0;lia) X0 ltac:(lia) Lf L) as L1.
   destruct xs as [|x xs].
   + cbn [app length vtrain] in *.
     destruct (unwrap_r (r+1) Y 1 w s g R1 Y0 ltac:(lia) L1
       ltac:(pose proof (Bd w ltac:(lia));lia) Ghi) as (a & E & M).
     exists a. rewrite E. split;[reflexivity|]. replace (w+0+0) with w by lia. exact M.
   + cbn [app length] in *. inversion F as [|? ? (Lo & Hi) T];subst.
     destruct (unwrap_r (r+1) Y 1 w s x R1 Y0 ltac:(lia) L1
       ltac:(pose proof (Bd w ltac:(lia));lia) Hi) as (a & E & M).
     change (flipH 1) with 0 in M. change (if Nat.eqb 1 1 then w else w-1) with w in M.
     destruct (markers_Y (r+1) Y K1 0 (p4 (P0K k)) xs g R1 Y0 ltac:(discriminate) w _ a ltac:(lia)
       ltac:(intros y Hy;apply Bd;lia) T M) as (d & V & D).
     exists d. cbn [vtrain]. rewrite E. split;[exact V|].
     replace (w+S (length xs)+0) with (w+length xs+1) by lia. exact D.
 - pose proof (lift_reserve r _ Y _ _ _ _ _ ltac:(unfold rOK in R0;lia) X0 ltac:(lia) Lf L) as L1.
   destruct (markers_Y (r+1) Y KE 1 (p4 (P0K k)) xs g R1 Y0 ltac:(discriminate) w _ s ltac:(lia)
     ltac:(intros y Hy;apply Bd;lia) F L1) as (d & V & D).
   exists d;auto.
Qed.

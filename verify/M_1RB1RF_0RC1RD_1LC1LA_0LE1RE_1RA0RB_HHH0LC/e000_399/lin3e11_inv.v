From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b1_jump lin3r13_tlaw lin3e8_arith lin3e9_unit lin3e9_inv.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Local Open Scope Z_scope.
Definition gapsOf (P : nat) (rs : list Z) : list N := map (fun r => Z.to_N (KR P + 4 - 3 * r)) rs.
Lemma AP_top P : (1 <= P)%nat -> AP P + 10 <= 2 * 4 ^ Z.of_nat (S P).
Proof. intro HP. rewrite (AP_closed P HP), <- (LpN_Z P). lia. Qed.
Lemma RangeZ_of P r : (1 <= P)%nat -> Z.of_N (RloN P) <= r -> r <= AP P + 1 -> RangeZ P r.
Proof. intros HP H1 H2. pose proof (AP_top P HP). unfold RangeZ. lia. Qed.
Lemma gap_big P r : (1 <= P)%nat -> (1400 <= 2 * LpN P)%N -> RangeZ P r -> 4100 <= KR P + 4 - 3 * r.
Proof.
  intros HP HL (_ & H1 & _).
  assert (HK : KR P = 3 * AP P + 3 * Z.of_N (scN P) + 32) by (rewrite (KR_KU P HP); reflexivity).
  unfold scN in HK. lia.
Qed.
Lemma gz_gapsOf P rs : (1 <= P)%nat -> (1400 <= 2 * LpN P)%N -> Forall (RangeZ P) rs ->
  map gz (gapsOf P rs) = map (gOut (KR P)) rs.
Proof.
  intros HP HL H. unfold gapsOf. rewrite map_map. induction H as [|r rs Hr _ IH]; [reflexivity|].
  cbn [map]. rewrite IH. f_equal. pose proof (gap_big P r HP HL Hr). unfold gz, gOut. rewrite Z2N.id by lia. lia.
Qed.
Lemma GapOK_gapsOf P h c rs : (1 <= P)%nat -> (1400 <= 2 * LpN P)%N -> Forall (RangeZ P) rs ->
  Forall (fun r => r mod mZ h = c) rs -> Forall (GapOK P h c) (gapsOf P rs).
Proof.
  intros HP HL H. unfold gapsOf. induction H as [|r rs Hr _ IH]; intro Hc; [constructor|].
  cbn [map]. constructor; [|apply IH; exact (Forall_inv_tail Hc)].
  pose proof (gap_big P r HP HL Hr) as Hb. split; [lia|]. rewrite Z2N.id by lia.
  replace (KR P + 4 - 3 * r) with (KR P + 6 - 3 * r - 2) by lia. apply block_res. exact (Forall_inv Hc).
Qed.
Lemma Forall_removelast {A} (Q : A -> Prop) l : Forall Q l -> Forall Q (removelast l).
Proof.
  induction 1 as [|x l Hx Hl IH]; [constructor|]. destruct l as [|y l]; [constructor|].
  change (removelast (x :: y :: l)) with (x :: removelast (y :: l)). constructor; assumption.
Qed.
Lemma removelast_length {A} (l : list A) : length (removelast l) = pred (length l).
Proof.
  induction l as [|x l IH]; [reflexivity|]. destruct l as [|y l]; [reflexivity|].
  change (removelast (x :: y :: l)) with (x :: removelast (y :: l)). cbn [length] in *. rewrite IH. reflexivity.
Qed.
Lemma trR_snoc K l : forall r g, removelast (trR K r (l ++ [g])) = trR K r l.
Proof.
  induction l as [|x l IH]; intros r g; [reflexivity|]. cbn [app trR].
  destruct (trR K (x + 4 * r - K) (l ++ [g])) eqn:E; [exfalso; exact (trR_ne _ _ _ E)|].
  rewrite <- E. change (removelast (r :: trR K (x + 4 * r - K) (l ++ [g]))) with
    (match trR K (x + 4 * r - K) (l ++ [g]) with [] => [] | _ :: _ => r :: removelast (trR K (x + 4 * r - K) (l ++ [g])) end).
  rewrite E. rewrite <- E, IH. reflexivity.
Qed.

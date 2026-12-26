From BusyCoq Require BB62.
From L3 Require lin3w_wipe.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_round lin3b2_rle lin3b2_sim lin3d38_level0 lin3s2_level0 lin3s3_ret lin3s3_walk.
From Coq Require Import List Arith Lia NArith Bool.
Import ListNotations.
Definition bigF : nat := Nat.pow 2 40.
Definition try_ret2 (c : rcfg) : option (rcfg * N) :=
  match c with
  | (C, LL, S1, (S0, a) :: Rr) =>
    if (2 <=? a)%N then
      match parseTop bigF LL with
      | Some Tk => Some ((C, LL0, S1, preB ++ retV Tk (pushm S0 (a - 2) Rr)), 0%N)
      | None => None
      end
    else None
  | _ => None
  end.
Theorem try_ret2_sound c c' k : try_ret2 c = Some (c', k) -> LB (denote c) (denote c') k.
Proof.
  destruct c as [[[q LL] s] RR]. destruct q, s; cbn [try_ret2]; try discriminate.
  destruct RR as [|[[] a] Rr]; try discriminate.
  destruct (N.leb_spec 2 a) as [Ha|]; [|discriminate].
  destruct (parseTop bigF LL) as [Tk|] eqn:EP; [|discriminate].
  intro H. apply Some_pair_inj in H. destruct H as [<- <-].
  destruct (parseTop_spec _ _ _ EP) as [-> HF].
  apply LB_of_progress, ret_run; assumption.
Qed.
Definition try_walkN2 (c : rcfg) : option (rcfg * N) :=
  match c with
  | (C, LL, S1, (S0, a) :: Rr) =>
    if (2 <=? a)%N then
      match parseToks bigF LL with
      | ([], _) => None
      | (Tk, Lr) => Some ((C, Lr, S1, pushm S0 2 (retV Tk (pushm S0 (a - 2) Rr))), 0%N)
      end
    else None
  | _ => None
  end.
Theorem try_walkN2_sound c c' k : try_walkN2 c = Some (c', k) -> LB (denote c) (denote c') k.
Proof.
  destruct c as [[[q LL] s] RR]. destruct q, s; cbn [try_walkN2]; try discriminate.
  destruct RR as [|[[] a] Rr]; try discriminate.
  destruct (N.leb_spec 2 a) as [Ha|]; [|discriminate].
  destruct (parseToks bigF LL) as [Tk Lr] eqn:EP.
  assert (HG : forall c2, Some (c2, 0%N) = Some (c', k) -> c2 = c' /\ k = 0%N)
    by (intros c2 H; injection H as <- <-; split; reflexivity).
  destruct Tk as [|t0 Tk0]; [discriminate|].
  intro H. apply HG in H. destruct H as [<- ->].
  destruct (parseToks_spec _ _ _ _ EP) as [-> HF].
  set (Tk := t0 :: Tk0) in *.
  set (r := den (pushm S0 (a - 2) Rr) 0inf).
  pose proof (lin3w_wipe.walk2_sound (map N.to_nat Tk) [Tp] (den Lr 0inf) r eq_refl) as H.
  rewrite walk2_all in H by exact HF. cbn [fst snd] in H.
  apply multistep_evstep_iff in H. destruct H as [t Ht].
  assert (E1 : denote (C, stackN Tk ++ Lr, S1, (S0, a) :: Rr) =
               lin3w_wipe.CHr (den Lr 0inf) (map N.to_nat Tk) [Tp] r).
  { rewrite denote_eq, stackN_den. unfold lin3w_wipe.CHr.
    unfold r. rewrite pushm_den. cbn [den rs rc].
    replace (N.to_nat a) with (2 + N.to_nat (a - 2)) by lia. rewrite <- app_lpow_add. reflexivity. }
  assert (Hx : forall a b c2 k2, a = b -> LB b c2 k2 -> LB a c2 k2) by (intros a0 b0 c2 k2 ->; exact (fun h => h)).
  apply (Hx _ _ _ _ E1). exists t. split; [lia|].
  unfold lin3w_wipe.CHr in Ht. cbn [ls] in Ht.
  rewrite denote_eq. rewrite pushm_den.
  rewrite (lin3w_wipe.rs_tl0r _ r (lin3d38_level0.startsPO'_fw (map N.to_nat Tk) [Tp] eq_refl)) in Ht.
  rewrite (retV_den Tk [Tp] (pushm S0 (a - 2) Rr) r HF eq_refl) in Ht by (cbn [tl0 rs]; reflexivity).
  unfold lin3w_wipe.CHr. exact Ht.
Qed.

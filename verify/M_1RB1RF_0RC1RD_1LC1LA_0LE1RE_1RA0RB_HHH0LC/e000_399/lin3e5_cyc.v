From BusyCoq Require Import Individual62.
From L3 Require Import lin3t_round lin3b2_rle lin3b2_sim lin3s4_sim lin3s10_lm lin3s11_frame lin3e4_loc.
From Coq Require Import List Arith Lia NArith Bool.
Import ListNotations.
Definition roundV (v : lmv) : option (rcfg * N) := try_round (vn v) (vL0 v) (vX v) (vT v) (vR v).
Definition roundM (c : rcfg) : option (rcfg * N) := match mklmv c with Some v => roundV v | None => None end.
Lemma roundM_sound : MSound roundM.
Proof.
  intros c c' k H. unfold roundM in H. destruct (mklmv c) as [v|] eqn:Ev; [|discriminate].
  destruct (mklmv_den _ _ Ev) as [E _]. rewrite E. exact (try_round_sound _ _ _ _ _ _ _ H).
Qed.
Definition roundG (v : lmv) : bool := len2 (vR v).
Lemma round_local : LocalVD (fun v _ => roundV v) roundG.
Proof.
  apply LocalV_D. intros v c c2 c' k X Hg H. unfold roundG in Hg. unfold roundV, try_round in H |- *. vsimpl.
  destruct (roundT (vX v) (vT v)) as [[[Y T'] cc]|]; [|discriminate].
  destruct (rest_take (vR v) (N.of_nat cc)) as [R2|] eqn:Er; [|discriminate].
  destruct (rest_take_app _ _ _ X Hg Er) as [Er' _]. rewrite Er'.
  injection H as <- <-. rewrite lm_out_app. reflexivity.
Qed.
Theorem round_wloc : WLoc (gV (fun v _ => roundV v) roundG).
Proof.
  apply (gV_wloc _ _ roundM).
  - exact roundM_sound.
  - intros c v Hv. unfold roundM. rewrite Hv. reflexivity.
  - exact round_local.
Qed.

(* 3 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require lin3e19_can.
From L3 Require Import c2_to_c9_glue r2_to_r6_sym r_to_t_count.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3c4_gap.
Import lin3r_round lin3t_round lin3b1_jump.
Local Open Scope nat_scope.
Lemma roundT_c_le4 X T Y T' c : roundT X T = Some (Y, T', c) -> c <= 4.
Proof.
  intro H. destruct X as [|[] [|[] W]]; cbv [roundT rest] in H; try discriminate.
  destruct (sweepE [3] W) as [K W' | K |]; [| |discriminate].
  - destruct (walk K W'); [|discriminate]. inversion H; subst. lia.
  - destruct (endT K T) as [[[[K' W'] T''] c']|] eqn:He; [|discriminate].
    destruct (walk K' W'); [|discriminate]. inversion H; subst.
    destruct T; cbn [endT] in He; try (inversion He; subst; lia);
    destruct K as [|t K]; try discriminate;
    destruct (3 <=? t); try (inversion He; subst; lia);
    destruct (t =? 2); try discriminate; destruct K as [|s K]; try discriminate; inversion He; subst; lia.
Qed.
Lemma usedF_succ F s k : famOK F -> s <= maxS F -> k < s -> exists c,
  usedF F s (S k) = usedF F s k + c /\ c <= 4.
Proof.
  intros HF Hs Hk. destruct (phiF_step F HF (s - k) ltac:(lia)) as [c Hc].
  replace (s - k - 1) with (s - S k) in Hc by lia. exists c.
  pose proof (roundT_cells _ _ _ _ _ Hc) as HC.
  pose proof (usedF_eq F s k HF Hs ltac:(lia)) as E1. pose proof (usedF_eq F s (S k) HF Hs ltac:(lia)) as E2.
  unfold cellsF in E1, E2. split; [lia|]. exact (roundT_c_le4 _ _ _ _ _ Hc).
Qed.
Lemma usedF_0 F s : famOK F -> s <= maxS F -> usedF F s 0 = 0.
Proof. intros HF Hs. pose proof (usedF_eq F s 0 HF Hs ltac:(lia)). replace (s - 0) with s in H by lia. lia. Qed.
End lin3c4_gap.

Module lin3e16_res.
Import Individual62 lin3c2_coll lin3c2_phi.
(* The frozen words behind the register, with the gaps gs in front of them. *)
Fixpoint memR (P c : nat) (gs : list nat) (R : side) : side :=
  match gs with [] => R | g :: gs' => [S0]^^g *> D7 (Vpl (S P)) ([S0]^^c *> memR P c gs' R) end.
End lin3e16_res.

Module lin3e26_step.
Import lin3b1_jump lin3c4_gap.
Lemma usedF_le4 F s : famOK F -> s <= maxS F -> forall k, k <= s -> usedF F s k <= 4 * k.
Proof.
  intros HF Hs. induction k as [|k IH]; intro Hk; [rewrite usedF_0 by assumption; lia|].
  destruct (usedF_succ F s k HF Hs ltac:(lia)) as (cc & E & Hc). specialize (IH ltac:(lia)). lia.
Qed.
(* A landing r and its shifted value vv r. The last landing of a trail is multiplied by 1021 there. *)
Definition vv (cr r : Z) : Z := (255 * r + cr)%Z.
Definition reOf (cr r : Z) : Z := (1021 * r + 4 * cr)%Z.
Lemma reOf_spec cr rl x : vv cr x = (1021 * vv cr rl)%Z -> x = reOf cr rl.
Proof. unfold vv, reOf. lia. Qed.
End lin3e26_step.

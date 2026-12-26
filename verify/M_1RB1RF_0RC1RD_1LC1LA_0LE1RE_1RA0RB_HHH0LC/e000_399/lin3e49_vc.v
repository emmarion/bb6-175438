From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3k_phi lin3b1_jump lin3r20_round lin3r20_jumpc lin3s7_blk lin3r13_psi lin3e9_unit lin3e15_psi.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
Local Open Scope N_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma phiVO_word P hb w : okG w -> length w = P -> phiFN (FVO P) (stOf P hb (idx w)) = (vbody [hdd hb] w, vtail w).
Proof.
  intros Hok Hl. destruct (okG_blk w Hok) as (_ & Hlt & Hb). rewrite Hl in Hlt, Hb.
  cbn [phiFN]. unfold phiVON, phiVO_hwN, stOf, offR. cbn [isOdd levF]. pose proof (LpN_pos P).
  destruct hb; cbn [regN hdd N.eqb Pos.eqb].
  - destruct (N.eqb_spec (idx w + (LpN P + 1)) 0); [lia|]. destruct (N.leb_spec (idx w + (LpN P + 1)) (LpN P)); [lia|].
    cbn [fst snd]. rewrite blkFast_eq. replace (idx w + (LpN P + 1) - LpN P - 1) with (idx w) by lia. rewrite Hb. reflexivity.
  - destruct (N.eqb_spec (idx w + 1) 0); [lia|]. destruct (N.leb_spec (idx w + 1) (LpN P)); [|lia].
    cbn [fst snd]. rewrite blkFast_eq. replace (idx w + 1 - 1) with (idx w) by lia. rewrite Hb. reflexivity.
Qed.
Lemma psiVO_G P hb w : (1 <= P)%nat -> okG w -> length w = P -> 1 <= idx w ->
  psi (FVO P) (stOf P hb (idx w)) = (Ev w + Kc (FVO P) (regN hb))%Z /\ stOf P hb (idx w) <= maxSN (FVO P).
Proof.
  intros HP Hok Hl H1. destruct (okG_blk w Hok) as (_ & Hlt & Hb). rewrite Hl in Hlt, Hb.
  destruct (region_ok (FVO P) (regN hb) (idx w) HP Hlt H1 ltac:(cbn; discriminate) ltac:(intros _; destruct hb; [left|right]; reflexivity))
    as (Hh & Hrr & Hoff & Hm).
  change (idx w + offR (FVO P) (regN hb)) with (stOf P hb (idx w)) in Hh, Hrr, Hoff, Hm.
  split; [|exact Hm].
  pose proof (psi_fam_G (FVO P) (stOf P hb (idx w)) HP) as E. cbn [levF] in E.
  rewrite Hrr in E. rewrite Hb in E. specialize (E Hm Hlt).
  rewrite E, Hoff, Hh. unfold Kc. cbn [levF]. lia.
Qed.
Definition mkp2 (a b : nat) : option ps :=
  match a, b with
  | 1%nat, 0%nat => Some lin3k_phi.pA | 1%nat, 1%nat => Some pB | 1%nat, 2%nat => Some pBp
  | 0%nat, 0%nat => Some pC | 0%nat, 1%nat => Some pD | 0%nat, 2%nat => Some pDp
  | _, _ => None
  end.
Lemma mkp2_dg a b x : mkp2 a b = Some x -> pdig x = [a; b].
Proof.
  destruct a as [|[|a]]; destruct b as [|[|[|b]]]; cbn [mkp2]; intro H; inversion H; reflexivity.
Qed.
Fixpoint prs (D : list nat) : option (list ps) :=
  match D with
  | [] => Some []
  | a :: D1 => match D1 with
               | b :: D' => match mkp2 a b, prs D' with Some x, Some W => Some (x :: W) | _, _ => None end
               | [] => None
               end
  end.
Lemma prs_dg_aux n : forall D W, (length D <= n)%nat -> prs D = Some W -> dg W = D.
Proof.
  induction n as [|n IH]; intros D W HL H.
  - destruct D; [|cbn in HL; lia]. cbn in H. injection H as <-. reflexivity.
  - destruct D as [|a [|b D']]; cbn [prs] in H; try discriminate.
    + injection H as <-. reflexivity.
    + destruct (mkp2 a b) as [x|] eqn:E; [|discriminate]. destruct (prs D') as [W'|] eqn:E'; [|discriminate].
      injection H as <-. cbn [dg]. rewrite (mkp2_dg _ _ _ E), (IH D' W' ltac:(cbn [length] in HL; lia) E'). reflexivity.
Qed.
Lemma prs_dg D W : prs D = Some W -> dg W = D.
Proof. exact (prs_dg_aux (length D) D W (le_n _)). Qed.

From BusyCoq Require BB62 Helper TM.
From L3 Require lin3e1b_fastphi2 lin3s4_traing lin3s5_absorb lin3s5_vdesc.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3m3_chain.
From Coq Require Import List Arith Lia ZArith NArith Bool.
Import ListNotations.
Definition fuH : nat := 64.
Definition fuK : nat := 1000000.
Fixpoint canonStrideF (w fuel : nat) (X : list rt) (T : tailT) (k : nat) : option nat :=
  match lin3s5_absorb.canonF3 X T with
  | Some _ => Some k
  | None =>
    match fuel with
    | O => None
    | S f => match iterC w X T with Some (Y, T', _) => canonStrideF w f Y T' (k + w) | None => None end
    end
  end.
Definition cstepChkK3 (fc : nat) (k : N) (F : fam) (s : N) (R : list run) : option (N * nat * fam * N * list run) :=
  match R with
  | (S0, G) :: R1 =>
    let gc := (G - lin3s5_vdesc.usedWQ F s k)%N in
    if (N.leb k s && N.leb (lin3s5_vdesc.usedWQ F s k) G && N.leb gc 64)%bool then
    match wtake R1 [] with
    | Some (w, h, R') =>
      let PS := lin3e1b_fastphi2.phiFNW2 F (s - k) in
      let cells := tc (snd PS) ++ repeat S0 (N.to_nat gc) ++ w in
      match tokz cells 0 [] with
      | Some (Y, T') =>
        if sym_list_eqb (flat Y ++ tc T') cells then
        match canonStrideF 1 fc (enc (fst PS) ++ Y) T' 0 with
        | Some k2 =>
          match iterC k2 (enc (fst PS) ++ Y) T' with
          | Some (Z, T'', u) =>
            if N.leb (N.of_nat u) h then
              match lin3s5_absorb.canonF3 Z T'' with
              | Some (F2, s2, _) => Some ((3 * k + 3 * N.of_nat k2)%N, 0%nat, F2, s2, pushn S0 (h - N.of_nat u) R')
              | None => None
              end
            else None
          | None => None
          end
        | None => None
        end
        else None
      | None => None
      end
    | None => None
    end
    else None
  | _ => None
  end.
Theorem cstepChkK3_sound fc k F s R inc z F2 s2 R2 l0 n : famOK F -> (s <= maxSN F)%N ->
  cstepChkK3 fc k F s R = Some (inc, z, F2, s2, R2) ->
  famOK F2 /\ (s2 <= maxSN F2)%N /\
  cfgR l0 n (enc (fst (phiFN F s))) (tc (snd (phiFN F s)) *> den R 0inf) -[tm]->*
  cfgR l0 (N.to_nat inc + n) (enc (fst (phiFN F2 s2))) (tc (snd (phiFN F2 s2)) *> den R2 0inf).
Proof.
  intros HF Hs. unfold cstepChkK3.
  destruct R as [|[[] G] R1]; try discriminate.
  rewrite !lin3s5_vdesc.usedWQ_eq, !lin3s4_traing.usedW_eq.
  destruct (N.leb k s && N.leb (usedFN F s k) G && N.leb (G - usedFN F s k) 64)%bool eqn:Eb; [|discriminate].
  apply andb_prop in Eb as [Eb _]. apply andb_prop in Eb as [Hk Hu]. apply N.leb_le in Hk. apply N.leb_le in Hu.
  destruct (wtake R1 []) as [[[w h] R']|] eqn:Ew; [|discriminate].
  rewrite lin3e1b_fastphi2.phiFNW2_eq.
  set (gc := (G - usedFN F s k)%N).
  set (cells := tc (snd (phiFN F (s - k))) ++ repeat S0 (N.to_nat gc) ++ w).
  destruct (tokz cells 0 []) as [[Y T']|]; [|discriminate].
  destruct (sym_list_eqb (flat Y ++ tc T') cells) eqn:Ec; [|discriminate]. apply sym_list_eqb_eq in Ec.
  destruct (canonStrideF 1 fc (enc (fst (phiFN F (s - k))) ++ Y) T' 0) as [k2|]; [|discriminate].
  destruct (iterC k2 (enc (fst (phiFN F (s - k))) ++ Y) T') as [[[Z T''] u]|] eqn:Ei; [|discriminate].
  destruct (N.leb_spec (N.of_nat u) h) as [Hh|]; [|discriminate].
  destruct (lin3s5_absorb.canonF3 Z T'') as [[[F3 s3] PS3]|] eqn:EC; [|discriminate].
  intro H. injection H as <- <- <- <- <-.
  destruct (lin3s5_absorb.canonF3_spec _ _ _ _ _ EC) as (HF3 & Hs3 & EZ & ET & _).
  split; [exact HF3|]. split; [exact Hs3|].
  pose proof (wtake_spec R1 [] w h R' Ew) as EW. cbn [Str_app] in EW.
  cbn [den]. rewrite EW.
  destruct (phi_jump_N F s k G l0 n (w *> [S0]^^(N.to_nat h) *> den R' 0inf) HF Hs Hk Hu) as (t1' & _ & R1').
  eapply evstep_trans; [apply (without_counter _ _ _ _ R1')|].
  fold gc.
  assert (Ew' : [S0]^^(N.to_nat gc) *> w *> [S0]^^(N.to_nat h) *> den R' 0inf =
                (repeat S0 (N.to_nat gc) ++ w) *> [S0]^^(N.to_nat h) *> den R' 0inf)
    by (rewrite Str_app_assoc, repeat_lpow; reflexivity).
  rewrite Ew'.
  rewrite (ident_cfg l0 _ _ Y (snd (phiFN F (s - k))) T' (repeat S0 (N.to_nat gc) ++ w)
             ([S0]^^(N.to_nat h) *> den R' 0inf) Ec).
  destruct (iterC_steps_b k2 _ T' Z T'' u h l0 (3 * N.to_nat k + n) (den R' 0inf) Ei Hh) as (t2 & _ & R2').
  eapply evstep_trans; [apply (without_counter _ _ _ _ R2')|].
  rewrite pushn_den, EZ, ET.
  replace (3 * k2 + (3 * N.to_nat k + n))%nat with (N.to_nat (3 * k + 3 * N.of_nat k2) + n)%nat by lia.
  apply evstep_refl.
Qed.
Definition cstepStep3 (fu fc : nat) (F : fam) (s : N) (R : list run) : option (N * nat * fam * N * list run) :=
  match R with
  | (S0, G) :: _ => cstepChkK3 fc (lin3s5_absorb.jumpF fu F s G) F s R
  | _ => None
  end.
Lemma cstepStep3_sound fu fc F s R inc z F2 s2 R2 l0 n : famOK F -> (s <= maxSN F)%N ->
  cstepStep3 fu fc F s R = Some (inc, z, F2, s2, R2) ->
  famOK F2 /\ (s2 <= maxSN F2)%N /\
  cfgR l0 n (enc (fst (phiFN F s))) (tc (snd (phiFN F s)) *> den R 0inf) -[tm]->*
  cfgR l0 (N.to_nat inc + n) (enc (fst (phiFN F2 s2))) (tc (snd (phiFN F2 s2)) *> den R2 0inf).
Proof.
  intros HF Hs. unfold cstepStep3. destruct R as [|[[] G] R']; try discriminate.
  apply cstepChkK3_sound; assumption.
Qed.
Definition fuR : nat := 64.

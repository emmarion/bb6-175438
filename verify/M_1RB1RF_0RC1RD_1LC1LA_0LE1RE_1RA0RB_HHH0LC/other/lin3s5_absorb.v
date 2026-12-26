From BusyCoq Require BB62 Helper TM.
From L3 Require lin3e0_fastphi lin3e1b_fastphi2 lin3m3_child lin3s4_traing lin3s5_child.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3b2_fast lin3e0_sim7 lin3c3_marker.
From Coq Require Import List Arith Lia ZArith NArith Bool.
Import ListNotations.
Definition usedP (F : fam) (s k : N) (c0 : nat) : N :=
  (3 * k + N.of_nat (cellsP (lin3e1b_fastphi2.phiFNW2 F (s - k))) - N.of_nat c0)%N.
Fixpoint kdownF (fuel : nat) (F : fam) (s G : N) (c0 : nat) (k : N) : N :=
  match fuel with
  | O => k
  | S f => let u := usedP F s k c0 in
           if (u <=? G)%N then k else if (k =? 0)%N then k else kdownF f F s G c0 (k - ((u - G) / 3 + 1))
  end.
Fixpoint kupF (fuel : nat) (F : fam) (s G : N) (c0 : nat) (k : N) : N :=
  match fuel with
  | O => k
  | S f => if (s <=? k)%N then k else if (usedP F s (k + 1) c0 <=? G)%N then kupF f F s G c0 (k + 1) else k
  end.
Definition jumpF (fu : nat) (F : fam) (s G : N) : N :=
  let c0 := cellsP (lin3e1b_fastphi2.phiFNW2 F s) in
  kupF 8 F s G c0 (kdownF fu F s G c0 (N.min s ((G + N.of_nat c0) / 3))).
Definition fuA : nat := 64.
Definition fuL : nat := 100000.
Definition cellsQ (PS : list nat * tailT) : nat := (lin3s5_child.cellsD (fst PS) + tlen (snd PS))%nat.
Lemma cellsQ_eq PS : cellsQ PS = cellsP PS.
Proof.
  destruct PS as [D T]. unfold cellsQ, cellsP. cbn [fst snd].
  pose proof (lin3s5_child.cellsD_eq D) as E. unfold cellsP in E. cbn [fst snd tlen tc length] in E.
  rewrite E. lia.
Qed.
Definition canonF3 (X : list rt) (T : tailT) : option (fam * N * (list nat * tailT)) :=
  match lin3s5_child.rt2dgA X 0 [] with
  | Some Dl =>
    match decodeW Dl T with
    | Some (Fm, sm) =>
      if (famOKb Fm && N.leb sm (lin3e0_fastphi.maxSNW Fm))%bool then
        let PS := lin3e1b_fastphi2.phiFNW2 Fm sm in
        if (rts_eqb X (enc (fst PS)) && tail_eqb T (snd PS))%bool then Some (Fm, sm, PS) else None
      else None
    | None => None
    end
  | None => None
  end.
Lemma canonF3_spec X T F s PS : canonF3 X T = Some (F, s, PS) ->
  famOK F /\ (s <= maxSN F)%N /\ X = enc (fst (phiFN F s)) /\ T = snd (phiFN F s) /\
  PS = lin3e1b_fastphi2.phiFNW2 F s.
Proof.
  unfold canonF3. destruct (lin3s5_child.rt2dgA X 0 []) as [Dl|]; [|discriminate].
  destruct (decodeW Dl T) as [[F0 s0]|]; [|discriminate].
  destruct (famOKb F0 && N.leb s0 (lin3e0_fastphi.maxSNW F0))%bool eqn:E; [|discriminate].
  destruct (rts_eqb X _ && tail_eqb T _)%bool eqn:E'; [|discriminate].
  intro H. injection H as <- <- <-.
  apply andb_prop in E as [E1 E2]. apply andb_prop in E' as [E3 E4].
  apply famOKb_sound in E1. apply N.leb_le in E2. apply rts_eqb_eq in E3. apply tail_eqb_eq in E4.
  rewrite lin3e0_fastphi.maxSNW_eq in E2. rewrite lin3e1b_fastphi2.phiFNW2_eq in E3, E4.
  rewrite lin3e1b_fastphi2.phiFNW2_eq. auto.
Qed.
Definition jumpF3 (fu : nat) (F : fam) (s G : N) (PS : list nat * tailT) (dh : Z * Z) : N * (list nat * tailT) :=
  if (G <=? 8)%N then (0%N, PS) else
  let c0 := cellsQ PS in
  let k := N.min s (Z.to_N ((Z.of_N G - 2 - fst dh) / 3)) in
  let PSk := lin3e1b_fastphi2.phiFNW2 F (s - k) in
  let u := (3 * k + N.of_nat (cellsQ PSk) - N.of_nat c0)%N in
  if ((u <=? G) && (G - u <=? 2))%N%bool then (k, PSk)
  else let k' := jumpF fu F s G in (k', lin3e1b_fastphi2.phiFNW2 F (s - k')).
Lemma jumpF3_spec fu F s G PS dh k PSk : PS = lin3e1b_fastphi2.phiFNW2 F s ->
  jumpF3 fu F s G PS dh = (k, PSk) -> PSk = lin3e1b_fastphi2.phiFNW2 F (s - k).
Proof.
  intros HPS. unfold jumpF3.
  destruct (G <=? 8)%N.
  - intro H. injection H as <- <-. rewrite N.sub_0_r. exact HPS.
  - destruct (_ && _)%bool; intro H; injection H as <- <-; reflexivity.
Qed.
Definition checkAt (F2 : fam) (s2 : N) (Y : list rt) (T' : tailT) : option (list nat * tailT) :=
  if (famOKb F2 && N.leb s2 (lin3e0_fastphi.maxSNW F2))%bool then
    let PS := lin3e1b_fastphi2.phiFNW2 F2 s2 in
    if (rts_eqb Y (enc (fst PS)) && tail_eqb T' (snd PS))%bool then Some PS else None
  else None.
Lemma checkAt_spec F2 s2 Y T' PS : checkAt F2 s2 Y T' = Some PS ->
  famOK F2 /\ (s2 <= maxSN F2)%N /\ Y = enc (fst (phiFN F2 s2)) /\ T' = snd (phiFN F2 s2) /\
  PS = lin3e1b_fastphi2.phiFNW2 F2 s2.
Proof.
  unfold checkAt.
  destruct (famOKb F2 && N.leb s2 (lin3e0_fastphi.maxSNW F2))%bool eqn:E; [|discriminate].
  destruct (rts_eqb Y _ && tail_eqb T' _)%bool eqn:E'; [|discriminate].
  intro H. injection H as <-.
  apply andb_prop in E as [E1 E2]. apply andb_prop in E' as [E3 E4].
  apply famOKb_sound in E1. apply N.leb_le in E2. apply rts_eqb_eq in E3. apply tail_eqb_eq in E4.
  rewrite lin3e0_fastphi.maxSNW_eq in E2. rewrite lin3e1b_fastphi2.phiFNW2_eq in E3, E4.
  rewrite lin3e1b_fastphi2.phiFNW2_eq. auto.
Qed.
Definition canonFB (r : N) (Y : list rt) (T' : tailT) : option (fam * N * (list nat * tailT) * Z) :=
  match canonF3 Y T' with
  | Some (F2, s2, PS2) => Some (F2, s2, PS2, (4 * Z.of_N r - Z.of_N s2 + 2)%Z)
  | None => None
  end.
Definition canonP (F : fam) (r : N) (cr : Z) (Y : list rt) (T' : tailT) : option (fam * N * (list nat * tailT) * Z) :=
  match F with
  | FO P Tq =>
    let s2p := Z.to_N (4 * Z.of_N r - cr) in
    match checkAt (FO (S P) Tq) s2p Y T' with
    | Some PS2 => Some (FO (S P) Tq, s2p, PS2, (cr + 2)%Z)
    | None => canonFB r Y T'
    end
  | _ => canonFB r Y T'
  end.
Lemma canonP_spec F r cr Y T' F2 s2 PS2 cr' : canonP F r cr Y T' = Some (F2, s2, PS2, cr') ->
  famOK F2 /\ (s2 <= maxSN F2)%N /\ Y = enc (fst (phiFN F2 s2)) /\ T' = snd (phiFN F2 s2) /\
  PS2 = lin3e1b_fastphi2.phiFNW2 F2 s2.
Proof.
  assert (Hfb : canonF3 Y T' = None \/ exists F3 s3 PS3, canonF3 Y T' = Some (F3, s3, PS3)).
  { destruct (canonF3 Y T') as [[[a b] c]|]; [right; eauto|left; reflexivity]. }
  unfold canonP.
  assert (HFB : canonFB r Y T' = Some (F2, s2, PS2, cr') ->
                famOK F2 /\ (s2 <= maxSN F2)%N /\ Y = enc (fst (phiFN F2 s2)) /\ T' = snd (phiFN F2 s2) /\
                PS2 = lin3e1b_fastphi2.phiFNW2 F2 s2).
  { unfold canonFB. destruct (canonF3 Y T') as [[[a b] c]|] eqn:EC; [|discriminate].
    intro H. injection H as <- <- <- _. exact (canonF3_spec _ _ _ _ _ EC). }
  destruct F as [P Tq|P Tq|P|P]; try exact HFB.
  destruct (checkAt (FO (S P) Tq) (Z.to_N (4 * Z.of_N r - cr)) Y T') as [PS|] eqn:EA; [|exact HFB].
  intro H. injection H as <- <- <- _. exact (checkAt_spec _ _ _ _ _ EA).
Qed.
Definition absorbStep3 (fu : nat) (F : fam) (s : N) (PS : list nat * tailT) (dh : Z * Z) (R : list run)
  : option (N * fam * N * (list nat * tailT) * (Z * Z) * list run) :=
  match R with
  | (S0, G) :: (S1, m) :: (S0, H) :: R' =>
    if N.eqb m 6 then
    let '(k, PSk) := jumpF3 fu F s G PS dh in
    let cPk := cellsQ PSk in
    let cP := cellsQ PS in
    let u := (3 * k + N.of_nat cPk - N.of_nat cP)%N in
    if (N.leb k s && N.leb u G && N.leb (G - u) 8)%bool then
      match mcontact (enc (fst PSk)) (snd PSk) (N.to_nat (G - u)) with
      | Some (Y, T', c) =>
        if N.leb (N.of_nat c) H then
          match canonP F (s - k) (snd dh) Y T' with
          | Some (F2, s2, PS2, cr') =>
              Some ((3 * k + 3)%N, F2, s2, PS2, ((Z.of_nat cPk - Z.of_nat cP)%Z, cr'),
                    pushn S0 (H - N.of_nat c) R')
          | None => None
          end
        else None
      | None => None
      end
    else None
    else None
  | _ => None
  end.
Theorem absorbStep3_sound fu F s PS dh R inc F2 s2 PS2 dh2 R2 l0 n : famOK F -> (s <= maxSN F)%N ->
  PS = lin3e1b_fastphi2.phiFNW2 F s ->
  absorbStep3 fu F s PS dh R = Some (inc, F2, s2, PS2, dh2, R2) ->
  famOK F2 /\ (s2 <= maxSN F2)%N /\ PS2 = lin3e1b_fastphi2.phiFNW2 F2 s2 /\
  cfgR l0 n (enc (fst (phiFN F s))) (tc (snd (phiFN F s)) *> den R 0inf) -[tm]->*
  cfgR l0 (N.to_nat inc + n) (enc (fst (phiFN F2 s2))) (tc (snd (phiFN F2 s2)) *> den R2 0inf).
Proof.
  intros HF Hs HPS. unfold absorbStep3.
  destruct R as [|[[] G] [|[[] m] [|[[] H] R']]]; try discriminate.
  destruct (N.eqb_spec m 6) as [->|]; [|discriminate].
  destruct (jumpF3 fu F s G PS dh) as [k PSk] eqn:EJ.
  pose proof (jumpF3_spec _ _ _ _ _ _ _ _ HPS EJ) as HPSk. subst PSk PS.
  cbv zeta. rewrite !cellsQ_eq.
  change (3 * k + N.of_nat (cellsP (lin3e1b_fastphi2.phiFNW2 F (s - k))) -
          N.of_nat (cellsP (lin3e1b_fastphi2.phiFNW2 F s)))%N with (lin3m3_child.usedW F s k).
  rewrite lin3s4_traing.usedW_eq.
  destruct (N.leb k s && N.leb (usedFN F s k) G && N.leb (G - usedFN F s k) 8)%bool eqn:Eb; [|discriminate].
  apply andb_prop in Eb as [Eb _]. apply andb_prop in Eb as [Hk Hu]. apply N.leb_le in Hk. apply N.leb_le in Hu.
  rewrite lin3e1b_fastphi2.phiFNW2_eq.
  destruct (mcontact (enc (fst (phiFN F (s - k)))) (snd (phiFN F (s - k))) (N.to_nat (G - usedFN F s k)))
    as [[[Y T'] c]|] eqn:EM; [|discriminate].
  destruct (N.leb_spec (N.of_nat c) H) as [Hc|]; [|discriminate].
  destruct (canonP F (s - k) (snd dh) Y T') as [[[[F3 s3] PS3] cr3]|] eqn:EC; [|discriminate].
  intro HS. injection HS as <- <- <- <- <- <-.
  destruct (canonP_spec _ _ _ _ _ _ _ _ _ EC) as (HF3 & Hs3 & EY & ET & EP).
  split; [exact HF3|]. split; [exact Hs3|]. split; [exact EP|].
  cbn [den]. change ([S1]^^(N.to_nat 6)) with mk6.
  destruct (phi_jump_N F s k G l0 n (mk6 *> [S0]^^(N.to_nat H) *> den R' 0inf) HF Hs Hk Hu) as (t1 & _ & R1).
  eapply evstep_trans; [apply (without_counter _ _ _ _ R1)|].
  replace (N.to_nat H) with (c + N.to_nat (H - N.of_nat c)) by lia. rewrite <- app_lpow_add.
  pose proof (mcontact_sound _ _ _ Y T' c l0 (3 * N.to_nat k + n) ([S0]^^(N.to_nat (H - N.of_nat c)) *> den R' 0inf) EM)
    as R2. apply progress_evstep in R2.
  eapply evstep_trans; [exact R2|].
  rewrite pushn_den, <- EY, <- ET.
  replace (3 + (3 * N.to_nat k + n))%nat with (N.to_nat (3 * k + 3) + n)%nat by lia.
  apply evstep_refl.
Qed.

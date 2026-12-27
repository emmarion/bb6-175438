From L3 Require Import b2_to_r6_sym c0_to_c0_closure c2_to_c9_glue d31_to_e16_pi d40_to_r20_jumpc e17_to_e19_step e28_to_e272_landing.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3k_phi lin3b1_jump lin3s7_blk lin3e0_fastphi lin3e15_psi lin3e19_can lin3e19_cert.
Import lin3t_round lin3k_phi lin3b1_jump lin3c2_coll lin3m3_child lin3r13_psi lin3s7_blk lin3s7_cells lin3r20_jumpc lin3e0_fastphi lin3e15_psi
 lin3e19_land lin3e19_can lin3e19_cert lin3e28_head lin3e31_child.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Local Open Scope N_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition wsplit (w : list ps) : option (ps * list ps) :=
  match rev w with
  | pD :: pA :: r => match rev r with x :: v' => Some (x, v') | [] => None end
  | _ => None
  end.
Lemma wsplit_ok w x v' : wsplit w = Some (x, v') -> w = (x :: v') ++ [pA; pD].
Proof.
  unfold wsplit. destruct (rev w) as [|a [|b r]] eqn:E; try discriminate; [destruct a; discriminate|].
  destruct a; try discriminate. destruct b; try discriminate.
  destruct (rev r) as [|y u] eqn:E2; [discriminate|]. intro H. injection H as -> ->.
  rewrite <- (rev_involutive w), E. cbn [rev]. rewrite E2, <- app_assoc. reflexivity.
Qed.
Definition certF2B (P : nat) (Yg : N) (kr k0 j : nat) (h1 r1 : N) (k2 : nat) : bool :=
  let n := S P in
  match wsplit (lowW (Yg + 4) n) with
  | Some (x, v') =>
    match rndK kr (Rof x v'), rndK k2 (blkN n r1 ++ [pDp]) with
    | Some (W0, ur), Some (W1, u) =>
      let h0 := N.of_nat (phi_ x) in
      let G1 := 6 * LpN (n - 2) - N.of_nat u in
      let eb := Tv W1 + hvO (S n) h1 + 2 - G1 in
      (Nat.leb 2 P && ((Yg + 4) mod 4 =? 0) && (Yg + 4 <? p4 (S n)) && okb ((x :: v') ++ [pA; pDp]) &&
       nfb W0 && okb W0 && Nat.eqb (length W0) n && (N.of_nat ur + 3 <=? 6 * LpN P) &&
       Nat.leb 1 k0 && Nat.leb k0 j && Nat.leb (2 * k0 + j + 2) n && (8 * N.of_nat n + 7 <=? p4 k0) &&
       ((h1 =? 0) || (h1 =? 1)) && (1 <=? r1) && (r1 <? LpN n) &&
       Z.eqb (Ev (blkN n r1) + Z.of_N (hvO n h1) + Z.of_N (6 * LpN P - N.of_nat ur))
             (Z.of_N (Tv W0) + Z.of_N (hvO n h0) + 2) &&
       nfb W1 && okb W1 && Nat.eqb (length W1) (S n) && (N.of_nat u + 3 <=? 6 * LpN (n - 2)) &&
       (G1 <=? Tv W1 + hvO (S n) h1 + 2) && (eb mod 4 =? 0) && (p4 (n - 1) <=? eb) && (eb <? 2 * p4 (S (S n))) &&
       okb (lowW eb j) && (Tv (lowW eb j) + 4 * N.of_nat n + 15 <=? p4 (S j)))%bool
    | _, _ => false
    end
  | None => false
  end.
Definition ebF (P : nat) (h1 r1 : N) (k2 : nat) : N :=
  match rndK k2 (blkN (S P) r1 ++ [pDp]) with
  | Some (W1, u) => Tv W1 + hvO (S (S P)) h1 + 2 - (6 * LpN (S P - 2) - N.of_nat u)
  | None => 0
  end.
Theorem certF2_ok P rho gbc Yg kr k0 j h1 r1 k2 c Yd : certF2B P Yg kr k0 j h1 r1 k2 = true ->
  rho <= LpN (S P) - 1 -> 3 <= gbc ->
  (Z.of_N Yg = psi (FE (S P) tE) rho - Z.of_N gbc + (4 * Z.of_nat (S P) + 8) + 2)%Z ->
  dsweep (VplN (S P)) tE = Some (Yd, tE, c) ->
  rts_eqb Yd (enc (lin3e1b_fastphi2.phiONW2 P (2 * lin3e0_fastphi.LpF P - 2))) = true ->
  exists ct sf inc hf wf, childChk P rho gbc ct = Some ((2 * P + 3)%nat, sf, 4%nat, inc, c) /\
    OSt (2 * P + 3) hf wf sf /\ VZ (2 * P + 3) hf wf = VoutZ P (ebF P h1 r1 k2).
Proof.
  unfold certF2B, ebF. cbv zeta. intros H Hr Hg EY Ed EYd.
  destruct (wsplit (lowW (Yg + 4) (S P))) as [[x v']|] eqn:EW; [|discriminate].
  destruct (rndK kr (Rof x v')) as [[W0 ur]|] eqn:ER0; [|discriminate].
  destruct (rndK k2 (blkN (S P) r1 ++ [pDp])) as [[W1 u]|] eqn:ER1; [|discriminate].
  repeat (apply andb_prop in H as [H ?]).
  repeat match goal with
  | H : Nat.leb _ _ = true |- _ => apply Nat.leb_le in H
  | H : Nat.eqb _ _ = true |- _ => apply Nat.eqb_eq in H
  | H : N.leb _ _ = true |- _ => apply N.leb_le in H
  | H : N.ltb _ _ = true |- _ => apply N.ltb_lt in H
  | H : N.eqb _ _ = true |- _ => apply N.eqb_eq in H
  | H : Z.eqb _ _ = true |- _ => apply Z.eqb_eq in H
  | H : okb _ = true |- _ => apply okb_ok in H
  | H : nfb _ = true |- _ => apply nfb_NF in H
  end.
  pose proof (wsplit_ok _ _ _ EW) as Ew.
  assert (HNw : NF ((x :: v') ++ [pA; pD])) by (rewrite <- Ew; apply NF_lowW).
  assert (Hn : NF (x :: v')) by (apply NF_app in HNw; exact (proj1 HNw)).
  assert (Hlw : length ((x :: v') ++ [pA; pD]) = S P) by (rewrite <- Ew; apply lowW_length).
  assert (Hl : length ((x :: v') ++ [pA; pDp]) = S P) by (rewrite length_app in Hlw |- *; exact Hlw).
  assert (HTv : Tv ((x :: v') ++ [pA; pDp]) = Yg + 4).
  { replace ((x :: v') ++ [pA; pDp]) with (((x :: v') ++ [pA]) ++ [pDp]) by (rewrite <- app_assoc; reflexivity).
    rewrite (Tv_last0 _ pDp eq_refl), <- app_assoc. cbn [app]. change (x :: v' ++ [pA; pD]) with ((x :: v') ++ [pA; pD]).
    rewrite <- Ew.
    destruct (dec_val (S P) (Yg + 4) ltac:(assumption) ltac:(clear - H H18 H23 H6;lia)) as [_ E].
    unfold hOf in E. rewrite N.div_small in E by assumption. unfold hvO in E. clear - E H H18 H4 H6;lia. }
  assert (Hnf : nfrz ((x :: v') ++ [pA; pDp]) = 1).
  { replace ((x :: v') ++ [pA; pDp]) with (((x :: v') ++ [pA]) ++ [pDp]) by (rewrite <- app_assoc; reflexivity).
    apply nfrz_Dp. apply NF_app. split; [exact Hn | repeat constructor]. }
  assert (HE : ESt (S P) ((x :: v') ++ [pA; pDp]) (valW ((x :: v') ++ [pA; pDp]))).
  { unfold ESt. split; [assumption|]. split.
    - replace ((x :: v') ++ [pA; pDp]) with (((x :: v') ++ [pA]) ++ [pDp]) by (rewrite <- app_assoc; reflexivity).
      apply fzl_Dp. apply NF_app. split; [exact Hn | repeat constructor].
    - split; [exact Hl|]. split; [(clear - H;lia) | reflexivity]. }
  destruct (ESt_facts _ _ _ HE) as (_ & _ & Hpsi). rewrite HTv, Hnf in Hpsi.
  assert (Hh1 : h1 = 0 \/ h1 = 1).
  { match goal with H : (_ || _)%bool = true |- _ => apply orb_prop in H as [H|H]; apply N.eqb_eq in H; auto end. }
  apply (cert_F2 P rho gbc c Yd x v' kr ur W0 k0 j h1 r1 k2 W1 u
           (Tv W1 + hvO (S (S P)) h1 + 2 - (6 * LpN (S P - 2) - N.of_nat u))); try assumption; try (clear - EY H H11 H12 H18 H4 H5 H6 Hg Hpsi;lia).
Qed.
Theorem certF2_dec P rho gbc Yg kr k0 j h1 r1 k2 : debB P = true -> certF2B P Yg kr k0 j h1 r1 k2 = true ->
  rho <= LpN (S P) - 1 -> 3 <= gbc ->
  (Z.of_N Yg = psi (FE (S P) tE) rho - Z.of_N gbc + (4 * Z.of_nat (S P) + 8) + 2)%Z ->
  exists ct sf inc hf wf, childChk P rho gbc ct = Some ((2 * P + 3)%nat, sf, 4%nat, inc, debc P) /\
    OSt (2 * P + 3) hf wf sf /\ VZ (2 * P + 3) hf wf = VoutZ P (ebF P h1 r1 k2).
Proof.
  intros Hd H Hr Hg EY. destruct (debB_spec P Hd) as (Yd & Ed & EYd).
  exact (certF2_ok P rho gbc Yg kr k0 j h1 r1 k2 _ Yd H Hr Hg EY Ed EYd).
Qed.

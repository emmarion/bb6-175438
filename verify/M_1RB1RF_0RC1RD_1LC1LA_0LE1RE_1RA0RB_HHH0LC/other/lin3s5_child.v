From BusyCoq Require BB62 Helper.
From L3 Require lin3c9_glue lin3d23_casc lin3e0_fastphi lin3e1b_fastphi2 lin3m2_ahalf lin3m2_rcfg lin3m3_ovf lin3s_frame.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c2_coll lin3c2_phi lin3c3_marker lin3d25_comp lin3d25_window lin3d27_death lin3d31_child lin3b2_rle lin3b2_sim lin3b2_fast lin3e0_sim7 lin3m3_child.
From Coq Require Import List Arith Lia ZArith NArith Bool.
Import ListNotations.
Notation phiOW := lin3e1b_fastphi2.phiONW2.
Lemma phiONW2_eq P s : phiOW P s = phiON P s.
Proof.
  pose proof (lin3e1b_fastphi2.phiFNW2_eq (FO P tE) s) as E.
  cbn [lin3e1b_fastphi2.phiFNW2 phiFN] in E. injection E as E. exact E.
Qed.
Fixpoint cellsD (D : list nat) : nat := match D with [] => 0 | d :: D' => d + 3 + cellsD D' end.
Lemma cellsD_eq D : cellsD D = cellsP (D, tE).
Proof.
  unfold cellsP. cbn [tlen tc length fst]. rewrite Nat.add_0_r.
  induction D as [|d D IH]; [reflexivity|]. cbn [cellsD enc]. rewrite rl_app, <- IH.
  destruct d as [|d]; cbn [dt]; [reflexivity|]. rewrite rl_app, rl_rep. cbn [rl rtl]. lia.
Qed.
Definition usedD (c0 : nat) (k : N) (D : list nat) : N := (3 * k + N.of_nat (cellsD D) - N.of_nat c0)%N.
Lemma usedD_eq P s k : usedD (cellsD (phiOW P s)) k (phiOW P (s - k)) = usedFN (FO P tE) s k.
Proof. unfold usedD, usedFN, cellsFN. rewrite !cellsD_eq. unfold cellsP. cbn [phiFN fst snd]. rewrite !phiONW2_eq. reflexivity. Qed.
Fixpoint kdown (fuel : nat) (P : nat) (s G : N) (c0 : nat) (k : N) : option (N * list nat) :=
  match fuel with
  | O => None
  | S f =>
    let D := phiOW P (s - k) in
    let u := usedD c0 k D in
    if (u <=? G)%N then Some (k, D)
    else if (k =? 0)%N then None else kdown f P s G c0 (k - ((u - G) / 3 + 1))
  end.
Lemma kdown_spec fuel P s G c0 : forall k k' D, kdown fuel P s G c0 k = Some (k', D) -> D = phiOW P (s - k').
Proof.
  induction fuel as [|f IH]; intros k k' D H; cbn [kdown] in H; [discriminate|].
  destruct (usedD c0 k (phiOW P (s - k)) <=? G)%N.
  - injection H as <- <-. reflexivity.
  - destruct (k =? 0)%N; [discriminate|]. exact (IH _ _ _ H).
Qed.
Fixpoint kup (fuel : nat) (P : nat) (s G : N) (c0 : nat) (k : N) (D : list nat) : N * list nat :=
  match fuel with
  | O => (k, D)
  | S f =>
    if (s <=? k)%N then (k, D) else
    let D' := phiOW P (s - (k + 1)) in
    if (usedD c0 (k + 1) D' <=? G)%N then kup f P s G c0 (k + 1) D' else (k, D)
  end.
Lemma kup_spec fuel P s G c0 : forall k D, D = phiOW P (s - k) ->
  forall k' D', kup fuel P s G c0 k D = (k', D') -> D' = phiOW P (s - k').
Proof.
  induction fuel as [|f IH]; intros k D HD k' D' H; cbn [kup] in H.
  - injection H as <- <-. exact HD.
  - destruct (s <=? k)%N; [injection H as <- <-; exact HD|].
    destruct (usedD c0 (k + 1) (phiOW P (s - (k + 1))) <=? G)%N.
    + exact (IH _ _ eq_refl _ _ H).
    + injection H as <- <-. exact HD.
Qed.
Fixpoint rt2dgA (X : list rt) (k : nat) (acc : list nat) : option (list nat) :=
  match X with
  | [] => if Nat.eqb k O then Some (List.rev_append acc []) else None
  | Tp :: X' => rt2dgA X' (S k) acc
  | T1 :: X' => rt2dgA X' O (S k :: acc)
  | T0 :: X' => if Nat.eqb k O then rt2dgA X' O (O :: acc) else None
  end.
Definition isCanonO2 (X : list rt) (T : tailT) : option (nat * N * list nat) :=
  match rt2dgA X 0 [] with
  | Some Dl =>
    match decodeW Dl T with
    | Some (FO P0 Tq, s0) =>
      if (tail_eqb Tq T && (s0 <=? 2 * LpN P0)%N)%bool then
        let D := phiOW P0 s0 in if rts_eqb X (enc D) then Some (P0, s0, D) else None
      else None
    | _ => None
    end
  | None => None
  end.
Lemma isCanonO2_spec X T P0 s0 D : isCanonO2 X T = Some (P0, s0, D) -> D = phiOW P0 s0.
Proof.
  unfold isCanonO2. destruct (rt2dgA X 0 []) as [Dl|]; [|discriminate].
  destruct (decodeW Dl T) as [[[a b|a b|a|a] c]|]; try discriminate.
  destruct (_ && _)%bool; [|discriminate]. destruct (rts_eqb _ _); [|discriminate].
  intro H. injection H as <- <- <-. reflexivity.
Qed.
Fixpoint canonStride (w fuel : nat) (X : list rt) (T : tailT) (k : nat) : option (nat * nat * N) :=
  match isCanonO2 X T with
  | Some (P0, s0, _) => Some (k, P0, s0)
  | None =>
    match fuel with
    | O => None
    | S f => match iterC w X T with
             | Some (Y, T', _) => canonStride w f Y T' (k + w)
             | None => None
             end
    end
  end.
Definition canonHint (w fc : nat) (X : list rt) (T : tailT) : option (nat * nat * N * list nat) :=
  match isCanonO2 X T with
  | Some (P2, s2, Dd) => Some (0%nat, P2, s2, Dd)
  | None =>
    match canonStride w fc X T 0 with
    | Some (k, P2, s2) => Some (k, P2, s2, phiOW P2 s2)
    | None => None
    end
  end.
Lemma canonHint_spec w fc X T k P2 s2 D2 : canonHint w fc X T = Some (k, P2, s2, D2) -> D2 = phiOW P2 s2.
Proof.
  unfold canonHint. destruct (isCanonO2 X T) as [[[a b] D]|] eqn:E.
  - intro H. injection H as <- <- <- <-. exact (isCanonO2_spec _ _ _ _ _ E).
  - destruct (canonStride w fc X T 0) as [[[a b] c]|]; [|discriminate].
    intro H. injection H as <- <- <- <-. reflexivity.
Qed.
Definition jumpHint (fu : nat) (P : nat) (s G : N) (c0 : nat) : option (N * list nat) :=
  match kdown fu P s G c0 (N.min s ((G + N.of_nat c0) / 3)) with
  | Some (k0, D0) => Some (kup fu P s G c0 k0 D0)
  | None => None
  end.
Lemma jumpHint_spec fu P s G c0 k D : jumpHint fu P s G c0 = Some (k, D) -> D = phiOW P (s - k).
Proof.
  unfold jumpHint. destruct (kdown fu P s G c0 _) as [[k0 D0]|] eqn:E; [|discriminate].
  intro H. injection H as H. exact (kup_spec fu P s G c0 k0 D0 (kdown_spec _ _ _ _ _ _ _ _ E) k D H).
Qed.
Definition guessJ (P : nat) (s G : N) (c0 : nat) (dh : Z) : option (N * list nat) :=
  let k := Z.to_N ((Z.of_N G - 2 - dh) / 3) in
  if (k <=? s)%N then
    let D := phiOW P (s - k) in
    if (usedD c0 k D + 2 =? G)%N then Some (k, D) else None
  else None.
Definition jumpHint2 (fu : nat) (P : nat) (s G : N) (c0 : nat) (dh : Z) : option (N * list nat) :=
  match guessJ P s G c0 dh with
  | Some x => Some x
  | None => jumpHint fu P s G c0
  end.
Lemma jumpHint2_spec fu P s G c0 dh k D : jumpHint2 fu P s G c0 dh = Some (k, D) -> D = phiOW P (s - k).
Proof.
  unfold jumpHint2, guessJ.
  destruct (Z.to_N ((Z.of_N G - 2 - dh) / 3) <=? s)%N; [|apply jumpHint_spec].
  destruct (usedD c0 (Z.to_N ((Z.of_N G - 2 - dh) / 3)) (phiOW P (s - Z.to_N ((Z.of_N G - 2 - dh) / 3))) + 2 =? G)%N;
    [|apply jumpHint_spec].
  intro H. injection H as <- <-. reflexivity.
Qed.
Definition stepOK (P : nat) (s G : N) (c0 : nat) (k1 : N) (Dk : list nat) (gc : nat) : bool :=
  ((k1 <=? s) && (s <=? 2 * LpN P) && (usedD c0 k1 Dk + N.of_nat gc =? G))%N.
Fixpoint chainR (fu fc : nat) (P : nat) (s G : N) (Ds : list nat) (dh : Z) (Hs : list N) {struct Hs}
  : option (list step * step * (nat * N * nat)) :=
  let c0 := cellsD Ds in
  match jumpHint2 fu P s G c0 dh with
  | None => None
  | Some (k1, Dk) =>
    let gc := N.to_nat (G - usedD c0 k1 Dk) in
    if stepOK P s G c0 k1 Dk gc then
    match Hs with
    | H :: Hs' =>
      let X := enc Dk ++ dgt gc ++ [T0] in
      match canonHint 16 fc X tE with
      | Some (k2, P2, s2, D2) =>
        match iterC k2 X tE with
        | Some (Y, tE, u) =>
          if (rts_eqb Y (enc D2) && (N.of_nat u <=? H)%N && (s2 <=? 2 * LpN P2)%N)%bool then
            match chainR fu fc P2 s2 (H - N.of_nat u) D2 (Z.of_nat (cellsD Dk) - Z.of_nat c0)%Z Hs' with
            | Some (cs, fin, r) => Some ((k1, gc, k2, P2, s2) :: cs, fin, r)
            | None => None
            end
          else None
        | _ => None
        end
      | None => None
      end
    | [] =>
      let X := enc Dk ++ dgt gc ++ [T0; T1; T0] in
      match canonHint 1 fc X t1 with
      | Some (kf, Pf, sf, Df) =>
        match iterC kf X t1 with
        | Some (Y, t1, u) => if rts_eqb Y (enc Df) then Some ([], (k1, gc, kf, Pf, sf), (Pf, sf, u)) else None
        | _ => None
        end
      | None => None
      end
    end
    else None
  end.
Lemma stepOK_b P s G k1 gc :
  stepOK P s G (cellsD (phiOW P s)) k1 (phiOW P (s - k1)) gc = true ->
  ((k1 <=? s) && (s <=? 2 * LpN P) && (usedFN (FO P tE) s k1 + N.of_nat gc =? G))%N = true.
Proof. unfold stepOK. rewrite usedD_eq. exact (fun h => h). Qed.
Theorem chainR_sound fu fc Hs : forall P s G dh cs fin r,
  chainR fu fc P s G (phiOW P s) dh Hs = Some (cs, fin, r) -> chainb P s G Hs cs fin = Some r.
Proof.
  induction Hs as [|H Hs IH]; intros P s G dh cs fin r Hc; cbn [chainR] in Hc;
    (destruct (jumpHint2 fu P s G (cellsD (phiOW P s)) dh) as [[k1 Dk]|] eqn:EJ; [|discriminate]);
    pose proof (jumpHint2_spec _ _ _ _ _ _ _ _ EJ) as EDk; subst Dk;
    (destruct (stepOK P s G (cellsD (phiOW P s)) k1 (phiOW P (s - k1))
                 (N.to_nat (G - usedD (cellsD (phiOW P s)) k1 (phiOW P (s - k1))))) eqn:EOK; [|discriminate]);
    apply stepOK_b in EOK;
    set (gc := N.to_nat (G - usedD (cellsD (phiOW P s)) k1 (phiOW P (s - k1)))) in *.
  - destruct (canonHint 1 fc (enc (phiOW P (s - k1)) ++ dgt gc ++ [T0; T1; T0]) t1) as [[[[kf Pf] sf] Df]|] eqn:EH;
      [|discriminate].
    pose proof (canonHint_spec _ _ _ _ _ _ _ _ EH) as EDf. subst Df.
    destruct (iterC kf (enc (phiOW P (s - k1)) ++ dgt gc ++ [T0; T1; T0]) t1) as [[[Y [| | | |]] u]|] eqn:EI;
      try discriminate.
    destruct (rts_eqb Y (enc (phiOW Pf sf))) eqn:EY; [|discriminate].
    injection Hc as <- <- <-.
    cbn [chainb]. unfold finalb. rewrite EOK. rewrite <- phiONW2_eq, EI, <- phiONW2_eq, EY. reflexivity.
  - destruct (canonHint 16 fc (enc (phiOW P (s - k1)) ++ dgt gc ++ [T0]) tE) as [[[[k2 P2] s2] D2]|] eqn:EH;
      [|discriminate].
    pose proof (canonHint_spec _ _ _ _ _ _ _ _ EH) as ED2. subst D2.
    destruct (iterC k2 (enc (phiOW P (s - k1)) ++ dgt gc ++ [T0]) tE) as [[[Y [| | | |]] u]|] eqn:EI;
      try discriminate.
    destruct (rts_eqb Y (enc (phiOW P2 s2)) && (N.of_nat u <=? H)%N && (s2 <=? 2 * LpN P2)%N)%bool eqn:EY;
      [|discriminate].
    destruct (chainR fu fc P2 s2 (H - N.of_nat u) (phiOW P2 s2) _ Hs) as [[[cs' fin'] r']|] eqn:ER; [|discriminate].
    injection Hc as <- <- <-.
    cbn [chainb]. unfold stepb. rewrite EOK. rewrite <- phiONW2_eq, EI, <- phiONW2_eq, EY.
    exact (IH _ _ _ _ _ _ _ ER).
Qed.
Lemma lin3s5_rts_refl X : rts_eqb X X = true.
Proof. induction X as [|[] X IH]; cbn [rts_eqb rt_eqb andb]; try reflexivity; exact IH. Qed.
Definition childChkHead (P : nat) (rho gbc : N) (hd : N * nat * nat * nat * N) : option (N * nat) :=
  let '(k1, gc, kr, P0, s0) := hd in
  if (Nat.leb 2 P && (k1 <=? rho)%N && (rho <=? LpN (S P) - 1)%N && Nat.leb gc 3 &&
      (usedFN (FE (S P) tE) rho k1 + N.of_nat gc =? gbc)%N)%bool then
  match dsweep (VplN (S P)) tE with
  | Some (Yd, tE, c) =>
    if rts_eqb Yd (enc (lin3e1b_fastphi2.phiONW2 P (2 * lin3e0_fastphi.LpF P - 2))) then
    match enc (phiEN (S P) (rho - k1)) with
    | Tp :: T1 :: W =>
      match lin3s_frame.psweep [3] W with
      | Some (2 :: s :: K) =>
        if forallb (Nat.leb 2) (s :: K) then
        match iterC kr (lin3d23_casc.wfold (lin3c9_glue.c7toks (keyE gc) s ++ K) [Tp]) tE with
        | Some (Y, tE, ur) =>
          if (rts_eqb Y (enc (phiON P0 s0)) && (N.of_nat ur <=? 6 * LpN P)%N)%bool then
            Some ((6 * LpN P - N.of_nat ur)%N, c)
          else None
        | _ => None
        end
        else None
      | _ => None
      end
    | _ => None
    end
    else None
  | _ => None
  end
  else None.
Lemma childChk_split P rho gbc k1 gc kr P0 s0 cs fin r :
  match childChkHead P rho gbc (k1, gc, kr, P0, s0) with
  | Some (G0, c) =>
    match chainb P0 s0 G0 (gapsN (P - 1) ++ [6%N]) cs fin with
    | Some (P', s', uf) => Some (P', s', uf, incOf cs fin kr k1, c)
    | None => None
    end
  | None => None
  end = Some r ->
  childChk P rho gbc (k1, gc, kr, P0, s0, cs, fin) = Some r.
Proof.
  unfold childChkHead, childChk.
  destruct (Nat.leb 2 P && (k1 <=? rho)%N && (rho <=? LpN (S P) - 1)%N && Nat.leb gc 3 &&
            (usedFN (FE (S P) tE) rho k1 + N.of_nat gc =? gbc)%N)%bool; [|discriminate].
  destruct (dsweep (VplN (S P)) tE) as [[[Yd [| | | |]] c]|]; try discriminate.
  destruct (rts_eqb Yd _); [|discriminate].
  destruct (enc (phiEN (S P) (rho - k1))) as [|[] [|[] W]]; try discriminate.
  destruct (lin3s_frame.psweep [3] W) as [[|[|[|[|]]] [|s K]]|]; try discriminate.
  destruct (forallb (Nat.leb 2) (s :: K)); [|discriminate].
  destruct (iterC kr _ tE) as [[[Y [| | | |]] ur]|]; try discriminate.
  destruct (rts_eqb Y (enc (phiON P0 s0)) && (N.of_nat ur <=? 6 * LpN P)%N)%bool; [|discriminate].
  exact (fun h => h).
Qed.
Definition genHead (fs : nat) (P : nat) (rho gbc : N) : option (N * nat * nat * nat * N) :=
  let F := FE (S P) tE in
  let k1 := jumpKW F rho gbc in
  let gcN := (gbc - usedW F rho k1)%N in
  if (gcN <=? 3)%N then
  let gc := N.to_nat gcN in
  match enc (phiEN (S P) (rho - k1)) with
  | Tp :: T1 :: W =>
    match lin3s_frame.psweep [3] W with
    | Some (2 :: s :: K) =>
      match canonStride 16 fs (lin3d23_casc.wfold (lin3c9_glue.c7toks (keyE gc) s ++ K) [Tp]) tE 0 with
      | Some (kr, P0, s0) => Some (k1, gc, kr, P0, s0)
      | None => None
      end
    | _ => None
    end
  | _ => None
  end
  else None.
Definition childRun2 (fs fu fc : nat) (P : nat) (rho gbc : N) : option (nat * N * nat * N * nat) :=
  match genHead fs P rho gbc with
  | Some (k1, gc, kr, P0, s0) =>
    match childChkHead P rho gbc (k1, gc, kr, P0, s0) with
    | Some (G0, c) =>
      match chainR fu fc P0 s0 G0 (phiOW P0 s0) (-2)%Z (gapsN (P - 1) ++ [6%N]) with
      | Some (cs, fin, (P', s', uf)) => Some (P', s', uf, incOf cs fin kr k1, c)
      | None => None
      end
    | None => None
    end
  | None => None
  end.
Lemma childRun2_spec fs fu fc P rho gbc r :
  childRun2 fs fu fc P rho gbc = Some r -> exists ct, childChk P rho gbc ct = Some r.
Proof.
  unfold childRun2.
  destruct (genHead fs P rho gbc) as [[[[[k1 gc] kr] P0] s0]|]; [|discriminate].
  destruct (childChkHead P rho gbc (k1, gc, kr, P0, s0)) as [[G0 c]|] eqn:EH; [|discriminate].
  destruct (chainR fu fc P0 s0 G0 (phiOW P0 s0) (-2)%Z (gapsN (P - 1) ++ [6%N])) as [[[cs fin] [[P' s'] uf]]|] eqn:EC;
    [|discriminate].
  intro H. exists (k1, gc, kr, P0, s0, cs, fin). apply childChk_split. rewrite EH.
  rewrite (chainR_sound _ _ _ _ _ _ _ _ _ _ EC). exact H.
Qed.
Definition try_child2F (fs fu fc : nat) (c : rcfg) : option (rcfg * N) :=
  match c with
  | (C, LL, S1, RR) =>
    match left_split LL with
    | Some (n, L0) =>
      match parse7 RR with
      | Some (Dg, T) =>
        match decodeW Dg T with
        | Some (FE Pb T', rho) =>
          if (tail_eqb T tE && tail_eqb T' tE && list_nat_eqb Dg (lin3e1b_fastphi2.phiENW2 Pb rho) &&
              Nat.leb 3 Pb)%bool then
          match strip (rle_cells (S0 :: flat (enc Dg) ++ tc T)) RR with
          | Some ((S0, gbc) :: R1) =>
            match strip (rle_cells (lin3m3_ovf.WOvN Pb)) R1 with
            | Some ((S0, Gr) :: Rt) =>
              match childRun2 fs fu fc (Pb - 1) rho gbc with
              | Some (P', s', uf, inc, cE) =>
                let U := (UoN (Pb - 1) + lin3m2_rcfg.KdF (Pb - 1) + Z.of_nat uf)%Z in
                if (Z.leb 0 U && Z.leb (Z.of_nat cE + U) (Z.of_N Gr))%bool then
                  Some (lm_out L0 (inc + n) (enc (phiON P' s')) t1
                          (pushn S0 (Z.to_N (Z.of_N Gr - Z.of_nat cE - U)) Rt), 0%N)
                else None
              | None => None
              end
            | _ => None
            end
          | _ => None
          end
          else None
        | _ => None
        end
      | None => None
      end
    | None => None
    end
  | _ => None
  end.
Theorem try_child2F_sound fs fu fc c c' k : try_child2F fs fu fc c = Some (c', k) -> LB (denote c) (denote c') k.
Proof.
  destruct c as [[[q0 LL] s] RR]. destruct q0, s; cbn [try_child2F]; try discriminate.
  destruct (left_split LL) as [[n L0]|] eqn:E1; [|discriminate].
  destruct (parse7 RR) as [[Dg T]|]; [|discriminate].
  destruct (decodeW Dg T) as [[[Pb T'|Pb T'|Pb|Pb] rho]|]; try discriminate.
  destruct (tail_eqb T tE && tail_eqb T' tE && list_nat_eqb Dg (lin3e1b_fastphi2.phiENW2 Pb rho) &&
            Nat.leb 3 Pb)%bool eqn:Eb; [|discriminate].
  apply andb_prop in Eb as [Eb HPb]. apply andb_prop in Eb as [Eb ED]. apply andb_prop in Eb as [ET _].
  apply tail_eqb_eq in ET. subst T. apply list_nat_eqb_eq in ED. apply Nat.leb_le in HPb.
  destruct (strip (rle_cells (S0 :: flat (enc Dg) ++ tc tE)) RR) as [[|[[] gbc] R1]|] eqn:E4; try discriminate.
  destruct (strip (rle_cells (lin3m3_ovf.WOvN Pb)) R1) as [[|[[] Gr] Rt]|] eqn:E5; try discriminate.
  destruct (childRun2 fs fu fc (Pb - 1) rho gbc) as [[[[[P' s'] uf] inc] cE]|] eqn:EC; [|discriminate].
  destruct (Z.leb 0 (UoN (Pb - 1) + lin3m2_rcfg.KdF (Pb - 1) + Z.of_nat uf) &&
            Z.leb (Z.of_nat cE + (UoN (Pb - 1) + lin3m2_rcfg.KdF (Pb - 1) + Z.of_nat uf)) (Z.of_N Gr))%bool eqn:EU;
    [|discriminate].
  apply andb_prop in EU as [HU0 HU]. apply Z.leb_le in HU0. apply Z.leb_le in HU.
  intro H. apply Some_pair_inj in H. destruct H as [<- <-].
  destruct (childRun2_spec _ _ _ _ _ _ _ EC) as [ct Hc].
  destruct (ex_intro (fun P => Pb = S P) (Pb - 1)%nat ltac:(lia)) as [P EP]. subst Pb.
  replace (S P - 1)%nat with P in * by lia.
  rewrite UoN_eq, lin3m2_rcfg.KdF_eq in HU, HU0.
  apply strip_spec in E5. subst R1.
  set (G2 := (N.to_nat Gr - cE)%nat).
  set (g := Z.to_nat (Z.of_N Gr - Z.of_nat cE - (Uout P + Kd P + Z.of_nat uf))).
  pose proof (childChk_run P rho gbc ct P' s' uf inc cE (den L0 0inf) [] (N.to_nat n) G2 g (den Rt 0inf) Hc
                ltac:(unfold G2; lia) ltac:(unfold g, G2; lia)) as R.
  cbn [ls] in R.
  assert (Hx : forall a b c2 k2, a = b -> LB b c2 k2 -> LB a c2 k2) by (intros a0 b0 c2 k2 ->; exact (fun h => h)).
  apply (Hx _ _ _ _ (lm_in LL RR n L0 (enc Dg) tE _ E1 E4)).
  rewrite lm_out_den, pushn_den.
  assert (EDg : Dg = phiEN (S P) rho).
  { rewrite ED. pose proof (lin3e1b_fastphi2.phiFNW2_eq (FE (S P) tE) rho) as E.
    cbn [lin3e1b_fastphi2.phiFNW2 phiFN] in E. injection E as E. unfold lin3e1b_fastphi2.phiENW2, phiEN. rewrite E. reflexivity. }
  rewrite <- EDg in R.
  cbn [den]. rewrite den_app, rle_cells_den, lin3m3_ovf.WOvN_eq. cbn [den].
  replace (N.to_nat Gr) with (cE + G2)%nat by (unfold G2; lia).
  replace (N.to_nat (Z.to_N (Z.of_N Gr - Z.of_nat cE - (UoN P + lin3m2_rcfg.KdF P + Z.of_nat uf)))) with g
    by (unfold g; rewrite UoN_eq, lin3m2_rcfg.KdF_eq; lia).
  assert (EW : forall X, lin3m2_ahalf.WOv (S P) *> X = D7 (Vpl (S P)) (tc tE *> X)).
  { intro X. unfold D7, lin3m2_ahalf.WOv, Vpl, WP. rewrite rs_flat, Str_app_assoc. reflexivity. }
  rewrite EW.
  replace (N.to_nat (inc + n)) with (N.to_nat inc + N.to_nat n)%nat by lia.
  apply progress_evstep in R. apply multistep_evstep_iff in R. destruct R as [t Ht].
  exists t. split; [lia|]. exact Ht.
Qed.
Definition fuS : nat := 4000.
Definition fuU : nat := 64.
Definition fuC : nat := 5000.
Definition try_child2 (c : rcfg) : option (rcfg * N) := try_child2F fuS fuU fuC c.
Theorem try_child2_sound c c' k : try_child2 c = Some (c', k) -> LB (denote c) (denote c') k.
Proof. exact (try_child2F_sound fuS fuU fuC c c' k). Qed.

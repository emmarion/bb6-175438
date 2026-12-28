(* 3 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List PArith NArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_d1_level2 b2_to_s3_walk e0_to_e0_fastphi r_to_t_count.
From L3 Require lin3z09_word.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e1b_fastphi2.
Import Individual62 lin3t_round lin3k_phi lin3b1_jump lin3e0_fastphi lin3z09_word List Arith Lia NArith PArith ListNotations.
Local Open Scope N_scope.
Definition blkW2 (P : nat) (rho : N) : list ps :=
  match rd P (ofn P) rho c1 with
  | Some r => match luR r with Some c0 => wdR r | _ => blkW P rho end
  | None => blkW P rho
  end.
Lemma blkW2_eq P rho : blkW2 P rho = blkW P rho.
Proof.
  unfold blkW2. destruct (rd P (ofn P) rho c1) as [r|] eqn:E; [|reflexivity].
  destruct (luR r) as [[]|] eqn:U; try reflexivity. rewrite blkW_eq. exact (proj1 (rd_E _ _ _ E U)).
Qed.
Definition phiENW2 (P : nat) (rho : N) : list nat := (2 :: dg (blkW2 P rho) ++ [0])%nat.
Definition phiONW2 (P : nat) (s : N) : list nat :=
  if s =? 0 then (2 :: 2 :: dg (blkW2 P (LpF P - 1)) ++ [0])%nat
  else if s <=? LpF P then (2 :: 1 :: dg (blkW2 P (s - 1)) ++ [0])%nat
  else (2 :: 0 :: dg (blkW2 P (s - LpF P - 1)) ++ [0])%nat.
Definition phiVENW2 (P : nat) (rho : N) : list nat * tailT := let w := blkW2 P rho in (vbody [] w, vtail w).
Definition phiVO_hwNW2 (P : nat) (s : N) : list nat * list ps :=
  if s =? 0 then ([2%nat], blkW2 P (LpF P - 1))
  else if s <=? LpF P then ([1%nat], blkW2 P (s - 1)) else ([0%nat], blkW2 P (s - LpF P - 1)).
Definition phiVONW2 (P : nat) (s : N) : list nat * tailT :=
  let h := phiVO_hwNW2 P s in (vbody (fst h) (snd h), vtail (snd h)).
Definition phiFNW2 (F : fam) (s : N) : list nat * tailT :=
  match F with
  | FE P T => (phiENW2 P s, T)
  | FO P T => (phiONW2 P s, T)
  | FVE P => phiVENW2 P s
  | FVO P => phiVONW2 P s
  end.
Theorem phiFNW2_eq F s : phiFNW2 F s = phiFN F s.
Proof.
  destruct F as [P T|P T|P|P]; cbn [phiFNW2 phiFN];
    unfold phiENW2, phiEN, phiONW2, phiON, phiVENW2, phiVEN, phiVONW2, phiVON, phiVO_hwNW2, phiVO_hwN;
    rewrite ?LpF_eq, ?blkW2_eq, ?blkW_fast; reflexivity.
Qed.
End lin3e1b_fastphi2.

Module lin3z09_blkw.
(* the words of the tape register over lin3z09_word (two passes per word, no copy of 3 rho + 1 and none of LpN P), each proven equal to the
   model's: blkY = blkN, cellY = its cells, dgE P s z = digits of the even family, phiOY = digits of the odd family, cellO = their cells. *)
(* the word of the odd family above the middle: s = LpN P + 1 + rho *)
Import Lia Individual62 lin3k_phi lin3b1_jump lin3s7_blk lin3z04_blk lin3z09_word List Arith NArith Bool ListNotations.
Local Open Scope N_scope.
Lemma rd_O P s r : 0 < s -> rd P (ofn P) (N.pred s) c2 = Some r -> luR r = Some c1 ->
  wdR r = blkN P (s - LpN P - 1) /\ ceR r = cellsW (blkN P (s - LpN P - 1)) /\ LpN P < s.
Proof.
  intros Hs H U. rewrite ofn_eq in H. destruct (rd_ok _ _ _ _ H) as (_ & L & W). rewrite U in L. cbn [lfOK crN] in L.
  pose proof (lft_rng (S P) (3 * N.pred s + crN c2)) as R. cbn [crN] in R, W, L. rewrite L, pow_L in R.
  destruct (W (s - LpN P - 1)) as [W1 W2]; [rewrite L, pow_L; lia|]. split; [exact W1|]. split; [exact W2|lia].
Qed.
Definition blkY := lin3e1b_fastphi2.blkW2.
Definition cellY (P : nat) (rho : N) : N :=
  match rd P (ofn P) rho c1 with Some r => match luR r with Some c0 => ceR r | _ => cellsW (blkN P rho) end | None => cellsW (blkN P rho) end.
Definition dgE (P : nat) (rho : N) (z : list nat) : list nat :=
  match rd P (ofn P) rho c1 with Some r => match luR r with Some c0 => dgR r z | _ => dg (blkN P rho) ++ z end | None => dg (blkN P rho) ++ z end.
Theorem blkY_eq P rho : blkY P rho = blkN P rho.
Proof. unfold blkY. rewrite lin3e1b_fastphi2.blkW2_eq. apply lin3e0_fastphi.blkW_eq. Qed.
Theorem cellY_eq P rho : cellY P rho = cellsW (blkN P rho).
Proof.
  unfold cellY. destruct (rd P (ofn P) rho c1) as [r|] eqn:E; [|reflexivity].
  destruct (luR r) as [[]|] eqn:U; try (reflexivity). apply (rd_E _ _ _ E U).
Qed.
Theorem dgE_eq P rho z : dgE P rho z = dg (blkN P rho) ++ z.
Proof.
  unfold dgE. destruct (rd P (ofn P) rho c1) as [r|] eqn:E; [|reflexivity].
  destruct (luR r) as [[]|] eqn:U; try (reflexivity). rewrite dgR_ok. destruct (rd_E _ _ _ E U) as [-> _]. reflexivity.
Qed.
Theorem blkY_W2 P rho : blkY P rho = lin3e1b_fastphi2.blkW2 P rho.
Proof. reflexivity. Qed.
(* the odd family: phiON of lin3b1_jump *)
Definition phiO0 (P : nat) (s : N) : list nat :=
  if s =? 0 then (2 :: 2 :: dg (blkN P (LpN P - 1)) ++ [0])%nat
  else if s <=? LpN P then (2 :: 1 :: dg (blkN P (s - 1)) ++ [0])%nat
  else (2 :: 0 :: dg (blkN P (s - LpN P - 1)) ++ [0])%nat.
Definition phiOs (P : nat) (s : N) : list nat :=
  if s =? 0 then (2 :: 2 :: dgE P (lin3e0_fastphi.LpF P - 1) [0])%nat
  else if s <=? lin3e0_fastphi.LpF P then (2 :: 1 :: dgE P (s - 1) [0])%nat
  else (2 :: 0 :: dgE P (s - lin3e0_fastphi.LpF P - 1) [0])%nat.
Lemma phiOs_eq P s : phiOs P s = phiO0 P s.
Proof. unfold phiOs, phiO0. rewrite !dgE_eq, !lin3e0_fastphi.LpF_eq. reflexivity. Qed.
Definition phiOY (P : nat) (s : N) : list nat :=
  if s =? 0 then phiOs P s else
  let NP := ofn P in let q := N.pred s in
  match rd P NP q c1 with
  | Some r =>
    match luR r with
    | Some c0 => (2 :: 1 :: dgR r [0])%nat
    | Some c1 => match rd P NP q c2 with
                 | Some r2 => match luR r2 with Some c1 => (2 :: 0 :: dgR r2 [0])%nat | _ => phiOs P s end
                 | None => phiOs P s
                 end
    | _ => phiOs P s
    end
  | None => phiOs P s
  end.
Theorem phiOY_ok P s : phiOY P s = phiO0 P s.
Proof.
  unfold phiOY. cbv zeta. destruct (N.eqb_spec s 0) as [|Hs]; [apply phiOs_eq|].
  destruct (rd P (ofn P) (N.pred s) c1) as [r|] eqn:E; [|apply phiOs_eq].
  destruct (luR r) as [[]|] eqn:U; try apply phiOs_eq.
  - destruct (rd_E _ _ _ E U) as (W & _ & R). rewrite dgR_ok, W. unfold phiO0. destruct (N.eqb_spec s 0); [lia|]. destruct (N.leb_spec s (LpN P)); [|lia].
    replace (N.pred s) with (s - 1) by lia. reflexivity.
  - destruct (rd P (ofn P) (N.pred s) c2) as [r2|] eqn:E2; [|apply phiOs_eq]. destruct (luR r2) as [[]|] eqn:U2; try apply phiOs_eq.
    destruct (rd_O P s r2 ltac:(lia) E2 U2) as (W & _ & R). rewrite dgR_ok, W. unfold phiO0. destruct (N.eqb_spec s 0); [lia|]. destruct (N.leb_spec s (LpN P)); [lia|]. reflexivity.
Qed.
Definition cellOs (P : nat) (s : N) : N :=
  if s =? 0 then 13 + 6 * N.of_nat P + cellY P (lin3e0_fastphi.LpF P - 1)
  else let L := lin3e0_fastphi.LpF P in
    if s <=? L then 12 + 6 * N.of_nat P + cellY P (s - 1) else 11 + 6 * N.of_nat P + cellY P (s - L - 1).
Definition cellO (P : nat) (s : N) : N :=
  if s =? 0 then cellOs P s else
  let NP := ofn P in let q := N.pred s in
  match rd P NP q c1 with
  | Some r =>
    match luR r with
    | Some c0 => 12 + 6 * NP + ceR r
    | Some c1 => match rd P NP q c2 with
                 | Some r2 => match luR r2 with Some c1 => 11 + 6 * NP + ceR r2 | _ => cellOs P s end
                 | None => cellOs P s
                 end
    | _ => cellOs P s
    end
  | None => cellOs P s
  end.
Theorem cellO_ok P s : cellO P s = cellOs P s.
Proof.
  unfold cellO. cbv zeta. destruct (N.eqb_spec s 0) as [|Hs]; [reflexivity|].
  destruct (rd P (ofn P) (N.pred s) c1) as [r|] eqn:E; [|reflexivity]. destruct (luR r) as [[]|] eqn:U; try reflexivity.
  - destruct (rd_E _ _ _ E U) as (_ & W & R). rewrite W, ofn_eq. unfold cellOs. destruct (N.eqb_spec s 0); [lia|]. cbv zeta. rewrite lin3e0_fastphi.LpF_eq.
    destruct (N.leb_spec s (LpN P)); [|lia]. rewrite cellY_eq. replace (N.pred s) with (s - 1) by lia. reflexivity.
  - destruct (rd P (ofn P) (N.pred s) c2) as [r2|] eqn:E2; [|reflexivity]. destruct (luR r2) as [[]|] eqn:U2; try reflexivity.
    destruct (rd_O P s r2 ltac:(lia) E2 U2) as (_ & W & R). rewrite W, ofn_eq. unfold cellOs. destruct (N.eqb_spec s 0); [lia|]. cbv zeta. rewrite lin3e0_fastphi.LpF_eq.
    destruct (N.leb_spec s (LpN P)); [lia|]. rewrite cellY_eq. reflexivity.
Qed.
End lin3z09_blkw.

Module lin3e1b_sim8.
Import Individual62 ES_v3 lin3r_rules lin3r_round lin3t_round lin3b1_jump lin3b2_rle lin3b2_sim lin3b2_walk lin3b2_fast lin3e1b_fastphi2 List Arith
 Lia NArith PArith Bool ListNotations.
Fixpoint refine8 (fuel : nat) (Fm : fam) (s g k : N) (cs : nat) : option (N * (list nat * tailT) * N) :=
  match fuel with
  | O => None
  | S f => if (k =? 0)%N then None else
           let PS := phiFNW2 Fm (s - k) in
           let u := (3 * k + N.of_nat (cellsP PS) - N.of_nat cs)%N in
           if (u <=? g)%N then Some (k, PS, u) else refine8 f Fm s g (k - ((u - g) / 3 + 1)) cs
  end.
Definition choose8 (Fm : fam) (s : N) (cs : nat) (R' : list run) : option (N * (list nat * tailT) * N) :=
  match avail R' with
  | None => let PS := phiFNW2 Fm 0 in Some (s, PS, (3 * s + N.of_nat (cellsP PS) - N.of_nat cs)%N)
  | Some g => refine8 6 Fm s g (N.min s (g / 3)) cs
  end.
Lemma refine8_spec fuel : forall Fm s g k cs k' PS u, refine8 fuel Fm s g k cs = Some (k', PS, u) ->
  PS = phiFN Fm (s - k') /\ u = (3 * k' + N.of_nat (cellsP PS) - N.of_nat cs)%N.
Proof.
  induction fuel as [|f IH]; intros Fm s g k cs k' PS u H; cbn [refine8] in H; [discriminate|].
  destruct (k =? 0)%N; [discriminate|].
  destruct (_ <=? g)%N; [|eapply IH; exact H].
  injection H as <- <- <-. rewrite phiFNW2_eq. split; reflexivity.
Qed.
Lemma choose8_spec Fm s cs R' k PS u : choose8 Fm s cs R' = Some (k, PS, u) ->
  PS = phiFN Fm (s - k) /\ u = (3 * k + N.of_nat (cellsP PS) - N.of_nat cs)%N.
Proof.
  unfold choose8. destruct (avail R').
  - apply refine8_spec.
  - intro H. injection H as <- <- <-. rewrite N.sub_diag, phiFNW2_eq. split; reflexivity.
Qed.
Definition sweep_out (n : N) (L0 : list run) (K : list nat) (T : tailT) (R' : list run) : rcfg :=
  let RR := napp (rle_cells (tc T)) R' in
  (B, stack_runs K ++ (S0, 2%N) :: (S1, (n + 3)%N) :: L0, fst (pop RR), snd (pop RR)).
Definition try_sweep (n : N) (L0 : list run) (X : list rt) (T : tailT) (R' : list run) : option (rcfg * N) :=
  match X with
  | Tp :: T1 :: W => match sweepE [3] W with End K => Some (sweep_out n L0 K T R', 0%N) | _ => None end
  | _ => None
  end.
Lemma sweep_out_den n L0 K T R' :
  denote (sweep_out n L0 K T R') = CBr (base (den L0 0inf) (3 + N.to_nat n)) K [] (tc T *> den R' 0inf).
Proof.
  unfold sweep_out, CBr. cbn [rs].
  rewrite denote_eq, stack_runs_den.
  assert (HL : den ((S0, 2%N) :: (S1, (n + 3)%N) :: L0) 0inf = base (den L0 0inf) (3 + N.to_nat n)).
  { replace (3 + N.to_nat n) with (N.to_nat (n + 3)) by lia. apply left_split_spec. reflexivity. }
  rewrite HL.
  assert (HR : tc T *> den R' 0inf = fst (pop (napp (rle_cells (tc T)) R')) >> den (snd (pop (napp (rle_cells (tc T)) R'))) 0inf).
  { rewrite <- pop_den, napp_den, den_app, rle_cells_den. reflexivity. }
  rewrite HR. reflexivity.
Qed.
Lemma try_sweep_sound n L0 X T R' c' k : try_sweep n L0 X T R' = Some (c', k) ->
  LB (cfgR (den L0 0inf) (N.to_nat n) X (tc T *> den R' 0inf)) (denote c') k.
Proof.
  intro H. destruct X as [|[] [|[] W]]; cbn [try_sweep] in H; try discriminate.
  destruct (sweepE [3] W) as [K0 W0|K|] eqn:Hs; try discriminate.
  apply Some_pair_inj in H. destruct H as [<- <-].
  rewrite sweep_out_den.
  set (r := tc T *> den R' 0inf).
  assert (H1 : cfgR (den L0 0inf) (N.to_nat n) (Tp :: T1 :: W) r -[tm]->* CBr (base (den L0 0inf) (3 + N.to_nat n)) K [] r).
  { apply progress_evstep. eapply progress_evstep_trans; [apply st_gadgetr|]. apply sweepE_end. exact Hs. }
  apply multistep_evstep_iff in H1. destruct H1 as [t H1].
  exists t. split; [cbn; lia|exact H1].
Qed.
End lin3e1b_sim8.

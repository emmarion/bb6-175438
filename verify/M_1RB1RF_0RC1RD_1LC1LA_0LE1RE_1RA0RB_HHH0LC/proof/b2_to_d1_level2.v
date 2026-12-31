(* 9 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List PArith NArith ZArith Lia.
From L3 Require Import b2_to_s3_walk r_to_t_count.
From L3 Require lin3b2_sim lin3z09_word.

Unset Lia Cache. Unset Nia Cache.

Module lin3b2_dec.
Import lin3t_round lin3k_phi.
Local Open Scope nat_scope.
Definition pair_of (hi lo : nat) : option ps :=
  match hi, lo with
  | 1, 0 => Some pA | 1, 1 => Some pB | 1, 2 => Some pBp
  | 0, 0 => Some pC | 0, 1 => Some pD | 0, 2 => Some pDp | _, _ => None
  end.
Fixpoint pairs (D : list nat) : option (list ps) :=
  match D with
  | [] => Some []
  | a :: b :: D' => match pair_of a b, pairs D' with Some x, Some w => Some (x :: w) | _, _ => None end
  | _ => None
  end.
Definition tail_lo (T : tailT) : option nat :=
  match T with t11 => Some 0 | t011 => Some 1 | t0011 => Some 2 | _ => None end.
End lin3b2_dec.

Module lin3b2_fast.
Import lin3t_round lin3k_phi lin3b1_jump.
Definition cellsP (PS : list nat * tailT) : nat := (rl (enc (fst PS)) + tlen (snd PS))%nat.
Lemma famOKb_sound Fm : famOKb Fm = true -> famOK Fm.
Proof.
  destruct Fm as [o P [T|]]; cbn [famOKb famOK]; intro H; [|apply Nat.leb_le; exact H].
  apply orb_prop in H as [H|H]; apply tail_eqb_eq in H; auto.
Qed.
Fixpoint list_nat_eqb (a b : list nat) : bool :=
  match a, b with
  | [], [] => true
  | x :: a', y :: b' => Nat.eqb x y && list_nat_eqb a' b'
  | _, _ => false
  end.
Lemma list_nat_eqb_eq a b : list_nat_eqb a b = true -> a = b.
Proof.
  revert b. induction a as [|x a IH]; intros [|y b] H; cbn in H; try discriminate; [reflexivity|].
  apply andb_prop in H as [H1 H2]. apply Nat.eqb_eq in H1. subst. f_equal. apply IH. exact H2.
Qed.
End lin3b2_fast.
Module lin3z09_third.

(* Division by three in one pass over the bits. *)
Section Third.
Local Open Scope N_scope.
Definition db0 (q : N) : N := match q with N0 => N0 | Npos p => Npos (xO p) end.
Definition db1 (q : N) : N := match q with N0 => 1 | Npos p => Npos (xI p) end.
Fixpoint d3 (p : positive) : N * N :=
  match p with
  | xH => (0, 1)
  | xO p' => let '(q, r) := d3 p' in match r with N0 => (db0 q, 0) | Npos xH => (db0 q, 2) | _ => (db1 q, 1) end
  | xI p' => let '(q, r) := d3 p' in match r with N0 => (db0 q, 1) | Npos xH => (db1 q, 0) | _ => (db1 q, 2) end
  end.
Definition dv3 (n : N) : N := match n with N0 => 0 | Npos p => fst (d3 p) end.
End Third.
End lin3z09_third.

Module lin3e0_sim7.
Import lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3b2_dec lin3b2_sim lin3z09_third.
Fixpoint parse_go7 (RR : list run) (acc : list nat) {struct RR} : option (list nat * tailT * list run) :=
  match RR with
  | (S0, a) :: R1 =>
    match R1 with
    | (S1, j) :: R2 =>
      if (a <=? dmax)%N then
        let q := (j / 3)%N in let rm := (j mod 3)%N in
        if (q =? 0)%N then
          if (j =? 2)%N then
            (if (a =? 1)%N then Some (rev_append acc [], t011, R2)
             else if (a =? 2)%N then Some (rev_append acc [], t0011, R2) else None)
          else None
        else if (q <=? qmax)%N then
          let acc' := repeat 0%nat (N.to_nat q - 1)%nat ++ N.to_nat a :: acc in
          if (rm =? 0)%N then parse_go7 R2 acc'
          else if (rm =? 1)%N then Some (rev_append acc' [], t1, R2) else Some (rev_append acc' [], t11, R2)
        else None
      else Some (rev_append acc [], tE, RR)
    | _ => Some (rev_append acc [], tE, RR)
    end
  | _ => Some (rev_append acc [], tE, RR)
  end.
Definition parse7 (RR : list run) : option (list nat * tailT) :=
  match RR with
  | (S0, a) :: R1 => if (1 <=? a)%N then
                       match parse_go7 ((S0, a - 1)%N :: R1) [] with
                       | Some (Dg, T, _) => Some (Dg, T) | None => None end
                     else None
  | _ => None
  end.
Fixpoint ofdig4 (ds : list N) : N := match ds with [] => 0%N | d :: ds' => (d + 4 * ofdig4 ds')%N end.
Fixpoint xacc (w : list ps) (acc : list N) (c : N) : list N * N :=
  match w with
  | [] => (acc, (c + 1)%N)
  | x :: w' =>
    match x with
    | pD => xacc w' (0%N :: acc) (c + 3)%N
    | pC => xacc w' (1%N :: acc) (c + 2)%N
    | pB => xacc w' (2%N :: acc) (c + 4)%N
    | pA => xacc w' (3%N :: acc) (c + 3)%N
    | pDp => (repeat 0%N (length w') ++ 0%N :: acc, (c + 1)%N)
    | pBp => (repeat 0%N (length w') ++ 2%N :: acc, (c + 2)%N)
    end
  end.
Definition rhoW (w : list ps) : N :=
  let '(ds, c) := xacc w [] 0%N in dv3 (ofdig4 (0%N :: ds) + c - 1).
Definition odd_sW (h : nat) (r : N) (P : nat) : N :=
  match h with 2 => 0%N | S O => (r + 1)%N | _ => (r + LpN P + 1)%N end.
Definition decodeW (D : list nat) (T : tailT) : option (fam * N) :=
  match D with
  | 2 :: D' =>
    match tail_lo T with
    | None =>
      match rev_append D' [] with
      | O :: RR =>
        let B := rev_append RR [] in
        if Nat.even (length B) then
          match pairs B with Some w => Some (FE (length w) T, rhoW w) | None => None end
        else match B with
             | h :: B' => match pairs B' with
                          | Some w => Some (FO (length w) T, odd_sW h (rhoW w) (length w))
                          | None => None end
             | [] => None end
      | _ => None
      end
    | Some lo =>
      match rev_append D' [] with
      | hl :: RR =>
        let B := rev_append RR [] in
        if Nat.even (length B) then
          match pairs (B ++ [hl; lo]) with Some w => Some (FVE (length w), rhoW w) | None => None end
        else match B with
             | h :: B' => match pairs (B' ++ [hl; lo]) with
                          | Some w => Some (FVO (length w), odd_sW h (rhoW w) (length w))
                          | None => None end
             | [] => None end
      | [] => None
      end
    end
  | _ => None
  end.
End lin3e0_sim7.

Module lin3e1b_fastphi2.
Import lin3t_round lin3k_phi lin3b1_jump lin3z09_word.
Local Open Scope N_scope.
Definition blkW2 (P : nat) (rho : N) : list ps :=
  readWord (fun high low _ => high ++ low) P rho.
Lemma blkW2_eq P rho : blkW2 P rho = blkN P rho.
Proof. apply (readWord_ok _ (fun w => w)). reflexivity. Qed.
(* The registers phiFN, computed with the fast word reader. *)
Definition phiFNW2 (F : fam) (s : N) : list nat * tailT :=
  let odd P := oddhw (LpN P) (blkW2 P) s in
  match F with
  | Fam o P (Some T) => let h := if o then odd P else ([], blkW2 P s) in ((2 :: fst h ++ dg (snd h) ++ [0])%nat, T)
  | Fam o P None => let h := if o then odd P else ([], blkW2 P s) in (vbody (fst h) (snd h), vtail (snd h))
  end.
Definition phiONW2 (P : nat) (s : N) : list nat := fst (phiFNW2 (FO P tE) s).
Theorem phiFNW2_eq F s : phiFNW2 F s = phiFN F s.
Proof.
  assert (O : forall P, oddhw (LpN P) (blkW2 P) s = phiVO_hwN P s)
    by (intro P; unfold phiVO_hwN, oddhw; rewrite !blkW2_eq; reflexivity).
  destruct F as [[] P [T|]]; unfold phiFNW2; cbv zeta; rewrite ?O, ?blkW2_eq; reflexivity.
Qed.
Lemma phiONW2_N P s : phiONW2 P s = phiON P s.
Proof. unfold phiONW2. rewrite phiFNW2_eq. reflexivity. Qed.
Lemma phiONW2_eq P s : phiONW2 P (N.of_nat s) = phiO P s.
Proof. rewrite phiONW2_N. apply phiON_eq. Qed.
Lemma phiONW2_top P k : phiONW2 P (2 * LpN P - N.of_nat k) = phiO P (2 * Lp P - k).
Proof. rewrite <- phiONW2_eq, LpN_eq. f_equal. lia. Qed.
Lemma phiONW2_last P : phiONW2 P (2 * LpN P - 1) = phiO P (2 * Lp P - 1).
Proof. exact (phiONW2_top P 1). Qed.
End lin3e1b_fastphi2.

Module lin3s10_lm.
Import lin3r_rules lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3b2_sim lin3b2_fast lin3e0_sim7 lin3e1b_fastphi2.

(* One view of the exposed register for all moves, with or without packed
   continuations.  Decoding and the cell word are functions of the digits. *)
Record lmv := mkv {
  vn : N; vL0 : list run; vDg : list nat; vT : tailT; vR : list run }.
Definition vX (v : lmv) := enc (vDg v).
Definition vdec (v : lmv) := decodeW (vDg v) (vT v).
Definition mklmv (c : rcfg) : option lmv :=
  match c with
  | (C, LL, S1, RR) =>
    match left_split LL with
    | Some (n, L0) =>
      match parse7 RR with
      | Some (Dg, T) =>
        match strip (regR (enc Dg) T) RR with
        | Some R' => Some (mkv n L0 Dg T R')
        | None => None
        end
      | None => None
      end
    | None => None
    end
  | _ => None
  end.
Definition readV (v : lmv) (l r : side) :=
  cfgR (den (vL0 v) l) (N.to_nat (vn v)) (vX v) (tc (vT v) *> den (vR v) r).
Theorem mklmv_den c v l r : mklmv c = Some v -> denoteAt c l r = readV v l r.
Proof.
  destruct c as [[[q LL] s] RR]. destruct q, s; cbn [mklmv]; try discriminate.
  destruct (left_split LL) as [[n L0]|] eqn:E1; [|discriminate].
  destruct (parse7 RR) as [[Dg T]|]; [|discriminate].
  destruct (strip _ RR) as [R'|] eqn:E3; [|discriminate].
  intro H. injection H as <-. apply strip_spec in E3. subst RR.
  unfold readV, denoteAt, vX. cbn [vn vL0 vDg vT vR].
  rewrite cfgR_eq, den_app, (left_split_spec _ _ _ E1), regR_den. reflexivity.
Qed.
(* Every register rule leaves both surroundings intact. The terminal
   version knows the right surroundings to be entirely blank. *)
Definition VSound (e : tapeEdge) (f : lmv -> option rcfg) : Prop :=
  forall v d, f v = Some d -> forall l r, readV v l (edgeTail e r) -[tm]->* denoteAt d l (edgeTail e r).
Ltac lmred := cbv beta iota zeta delta [vn vL0 vDg vT vR vX vdec].

(* The family and the index of the exposed register, checked against its digits *)
Definition known (v : lmv) : option (fam * N) :=
  match vdec v with
  | Some (Fm, s) => let PS := phiFNW2 Fm s in
    if (famOKb Fm && (s <=? maxSN Fm)%N && list_nat_eqb (vDg v) (fst PS) && tail_eqb (vT v) (snd PS))%bool then Some (Fm, s) else None
  | None => None
  end.
Lemma known_ok v Fm s : known v = Some (Fm, s) -> famOK Fm /\ (s <= maxSN Fm)%N /\ vDg v = fst (phiFN Fm s) /\ vT v = snd (phiFN Fm s).
Proof.
  unfold known. destruct (vdec v) as [[Fm1 s1]|]; [|discriminate]. cbv zeta. rewrite phiFNW2_eq. destruct (_ && _)%bool eqn:E; [|discriminate].
  intro H. injection H as -> ->. apply andb_prop in E as [E T]. apply andb_prop in E as [E D]. apply andb_prop in E as [F M].
  split; [exact (famOKb_sound _ F)|]. split; [apply N.leb_le, M|]. split; [apply list_nat_eqb_eq, D|apply tail_eqb_eq, T].
Qed.
(* How many rounds the gap g pays for. The guess k gets smaller by what is missing; jump checks the result. *)
Fixpoint rounds (fuel : nat) (Fm : fam) (s g k cs : N) : N :=
  match fuel with
  | O => 0
  | S f => let u := (3 * k + N.of_nat (cellsP (phiFNW2 Fm (s - k))) - cs)%N in
           if (u <=? g)%N then k else rounds f Fm s g (k - ((u - g) / 3 + 1)) cs
  end.
(* The register s of a family turns in its gap down to s - k. *)
Definition jump (e : tapeEdge) (v : lmv) (Fm : fam) (s : N) : option rcfg :=
  let cs := N.of_nat (cellsP (vDg v, vT v)) in
  let k := match gap e (vR v) with None => s | Some g => rounds 6 Fm s g (N.min s (g / 3)) cs end in
  if ((0 <? k) && (k <=? s))%N%bool then
    let PS := phiFNW2 Fm (s - k) in
    match take_gap e (vR v) (3 * k + N.of_nat (cellsP PS) - cs) with
    | Some R2 => Some (lm_out (vL0 v) (vn v + 3 * k) (enc (fst PS)) (snd PS) R2)
    | None => None
    end
  else None.
Lemma jump_sound e v Fm s d : known v = Some (Fm, s) -> jump e v Fm s = Some d ->
  forall l r, readV v l (edgeTail e r) -[tm]->* denoteAt d l (edgeTail e r).
Proof.
  intros K J l r. destruct (known_ok _ _ _ K) as (F & M & D & T). unfold jump in J. cbv zeta in J.
  set (k := match gap e (vR v) with None => _ | _ => _ end) in J. destruct (_ && _)%bool eqn:E; [|discriminate].
  apply andb_prop in E as [_ E]. apply N.leb_le in E. rewrite phiFNW2_eq, D, T in J. change (take_gap e (vR v) _) with (take_gap e (vR v) (usedFN Fm s k)) in J.
  destruct (take_gap e (vR v) (usedFN Fm s k)) as [R2|] eqn:G; [|discriminate]. apply Some_inj in J as <-.
  unfold readV, vX. rewrite (take_gap_spec _ _ _ _ r G), lm_out_display, D, T.
  replace (N.to_nat (vn v + 3 * k)) with (3 * N.to_nat k + N.to_nat (vn v)) by lia.
  pose proof (phi_jump_N Fm s k (usedFN Fm s k) (den (vL0 v) l) (N.to_nat (vn v)) (den R2 (edgeTail e r)) F M E (N.le_refl _)) as Hm.
  rewrite N.sub_diag in Hm. exact Hm.
Qed.
Definition try_round (e : tapeEdge) (v : lmv) : option rcfg :=
  match roundT (vX v) (vT v) with
  | Some (Y, T', c) =>
    match take_gap e (vR v) (N.of_nat c) with
    | Some R2 => Some (lm_out (vL0 v) (vn v + 3) Y T' R2)
    | None => None
    end
  | None => None
  end.
Lemma try_round_sound e : VSound e (try_round e).
Proof.
  intros [n L0 Dg T R'] c'. unfold try_round, readV. lmred.
  destruct (roundT (enc Dg) T) as [[[Y T'] c]|] eqn:E1; [|discriminate].
  destruct (take_gap e R' (N.of_nat c)) as [R2|] eqn:E2; [|discriminate].
  intros H l r. apply Some_inj in H as <-.
  apply (take_gap_spec _ _ _ _ r) in E2. rewrite Nat2N.id in E2. rewrite E2, lm_out_display.
  replace (N.to_nat (n + 3)) with (3 + N.to_nat n) by lia. exact (progress_evstep _ _ _ (roundT_sound _ _ _ _ _ _ _ _ E1)).
Qed.
End lin3s10_lm.

Module lin3d24_leftend.
Local Open Scope nat_scope.

(* The last token meets the left edge. The preceding tokens return
   in the same way as an arbitrary stack. *)
Definition KA_head : list N := [2;580281974;2;539584118;2;537040502;2;536881526;2;536871590;2]%N.
Definition tB : N := 516174180%N.
Definition KA_N := KA_head ++ [tB].
Definition KA := map N.to_nat KA_N.
End lin3d24_leftend.

Module lin3s3_ret.
Local Open Scope nat_scope.
Import lin3r_rules lin3r_round lin3b2_rle lin3d24_leftend.
Fixpoint stackN (Tk : list N) : list run :=
  match Tk with [] => [] | t :: Tk' => (S0, 1%N) :: (S1, t) :: stackN Tk' end.
Lemma stackN_den Tk L r : den (stackN Tk ++ L) r = ls (den L r) (map N.to_nat Tk).
Proof.
  induction Tk as [|t Tk IH]; [reflexivity|]. cbn [stackN app den map ls]. rewrite IH. reflexivity.
Qed.
Definition KAR : list run := stackN KA_N.
Lemma KAR_den r : den KAR r = ls r KA.
Proof. unfold KAR. pose proof (stackN_den KA_N [] r) as H. rewrite app_nil_r in H. exact H. Qed.

(* After dropping the leading zero, a token t contributes t-2 zeros
   and three ones. Popping the stack prepends these words one by one. *)
Fixpoint returned (K : list nat) (r : side) : side :=
  match K with [] => r | t :: K' => returned K' ([S0]^^(t - 2) *> [S1;S1;S1] *> r) end.
Lemma returned_app A : forall B r, returned (A ++ B) r = returned B (returned A r).
Proof. induction A as [|t A IH]; intros B r; [reflexivity|]. cbn [app returned]. apply IH. Qed.
Fixpoint retV (Tk : list N) (V : list run) : list run :=
  match Tk with
  | [] => V
  | t :: Tk' => retV Tk' (pushm S0 (t - 2) (pushm S1 3 V))
  end.
Lemma retV_image Tk : forall V r, den (retV Tk V) r = returned (map N.to_nat Tk) (den V r).
Proof.
  induction Tk as [|t Tk IH]; intros V r; [reflexivity|].
  cbn [retV map returned]. rewrite IH, !pushm_den, N2Nat.inj_sub. reflexivity.
Qed.
Lemma rs_tl0_wstep t W r :
  rs (tl0 (wstep t W)) r = [S0]^^(t - 2) *> [S1;S1;S1] *> rs (tl0 W) r.
Proof.
  unfold wstep. destruct (t - 2) as [|m]; [reflexivity|].
  cbn [repeat app tl0]. rewrite rs_repP. cbn [rs rc].
  change ([S0;S1;S1;S1] *> rs (tl0 W) r) with ([S0]^^1 *> [S1;S1;S1] *> rs (tl0 W) r).
  rewrite <- lin3b1_jump.zeros_add, Nat.add_1_r. reflexivity.
Qed.
Lemma returned_fw K : forall W r, rs (tl0 (lin3w_episodes.fw K W)) r = returned K (rs (tl0 W) r).
Proof.
  induction K as [|t K IH]; intros W r; [reflexivity|].
  change (lin3w_episodes.fw (t :: K) W) with (lin3w_episodes.fw K (wstep t W)).
  rewrite IH, rs_tl0_wstep. reflexivity.
Qed.
Lemma starts_fw K W : lin3w_wipe.startsPO' W = true ->
  lin3w_wipe.startsPO' (lin3w_episodes.fw K W) = true.
Proof.
  revert W. induction K as [|t K IH]; intros W HW; [exact HW|].
  change (lin3w_episodes.fw (t :: K) W) with (lin3w_episodes.fw K (wstep t W)). apply IH.
  unfold wstep. destruct (t - 2); reflexivity.
Qed.
Lemma fw_side K W r : lin3w_wipe.startsPO' W = true ->
  rs (lin3w_episodes.fw K W) r = S0 >> returned K (rs (tl0 W) r).
Proof.
  intro HW. rewrite (lin3w_wipe.rs_tl0r _ r (starts_fw K W HW)), returned_fw. reflexivity.
Qed.
Lemma walk_return K l r : Forall (le 2) K ->
  (C, (ls l K, S1, S0 >> S0 >> r)) -[tm]->* (C, (l, S1, S0 >> S0 >> returned K r)).
Proof.
  intro HF. pose proof (lin3w_wipe.walk_all K [Tp] l r HF eq_refl) as H.
  fold (lin3w_episodes.fw K [Tp]) in H. unfold lin3t_round.CHr in H. cbn [ls rs rc Str_app] in H.
  rewrite fw_side in H by reflexivity. exact H.
Qed.
End lin3s3_ret.

Module lin3d1_sim6.
Import lin3t_round lin3b2_rle lin3b2_sim.
Definition denoteF (c : rcfg) (r : side) : Q * tape :=
  let '(q, LL, s, RR) := c in (q, (den LL 0inf, s, den RR r)).
Lemma lm_out_denF L0 n X T R2 r :
  denoteF (lm_out L0 n X T R2) r = cfgR (den L0 0inf) (N.to_nat n) X (tc T *> den R2 r).
Proof. apply (lm_out_display _ _ _ _ _ 0inf r). Qed.
End lin3d1_sim6.

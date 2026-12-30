(* 11 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List PArith NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_s3_walk e0_to_e0_fastphi r_to_t_count.
From L3 Require lin3b2_sim lin3z09_word.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3b2_dec.
Import lin3r_round lin3t_round lin3k_phi lin3b1_jump.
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
Lemma pairs_dg w : pairs (dg w) = Some w.
Proof. induction w as [|x v IH]; [reflexivity|]. cbn [dg]. destruct x; cbn [pdig app pairs pair_of]; rewrite IH; reflexivity. Qed.
Lemma dg_pairs : forall D w, pairs D = Some w -> dg w = D.
Proof.
  fix IH 1. intros [|a [|b D]] w H; cbn [pairs] in H; try discriminate.
  - injection H as <-. reflexivity.
  - destruct (pair_of a b) as [x|] eqn:E; [|discriminate].
    destruct (pairs D) as [v|] eqn:F; [|discriminate]. injection H as <-.
    cbn [dg]. rewrite (IH D v F).
    destruct a as [|[|a]]; destruct b as [|[|[|b]]]; cbn [pair_of] in E; inversion E; reflexivity.
Qed.
Definition tail_lo (T : tailT) : option nat :=
  match T with t11 => Some 0 | t011 => Some 1 | t0011 => Some 2 | _ => None end.
Fixpoint undig (k : nat) (X : list rt) : option (list nat) :=
  match X with
  | [] => match k with O => Some [] | _ => None end
  | Tp :: X' => undig (S k) X'
  | T1 :: X' => match undig 0 X' with Some Dg => Some (S k :: Dg) | None => None end
  | T0 :: X' => match k with O => match undig 0 X' with Some Dg => Some (0 :: Dg) | None => None end | _ => None end
  end.
Definition splitH (Dg : list nat) : option (list nat * list ps) :=
  if Nat.even (length Dg) then match pairs Dg with Some Z => Some ([], Z) | None => None end
  else match Dg with h :: Dr => match pairs Dr with Some Z => Some ([h], Z) | None => None end | [] => None end.
Definition lpw (Dg : list nat) (T : tailT) : option (list nat * list ps) :=
  match tail_lo T with
  | Some b => splitH (Dg ++ [b])
  | None => match rev_append Dg [] with 0 :: Rv => splitH (rev_append Rv []) | _ => None end
  end.
End lin3b2_dec.

Module lin3b2_fast.
Import lin3t_round lin3k_phi lin3b1_jump.
Definition cellsP (PS : list nat * tailT) : nat := (rl (enc (fst PS)) + tlen (snd PS))%nat.
Lemma usedFN_from Fm s k : usedFN Fm s k = (3 * k + N.of_nat (cellsP (phiFN Fm (s - k))) - N.of_nat (cellsP (phiFN Fm s)))%N.
Proof. reflexivity. Qed.
Lemma famOKb_sound Fm : famOKb Fm = true -> famOK Fm.
Proof.
  destruct Fm; cbn [famOKb famOK]; intro H.
  - apply orb_prop in H as [H|H]; apply tail_eqb_eq in H; auto.
  - apply orb_prop in H as [H|H]; apply tail_eqb_eq in H; auto.
  - apply Nat.leb_le. assumption.
  - apply Nat.leb_le. assumption.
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

Module lin3b2_walk.
Import lin3r_rules lin3r_round lin3b2_rle.
Fixpoint stack_runs (K : list nat) : list run :=
  match K with [] => [] | t :: K' => (S0, 1%N) :: (S1, N.of_nat t) :: stack_runs K' end.
Lemma stack_runs_den K L r : den (stack_runs K ++ L) r = ls (den L r) K.
Proof.
  induction K as [|t K IH]; [reflexivity|]. cbn [stack_runs app den ls].
  rewrite IH, Nat2N.id. reflexivity.
Qed.
Definition napp (A L : list run) : list run :=
  fold_right (fun x => pushm (fst x) (snd x)) L A.
Lemma napp_den A L r : den (napp A L) r = den (A ++ L) r.
Proof.
  induction A as [|[b n] A IH]; [reflexivity|].
  cbn [napp fold_right fst snd app den]. fold (napp A L). rewrite pushm_den, IH. reflexivity.
Qed.
End lin3b2_walk.

Module lin3t_lang.
Lemma zeros_split c d (r : side) : [0]^^(c + d) *> r = [0]^^c *> [0]^^d *> r.
Proof. rewrite lpow_add, Str_app_assoc. reflexivity. Qed.
End lin3t_lang.

Module lin3e0_sim7.
Import lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3b2_dec lin3b2_sim lin3e0_fastphi.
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
  let '(ds, c) := xacc w [] 0%N in ((ofdig4 (0%N :: ds) + c - 1) / 3)%N.
Definition odd_sW (h : nat) (r : N) (P : nat) : N :=
  match h with 2 => 0%N | S O => (r + 1)%N | _ => (r + LpF P + 1)%N end.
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
Import Individual62 lin3t_round lin3k_phi lin3b1_jump lin3e0_fastphi lin3z09_word List Arith Lia NArith PArith ListNotations.
Local Open Scope N_scope.
Definition blkW2 (P : nat) (rho : N) : list ps :=
  readWord (fun high low _ => high ++ low) P rho.
Lemma blkW2_eq P rho : blkW2 P rho = blkW P rho.
Proof.
  unfold blkW2. rewrite blkW_eq. apply (readWord_ok _ (fun w => w)). reflexivity.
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
Definition choose8 (e : tapeEdge) (Fm : fam) (s : N) (cs : nat) (R' : list run) : option (N * (list nat * tailT) * N) :=
  match gap e R' with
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
Lemma choose8_spec e Fm s cs R' k PS u : choose8 e Fm s cs R' = Some (k, PS, u) ->
  PS = phiFN Fm (s - k) /\ u = (3 * k + N.of_nat (cellsP PS) - N.of_nat cs)%N.
Proof.
  unfold choose8. destruct (gap e R').
  - apply refine8_spec.
  - intro H. injection H as <- <- <-. rewrite N.sub_diag, phiFNW2_eq. split; reflexivity.
Qed.
End lin3e1b_sim8.

Module lin3s10_lm.
Import Individual62 ES_v3 lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3b2_sim lin3b2_fast lin3e0_fastphi lin3e0_sim7
 lin3e1b_fastphi2 lin3e1b_sim8 List Arith Lia NArith PArith Bool ListNotations.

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
        match strip (rle_cells (S0 :: flat (enc Dg) ++ tc T)) RR with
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
  rewrite cfgR_eq, den_app, (left_split_spec _ _ _ E1), rle_cells_den.
  cbn [Str_app]. rewrite Str_app_assoc. reflexivity.
Qed.
(* Every register rule leaves both surroundings intact. The terminal
   version knows the right surroundings to be entirely blank. *)
Definition VSound (e : tapeEdge) (f : lmv -> option (rcfg * N)) : Prop :=
  forall v d k, f v = Some (d,k) -> forall l r,
    LB (readV v l (edgeTail e r)) (denoteAt d l (edgeTail e r)) k.
Ltac lmred := cbv beta iota zeta delta [vn vL0 vDg vT vR vX vdec].

Definition room_ok e RR := match gap e RR with None => true | Some g => (24 <=? g)%N end.
Definition try_jump9_v (e : tapeEdge) (v : lmv) : option (rcfg * N) :=
  if room_ok e (vR v) then
  match vdec v with
  | Some (Fm, s) =>
    if (0 <? s)%N then if famOKb Fm then if (s <=? lin3e0_fastphi.maxSNW Fm)%N then
      let PS := lin3e1b_fastphi2.phiFNW2 Fm s in
      if list_nat_eqb (vDg v) (fst PS) then if tail_eqb (vT v) (snd PS) then
        match lin3e1b_sim8.choose8 e Fm s (cellsP PS) (vR v) with
        | Some (k, PSk, u) =>
          if (k <=? s)%N then
            match take_gap e (vR v) u with
            | Some R2 => Some (lm_out (vL0 v) (vn v + 3 * k) (enc (fst PSk)) (snd PSk) R2, k)
            | None => None
            end
          else None
        | None => None
        end
      else None else None else None else None else None
  | None => None
  end
  else None.
Lemma try_jump9_sound e : VSound e (try_jump9_v e).
Proof.
  intros [n L0 Dg T R'] c' k. unfold try_jump9_v, readV. lmred.
  destruct (room_ok e R'); [|discriminate].
  destruct (decodeW Dg T) as [[Fm s]|]; [|discriminate].
  cbv zeta. rewrite maxSNW_eq, phiFNW2_eq.
  destruct (0 <? s)%N; [|discriminate].
  destruct (famOKb Fm) eqn:E0; [|discriminate]. apply famOKb_sound in E0.
  destruct (s <=? maxSN Fm)%N eqn:E1; [|discriminate]. apply N.leb_le in E1.
  destruct (list_nat_eqb Dg (fst (phiFN Fm s))) eqn:E2; [|discriminate]. apply list_nat_eqb_eq in E2.
  destruct (tail_eqb T (snd (phiFN Fm s))) eqn:E3; [|discriminate]. apply tail_eqb_eq in E3.
  destruct (choose8 e Fm s (cellsP (phiFN Fm s)) R') as [[[k0 PSk] u]|] eqn:Ec; [|discriminate].
  apply choose8_spec in Ec. destruct Ec as [-> ->].
  rewrite <- usedFN_from.
  destruct (k0 <=? s)%N eqn:E4; [|discriminate]. apply N.leb_le in E4.
  destruct (take_gap e R' (usedFN Fm s k0)) as [R2|] eqn:E5; [|discriminate].
  intro H. apply Some_pair_inj in H. destruct H as [<- <-].
  intros l r. apply (take_gap_spec _ _ _ _ r) in E5. rewrite E5, lm_out_display, E2, E3.
  replace (N.to_nat (n + 3 * k0)) with (3 * N.to_nat k0 + N.to_nat n) by lia.
  destruct (phi_jump_N Fm s k0 (usedFN Fm s k0) (den L0 l) (N.to_nat n) (den R2 (edgeTail e r)) E0 E1 E4 (N.le_refl _)) as (t & Ht & Hm).
  rewrite N.sub_diag in Hm. cbn [N.to_nat lpow Str_app] in Hm. exists t. split; [exact Ht|exact Hm].
Qed.
Definition try_round (e : tapeEdge) (v : lmv) : option (rcfg * N) :=
  match roundT (vX v) (vT v) with
  | Some (Y, T', c) =>
    match take_gap e (vR v) (N.of_nat c) with
    | Some R2 => Some (lm_out (vL0 v) (vn v + 3) Y T' R2, 1%N)
    | None => None
    end
  | None => None
  end.
Lemma try_round_sound e : VSound e (try_round e).
Proof.
  intros [n L0 Dg T R'] c' k. unfold try_round, readV. lmred.
  destruct (roundT (enc Dg) T) as [[[Y T'] c]|] eqn:E1; [|discriminate].
  destruct (take_gap e R' (N.of_nat c)) as [R2|] eqn:E2; [|discriminate].
  intros H l r. injection H as <- <-.
  apply (take_gap_spec _ _ _ _ r) in E2. rewrite Nat2N.id in E2. rewrite E2, lm_out_display.
  destruct (roundT_steps (enc Dg) T Y T' c (den L0 l) (N.to_nat n) (den R2 (edgeTail e r)) E1) as (t & Ht & Hm).
  exists t. split; [exact Ht|]. replace (N.to_nat (n + 3)) with (3 + N.to_nat n) by lia. exact Hm.
Qed.
Definition advance e v := match try_jump9_v e v with Some y => Some y | None => try_round e v end.
Lemma advance_sound e : VSound e (advance e).
Proof.
  intros v d k. unfold advance. destruct (try_jump9_v e v) as [[y j]|] eqn:J.
  - intro H. injection H as <- <-. exact (try_jump9_sound _ _ _ _ J).
  - apply try_round_sound.
Qed.
End lin3s10_lm.

Module lin3d24_leftend.
Local Open Scope nat_scope.
Import lin3r_rules lin3r_round lin3b2_rle lin3b2_sim.
(* The last token meets the left edge. The preceding tokens return
   in the same way as an arbitrary stack. *)
Definition KA_head : list N := [2;580281974;2;539584118;2;537040502;2;536881526;2;536871590;2]%N.
Definition tB : N := 516174180%N.
Definition KA_N := KA_head ++ [tB].
Definition KA := map N.to_nat KA_N.
End lin3d24_leftend.

Module lin3s3_ret.
Local Open Scope nat_scope.
Import lin3r_rules lin3r_round lin3b2_rle lin3b2_sim lin3d24_leftend.
Fixpoint stackN (Tk : list N) : list run :=
  match Tk with [] => [] | t :: Tk' => (S0, 1%N) :: (S1, t) :: stackN Tk' end.
Lemma stackN_den Tk L r : den (stackN Tk ++ L) r = ls (den L r) (map N.to_nat Tk).
Proof.
  induction Tk as [|t Tk IH]; [reflexivity|]. cbn [stackN app den map ls]. rewrite IH. reflexivity.
Qed.
Definition KAR : list run := stackN KA_N.
Lemma KAR_den r : den KAR r = ls r KA.
Proof. unfold KAR. pose proof (stackN_den KA_N [] r) as H. rewrite app_nil_r in H. exact H. Qed.

(* A token occupies two runs. Local walks stop at lengths above 64.
   The packed walk can also process arbitrary large tokens. *)
Fixpoint parseStack (allow : N -> bool) (LL : list run) : list N * list run :=
  match LL with
  | (S0, o) :: (S1, t) :: L' =>
    if N.eqb o 1 && N.leb 2 t && allow t then
      let '(Tk, Lr) := parseStack allow L' in (t :: Tk, Lr)
    else ([], LL)
  | _ => ([], LL)
  end.
Lemma parseStack_spec allow : forall LL Tk Lr, parseStack allow LL = (Tk, Lr) ->
  LL = stackN Tk ++ Lr /\ Forall (le 2) (map N.to_nat Tk).
Proof.
  fix IH 1. intros [|[[] o] [|[[] t] L']] Tk Lr H; cbn [parseStack] in H;
    try (injection H as <- <-; split; [reflexivity|constructor]).
  destruct (N.eqb o 1 && N.leb 2 t && allow t)%bool eqn:E; [|injection H as <- <-; split; [reflexivity|constructor]].
  apply andb_prop in E as [E _]. apply andb_prop in E as [E1 E2].
  apply N.eqb_eq in E1. apply N.leb_le in E2. subst o.
  destruct (parseStack allow L') as [Tk' Lr'] eqn:E3. injection H as <- <-.
  destruct (IH _ _ _ E3) as [-> HF]. split; [reflexivity|]. cbn [map]. constructor; [lia|exact HF].
Qed.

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
  rewrite app_lpow_add, Nat.add_1_r. reflexivity.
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
  fold (lin3w_episodes.fw K [Tp]) in H. unfold lin3w_wipe.CHr in H. cbn [ls rs rc Str_app] in H.
  rewrite fw_side in H by reflexivity. exact H.
Qed.
Lemma walk_tokens Tk a Rr l r : Forall (le 2) (map N.to_nat Tk) -> (2 <= a)%N ->
  LB (C, (ls l (map N.to_nat Tk), S1, den ((S0,a)::Rr) r))
     (C, (l, S1, den (pushm S0 2 (retV Tk (pushm S0 (a-2) Rr))) r)) 0.
Proof.
  intros HF Ha. rewrite pushm_den, retV_image, pushm_den. cbn [den].
  replace (N.to_nat a) with (2 + N.to_nat (a-2)) by lia. rewrite <- app_lpow_add.
  pose proof (walk_return _ l ([S0]^^(N.to_nat (a-2)) *> den Rr r) HF) as H.
  apply multistep_evstep_iff in H as [n H]. exists n. split; [apply Nat.le_0_l|exact H].
Qed.
Definition ls_app3 := lin3w_wipe.ls_append.
End lin3s3_ret.

Module lin3d1_sim6.
Import lin3s3_ret.
Import lin3s10_lm Individual62 ES_v3 lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3b2_dec lin3b2_sim lin3b2_walk lin3b2_fast List
 Arith Lia NArith PArith Bool ListNotations.
Definition denoteF (c : rcfg) (r : side) : Q * tape :=
  let '(q, LL, s, RR) := c in (q, (den LL 0inf, s, den RR r)).
Lemma denoteF_eq q LL s RR r : denoteF (q, LL, s, RR) r = (q, (den LL 0inf, s, den RR r)).
Proof. reflexivity. Qed.
Definition LBF (c c' : rcfg) (k : N) : Prop :=
  forall r, exists t, N.to_nat k <= t /\ denoteF c r -[tm]->> t / denoteF c' r.
Lemma lm_out_denF L0 n X T R2 r :
  denoteF (lm_out L0 n X T R2) r = cfgR (den L0 0inf) (N.to_nat n) X (tc T *> den R2 r).
Proof. apply (lm_out_display _ _ _ _ _ 0inf r). Qed.
Definition at_lmoment6 (c : rcfg) : option (rcfg * N) :=
  match mklmv c with Some v => advance OpenEnd v | None => None end.
Lemma at_lmoment6_sound c c' k : at_lmoment6 c = Some (c', k) -> LBF c c' k.
Proof.
  unfold at_lmoment6. destruct (mklmv c) as [v|] eqn:E; [|discriminate].
  intros H r. change (LB (denoteAt c 0inf r) (denoteAt c' 0inf r) k).
  rewrite (mklmv_den _ _ _ _ E). exact (advance_sound OpenEnd _ _ _ H 0inf r).
Qed.
Definition shortToken (t : N) := N.leb t 64.
Definition walk_move6 (c : rcfg) : option (rcfg * N) :=
  match c with
  | (C, LL, S1, (S0, a) :: Rr) =>
    if (2 <=? a)%N then
      let '(Tk, Lr) := parseStack shortToken LL in
      match Tk with
      | [] => None
      | _ => Some ((C, Lr, S1, pushm S0 2 (retV Tk (pushm S0 (a-2) Rr))), 0%N)
      end
    else None
  | _ => None
  end.
Lemma walk_move6_sound c c' k : walk_move6 c = Some (c', k) -> LBF c c' k.
Proof.
  destruct c as [[[q LL] s] RR]. destruct q, s; try discriminate.
  destruct RR as [|[[] a] Rr]; cbn [walk_move6]; try discriminate.
  destruct (N.leb_spec 2 a) as [Ha|]; [|discriminate].
  destruct (parseStack shortToken LL) as [Tk Lr] eqn:E.
  apply parseStack_spec in E as [-> HF]. destruct Tk as [|t Tk]; [discriminate|].
  intros H r. apply Some_pair_inj in H as [<- <-].
  rewrite !denoteF_eq, stackN_den. apply walk_tokens; assumption.
Qed.
Definition move6 (c : rcfg) : option (rcfg * N) :=
  match at_lmoment6 c with
  | Some r => Some r
  | None => match walk_move6 c with Some r => Some r | None => macroAt BlankEnd OpenEnd c end
  end.
Lemma move6_sound c c' k : move6 c = Some (c', k) -> LBF c c' k.
Proof.
  unfold move6. destruct (at_lmoment6 c) as [[c1 k1]|] eqn:E.
  - intro H. apply Some_pair_inj in H. destruct H as [<- <-]. apply at_lmoment6_sound. exact E.
  - destruct (walk_move6 c) as [[c1 k1]|] eqn:EW.
    + intro H. apply Some_pair_inj in H. destruct H as [<- <-]. apply walk_move6_sound. exact EW.
    + intros M r. exists (N.to_nat k). split; [lia|]. exact (macroAt_sound _ _ _ _ _ 0inf r M).
Qed.
(* A seed run must finish every move without reading its right continuation. *)
Fixpoint sim6 (steps : nat) (c : rcfg) : option rcfg :=
  match steps with
  | O => Some c
  | S n => match move6 c with Some (d,_) => sim6 n d | None => None end
  end.
Theorem sim6_sound steps : forall c d r, sim6 steps c = Some d ->
  denoteF c r -[tm]->* denoteF d r.
Proof.
  induction steps as [|n IH]; intros c d r H; cbn [sim6] in H.
  - injection H as <-. apply evstep_refl.
  - destruct (move6 c) as [[c' k]|] eqn:E; [|discriminate].
    destruct (move6_sound c c' k E r) as (t & _ & R).
    eapply evstep_trans; [apply multistep_evstep_iff; exists t; exact R|exact (IH _ _ r H)].
Qed.
End lin3d1_sim6.

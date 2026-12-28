(* 3 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List PArith NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_d1_level2 b2_to_s3_walk e0_to_e0_fastphi e1b_to_e1b_sim8 r_to_t_count.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3b2_shift.
Import Individual62 ES_v3 lin3r_rules lin3b2_rle lin3b2_sim List Arith Lia NArith PArith Bool ListNotations.
Fixpoint lsim (fuel : nat) (q : Q) (Lw : list Sym) (s : Sym) (Rw : list Sym) : option (Q * list Sym * nat) :=
  match fuel with
  | O => None
  | S f =>
    match tm (q, s) with
    | None => None
    | Some (s', L, q') =>
        match Lw with
        | [] => None
        | h :: Lw' => match lsim f q' Lw' h (s' :: Rw) with
                      | Some (q2, Fw, k) => Some (q2, Fw, S k) | None => None end
        end
    | Some (s', R, q') =>
        match Rw with
        | [] => Some (q', s' :: Lw, 1%nat)
        | h :: Rw' => match lsim f q' (s' :: Lw) h Rw' with
                      | Some (q2, Fw, k) => Some (q2, Fw, S k) | None => None end
        end
    end
  end.
Lemma lsim_sound fuel : forall q Lw s Rw q' Fw k, lsim fuel q Lw s Rw = Some (q', Fw, k) ->
  forall (l r : side), (q, (Lw *> l, s, Rw *> r)) -[tm]->> k / (q', (Fw *> l, Streams.hd r, Streams.tl r)).
Proof.
  induction fuel as [|f IH]; intros q Lw s Rw q' Fw k H l r; cbn [lsim] in H; [discriminate|].
  destruct (tm (q, s)) as [[[s' []] q1]|] eqn:Ht; [| |discriminate].
  - destruct Lw as [|h Lw']; [discriminate|].
    destruct (lsim f q1 Lw' h (s' :: Rw)) as [[[q2 Fw2] k2]|] eqn:E; [|discriminate].
    injection H as <- <- <-.
    eapply multistep_S; [exact (step_left (l := (h :: Lw') *> l) (r := Rw *> r) Ht)|].
    exact (IH _ _ _ _ _ _ _ E l r).
  - destruct Rw as [|h Rw'].
    + injection H as <- <- <-.
      eapply multistep_S; [exact (step_right (l := Lw *> l) (r := r) Ht)|]. cbn.
      destruct r; apply multistep_0.
    + destruct (lsim f q1 (s' :: Lw) h Rw') as [[[q2 Fw2] k2]|] eqn:E; [|discriminate].
      injection H as <- <- <-.
      eapply multistep_S; [exact (step_right (l := Lw *> l) (r := (h :: Rw') *> r) Ht)|].
      exact (IH _ _ _ _ _ _ _ E l r).
Qed.
Lemma Str_app_hd_tl (x : Sym) (X : list Sym) (r : side) : (x :: X) *> r = x >> (X *> r).
Proof. reflexivity. Qed.
Definition period (q : Q) (p : list Sym) (u0 : Sym) (urest w : list Sym) (k : nat) : Prop :=
  forall l r, (q, (p *> l, u0, urest *> r)) -[tm]->> k / (q, ((p ++ w) *> l, Streams.hd r, Streams.tl r)).
Fixpoint wpow (w : list Sym) (j : nat) : list Sym := match j with O => [] | S j' => w ++ wpow w j' end.
Lemma wpow_snoc w j : wpow w j ++ w = w ++ wpow w j.
Proof. induction j as [|j IH]; cbn [wpow]; [rewrite app_nil_r; reflexivity|]. rewrite <- app_assoc, IH. reflexivity. Qed.
Lemma period_iter q p u0 urest w k : period q p u0 urest w k ->
  forall j l r, (q, (p *> l, u0, urest *> wpow (u0 :: urest) j *> r)) -[tm]->> (k * S j) /
                (q, ((p ++ wpow w (S j)) *> l, Streams.hd r, Streams.tl r)).
Proof.
  intros Hp j. induction j as [|j IH]; intros l r.
  - cbn [wpow app Str_app]. rewrite Nat.mul_1_r, app_nil_r. apply Hp.
  - pose proof (Hp l (wpow (u0 :: urest) (S j) *> r)) as H1.
    assert (EX : wpow (u0 :: urest) (S j) *> r = u0 >> (urest *> wpow (u0 :: urest) j *> r)).
    { cbn [wpow]. rewrite <- app_comm_cons, Str_app_hd_tl, Str_app_assoc. reflexivity. }
    rewrite EX in H1 at 2 3. cbn [Streams.hd Streams.tl] in H1. rewrite Str_app_assoc in H1.
    pose proof (IH (w *> l) r) as H2.
    replace ((p ++ wpow w (S j)) *> w *> l) with ((p ++ wpow w (S (S j))) *> l) in H2
      by (rewrite <- Str_app_assoc, <- app_assoc, wpow_snoc; reflexivity).
    replace (k * S (S j)) with (k + k * S j) by lia.
    eapply multistep_trans; [exact H1|exact H2].
Qed.
Fixpoint takeP (P : nat) (LL : list run) : list Sym * list run :=
  match P with
  | O => ([], LL)
  | S P' => let '(h, LL') := pop LL in let '(c, LL'') := takeP P' LL' in (h :: c, LL'')
  end.
Lemma takeP_spec P : forall LL, den LL 0inf = fst (takeP P LL) *> den (snd (takeP P LL)) 0inf.
Proof.
  induction P as [|P IH]; intro LL; [reflexivity|]. cbn [takeP].
  destruct (pop LL) as [h LL'] eqn:E. destruct (takeP P LL') as [c LL''] eqn:E2. cbn [fst snd].
  rewrite pop_den, E. cbn [fst snd Str_app]. f_equal. rewrite (IH LL'), E2. reflexivity.
Qed.
Fixpoint rep {A} (n : nat) (x : A) : list A := match n with O => [] | S n' => x :: rep n' x end.
Definition cells_of (b : Sym) (n : N) : list Sym := rep (N.to_nat n) b.
Fixpoint count_pairs (b1 : Sym) (n1 : N) (b2 : Sym) (n2 : N) (RR : list run) : nat :=
  match RR with
  | (x1, m1) :: R1 =>
    match R1 with
    | (x2, m2) :: R' =>
        if sym_eqb x1 b1 then if N.eqb m1 n1 then if sym_eqb x2 b2 then if N.eqb m2 n2
        then S (count_pairs b1 n1 b2 n2 R') else O else O else O else O
    | [] => O
    end
  | [] => O
  end.
Definition first_block (s : Sym) (RR : list run) : option (N * Sym * N * list run) :=
  match RR with
  | (b1, n1) :: R1 =>
      if sym_eqb b1 s then
        match R1 with (b2, n2) :: R2 => Some ((n1 + 1)%N, b2, n2, R2) | [] => None end
      else Some (1%N, b1, n1, R1)
  | [] => None
  end.
Definition Pwin : nat := 24.
Definition kmax : nat := 2000.
Definition shift (c : rcfg) : option (rcfg * N) :=
  let '(q, LL, s, RR) := c in
  match first_block s RR with
  | Some (a, b, cc, R2) =>
    if sym_eqb b s then None else
    if (64 <? a)%N then None else if (64 <? cc)%N then None else
    let j := count_pairs s a b cc R2 in
    if (j <? 2)%nat then None else
    let U := cells_of s a ++ cells_of b cc in
    match U with
    | [] => None
    | u0 :: urest =>
      if negb (sym_eqb u0 s) then None else
      let '(p, L') := takeP Pwin LL in
      match lsim kmax q p u0 urest with
      | Some (q', Fw, k) =>
        if q_eqb q q' then
          if list_eq_dec eqb_sym (firstn Pwin Fw) p then
            let w := skipn Pwin Fw in
            match strip (rle_cells (urest ++ wpow U j)) RR with
            | Some R'' =>
                let hp := pop R'' in
                Some ((q, rle_cells (p ++ wpow w (S j)) ++ L', fst hp, snd hp), N.of_nat (k * S j))
            | None => None
            end
          else None
        else None
      | None => None
      end
    end
  | None => None
  end.
Theorem shift_sound c c' n : shift c = Some (c', n) -> denote c -[tm]->> N.to_nat n / denote c'.
Proof.
  destruct c as [[[q LL] s] RR]. unfold shift.
  destruct (first_block s RR) as [[[[a b] cc] R2]|]; [|discriminate].
  destruct (sym_eqb b s); [discriminate|].
  destruct (64 <? a)%N; [discriminate|]. destruct (64 <? cc)%N; [discriminate|].
  set (j := count_pairs s a b cc R2).
  destruct (j <? 2)%nat; [discriminate|].
  set (U := cells_of s a ++ cells_of b cc).
  destruct U as [|u0 urest] eqn:EU; [discriminate|].
  destruct (sym_eqb u0 s) eqn:Eu; cbn [negb]; [|discriminate]. apply sym_eqb_true in Eu.
  destruct (takeP Pwin LL) as [p L'] eqn:ET.
  destruct (lsim kmax q p u0 urest) as [[[q' Fw] k]|] eqn:EL; [|discriminate].
  destruct (q_eqb_spec q q') as [<-|]; [|discriminate].
  destruct (list_eq_dec eqb_sym (firstn Pwin Fw) p) as [HF|]; [|discriminate].
  destruct (strip (rle_cells (urest ++ wpow (u0 :: urest) j)) RR) as [R''|] eqn:ES; [|discriminate].
  intro H. apply Some_pair_inj in H. destruct H as [<- <-].
  apply strip_spec in ES.
  assert (HP : period q p u0 urest (skipn Pwin Fw) k).
  { intros l r. pose proof (lsim_sound _ _ _ _ _ _ _ _ EL l r) as H1.
    rewrite <- (firstn_skipn Pwin Fw), HF in H1. exact H1. }
  pose proof (period_iter _ _ _ _ _ _ HP j (den L' 0inf) (den R'' 0inf)) as H2.
  rewrite !denote_eq.
  pose proof (takeP_spec Pwin LL) as HL. rewrite ET in HL. cbn [fst snd] in HL.
  rewrite HL, ES, den_app, rle_cells_den.
  rewrite den_app, rle_cells_den.
  rewrite Nat2N.id.
  rewrite (pop_den R'') in H2. cbn [Streams.hd Streams.tl] in H2.
  rewrite Str_app_assoc, (pop_den R''). subst s. exact H2.
Qed.
Definition is_wc (c : rcfg) : bool :=
  match c with
  | (C, (S1, Npos _) :: _, S1, _) => true
  | (C, (S0, Npos _) :: _, S0, _) => true
  | _ => false
  end.
End lin3b2_shift.

Module lin3e1b_sim9.
Import Individual62 ES_v3 lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3b2_sim lin3b2_shift lin3b2_fast lin3e0_fastphi lin3e0_sim7
 lin3e1b_fastphi2 lin3e1b_sim8 List Arith Lia NArith PArith Bool ListNotations.
Definition try_jump9 (n : N) (L0 : list run) (Dg : list nat) (X : list rt) (T : tailT) (R' : list run)
  : option (rcfg * N) :=
  if room_ok R' then
  match decodeW Dg T with
  | Some (Fm, s) =>
    if (0 <? s)%N then if famOKb Fm then if (s <=? maxSNW Fm)%N then
    let PS := phiFNW2 Fm s in
    if list_nat_eqb Dg (fst PS) then if tail_eqb T (snd PS) then
      match choose8 Fm s (cellsP PS) R' with
      | Some (k, PSk, u) =>
        if (k <=? s)%N then
          match rest_take R' u with
          | Some R2 => Some (lm_out L0 (n + 3 * k) (enc (fst PSk)) (snd PSk) R2, k)
          | None => None
          end
        else None
      | None => None
      end
    else None else None else None else None else None
  | None => None
  end
  else None.
Lemma try_jump9_sound n L0 Dg T R' c' k :
  try_jump9 n L0 Dg (enc Dg) T R' = Some (c', k) ->
  LB (cfgR (den L0 0inf) (N.to_nat n) (enc Dg) (tc T *> den R' 0inf)) (denote c') k.
Proof.
  unfold try_jump9. destruct (room_ok R'); [|discriminate].
  destruct (decodeW Dg T) as [[Fm s]|]; [|discriminate].
  cbv zeta. rewrite maxSNW_eq, phiFNW2_eq.
  destruct (0 <? s)%N; [|discriminate].
  destruct (famOKb Fm) eqn:E0; [|discriminate]. apply famOKb_sound in E0.
  destruct (s <=? maxSN Fm)%N eqn:E1; [|discriminate]. apply N.leb_le in E1.
  destruct (list_nat_eqb Dg (fst (phiFN Fm s))) eqn:E2; [|discriminate]. apply list_nat_eqb_eq in E2.
  destruct (tail_eqb T (snd (phiFN Fm s))) eqn:E3; [|discriminate]. apply tail_eqb_eq in E3.
  destruct (choose8 Fm s (cellsP (phiFN Fm s)) R') as [[[k0 PSk] u]|] eqn:Ec; [|discriminate].
  apply choose8_spec in Ec. destruct Ec as [-> ->].
  rewrite <- usedFN_from.
  destruct (k0 <=? s)%N eqn:E4; [|discriminate]. apply N.leb_le in E4.
  destruct (rest_take R' (usedFN Fm s k0)) as [R2|] eqn:E5; [|discriminate].
  intro H. apply Some_pair_inj in H. destruct H as [<- <-].
  apply rest_take_spec in E5. rewrite E5, lm_out_den, E2, E3.
  replace (N.to_nat (n + 3 * k0)) with (3 * N.to_nat k0 + N.to_nat n) by lia.
  destruct (phi_jump_N Fm s k0 (usedFN Fm s k0) (den L0 0inf) (N.to_nat n) (den R2 0inf) E0 E1 E4 (N.le_refl _)) as (t & Ht & Hm).
  rewrite N.sub_diag in Hm. cbn [N.to_nat lpow Str_app] in Hm. exists t. split; [exact Ht|exact Hm].
Qed.
Definition at_lm9 (c : rcfg) : option (rcfg * N) :=
  match c with
  | (C, LL, S1, RR) =>
    match left_split LL, parse7 RR with
    | Some (n, L0), Some (Dg, T) =>
      let X := enc Dg in
      match strip (rle_cells (S0 :: flat X ++ tc T)) RR with
      | Some R' =>
        match try_jump9 n L0 Dg X T R' with
        | Some r => Some r
        | None => match try_round n L0 X T R' with
                  | Some r => Some r
                  | None => try_sweep n L0 X T R'
                  end
        end
      | None => None
      end
    | _, _ => None
    end
  | _ => None
  end.
Lemma at_lm9_sound c c' k : at_lm9 c = Some (c', k) -> LB (denote c) (denote c') k.
Proof.
  destruct c as [[[q LL] s] RR]. destruct q, s; cbn [at_lm9]; try discriminate.
  destruct (left_split LL) as [[n L0]|] eqn:E1; [|discriminate].
  destruct (parse7 RR) as [[Dg T]|]; [|discriminate].
  destruct (strip (rle_cells (S0 :: flat (enc Dg) ++ tc T)) RR) as [R'|] eqn:E2; [|discriminate].
  intro H. unfold LB. pose proof (lm_in LL RR n L0 (enc Dg) T R' E1 E2) as HE.
  unfold denote at 1. unfold denote at 1 in HE. rewrite HE.
  fold (LB (cfgR (den L0 0inf) (N.to_nat n) (enc Dg) (tc T *> den R' 0inf)) (denote c') k). revert H.
  destruct (try_jump9 n L0 Dg (enc Dg) T R') as [[c1 k1]|] eqn:E3.
  - intro H. apply Some_pair_inj in H. destruct H as [<- <-]. apply (try_jump9_sound _ _ _ _ _ _ _ E3).
  - destruct (try_round n L0 (enc Dg) T R') as [[c1 k1]|] eqn:E4.
    + intro H. apply Some_pair_inj in H. destruct H as [<- <-]. apply (try_round_sound _ _ _ _ _ _ _ E4).
    + apply try_sweep_sound.
Qed.
Definition move9 (c : rcfg) : option (rcfg * N) :=
  match at_lm9 c with
  | Some r => Some r
  | None =>
    match lin3d1_sim6.walk_move6 c with
    | Some r => Some r
    | None => if is_wc c then macro c else
              match shift c with Some r => Some r | None => macro c end
    end
  end.
Lemma move9_sound c c' k : move9 c = Some (c', k) -> LB (denote c) (denote c') k.
Proof.
  unfold move9. destruct (at_lm9 c) as [[c1 k1]|] eqn:E.
  - intro H. apply Some_pair_inj in H. destruct H as [<- <-]. apply at_lm9_sound. exact E.
  - destruct (lin3d1_sim6.walk_move6 c) as [[c1 k1]|] eqn:EW.
    + intro H. apply Some_pair_inj in H. destruct H as [<- <-]. exact (lin3d1_sim6.walk_move6_sound _ _ _ EW 0inf).
    + destruct (is_wc c).
      * intro H. exists (N.to_nat k). split; [lia|]. apply macro_sound. exact H.
      * destruct (shift c) as [[c2 k2]|] eqn:E2.
        -- intro H. apply Some_pair_inj in H. destruct H as [<- <-].
           exists (N.to_nat k2). split; [lia|]. apply shift_sound. exact E2.
        -- intro H. exists (N.to_nat k). split; [lia|]. apply macro_sound. exact H.
Qed.
End lin3e1b_sim9.

Module lin3s4_sim.
Import lin3b2_rle lin3b2_sim.
Definition mac := rcfg -> option (rcfg * N).
Definition MSound (f : mac) : Prop := forall c c' k, f c = Some (c', k) -> LB (denote c) (denote c') k.
End lin3s4_sim.

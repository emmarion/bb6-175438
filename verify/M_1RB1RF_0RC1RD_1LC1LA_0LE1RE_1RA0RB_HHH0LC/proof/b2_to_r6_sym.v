(* 13 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List PArith NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_d1_level2 b2_to_e25_far2 c0_to_c0_closure c3_to_d28_climb.
From L3 Require lin3d38_level0 lin3e0_fastphi.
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

Module lin3e1b_fastphi2.
Import lin3t_round lin3k_phi lin3b1_jump lin3e0_fastphi.
Local Open Scope N_scope.
Fixpoint walkF (ms : list N) (p jmin : nat) (L0 : N) (m : bool) (dl : N) (n : nat) (below : bool) (gap : nat)
  {struct n} : option (list ps * bool * N) :=
  match n with
  | O => Some ([], m, dl)
  | S n' =>
    match ms with
    | [] => None
    | t :: ms' =>
      match wstep1 t (if below then Some L0 else None) m dl with
      | None => None
      | Some (x, m', dl') =>
        match walkF ms' (p - 1) jmin L0 m' dl' n' (if below then true else Nat.eqb gap 1) (gap - 1) with
        | None => None
        | Some (ws, m2, dl2) => Some (x :: ws, m2, dl2)
        end
      end
    end
  end.
Lemma walkF_eq n : forall ms p jmin L0 m dl,
  walkF ms p jmin L0 m dl n (Nat.leb p jmin) (p - jmin) = walk ms p jmin L0 m dl n.
Proof.
  induction n as [|n IH]; intros ms p jmin L0 m dl; [reflexivity|].
  cbn [walkF walk]. destruct ms as [|t ms']; [reflexivity|].
  destruct (wstep1 t _ m dl) as [[[x m'] dl']|]; [|reflexivity].
  assert (E1 : (if Nat.leb p jmin then true else Nat.eqb (p - jmin) 1) = Nat.leb (p - 1) jmin).
  { destruct (Nat.leb_spec p jmin); destruct (Nat.leb_spec (p - 1) jmin); try reflexivity;
      [lia| |]; destruct (Nat.eqb_spec (p - jmin) 1); try reflexivity; lia. }
  assert (E2 : (p - jmin - 1 = p - 1 - jmin)%nat) by lia.
  rewrite E1, E2, IH. reflexivity.
Qed.
Definition blkW2 (P : nat) (rho : N) : list ps :=
  if Nat.ltb K0 P then
    let ds0 := digN (3 * rho + 1) in
    if Nat.leb (length ds0) (S P) then
      let ds := ds0 ++ repeat 0 (S P - length ds0) in
      let jm := fnz ds 0 in
      match walkF (rev_append ds []) P jm (lowv ds K0) false 0 (P - K0) (Nat.leb P jm) (P - jm) with
      | Some (ws, m, dl) => ws ++ blkN K0 ((Vm ds m K0 - dl - 1) / 3)
      | None => blkN P rho
      end
    else blkN P rho
  else blkN P rho.
Lemma blkW2_eq P rho : blkW2 P rho = blkW P rho.
Proof. unfold blkW2, blkW. rewrite walkF_eq. reflexivity. Qed.
Definition phiENW2 (P : nat) (rho : N) : list nat := (2 :: dg (blkW2 P rho) ++ [0])%nat.
Definition phiONW2 (P : nat) (s : N) : list nat :=
  if s =? 0 then (2 :: 2 :: dg (blkW2 P (LpF P - 1)) ++ [0])%nat
  else if s <=? LpF P then (2 :: 1 :: dg (blkW2 P (s - 1)) ++ [0])%nat
  else (2 :: 0 :: dg (blkW2 P (s - LpF P - 1)) ++ [0])%nat.
Definition phiVENW2 (P : nat) (rho : N) : list nat * tailT := (vbody [] (blkW2 P rho), vtail (blkW2 P rho)).
Definition phiVO_hwNW2 (P : nat) (s : N) : list nat * list ps :=
  if s =? 0 then ([2%nat], blkW2 P (LpF P - 1))
  else if s <=? LpF P then ([1%nat], blkW2 P (s - 1)) else ([0%nat], blkW2 P (s - LpF P - 1)).
Definition phiVONW2 (P : nat) (s : N) : list nat * tailT :=
  (vbody (fst (phiVO_hwNW2 P s)) (snd (phiVO_hwNW2 P s)), vtail (snd (phiVO_hwNW2 P s))).
Definition phiFNW2 (F : fam) (s : N) : list nat * tailT :=
  match F with
  | FE P T => (phiENW2 P s, T)
  | FO P T => (phiONW2 P s, T)
  | FVE P => phiVENW2 P s
  | FVO P => phiVONW2 P s
  end.
Theorem phiFNW2_eq F s : phiFNW2 F s = phiFN F s.
Proof.
  rewrite <- phiFNW_eq.
  destruct F as [P T|P T|P|P]; cbn [phiFNW2 phiFNW];
    unfold phiENW2, phiENW, phiONW2, phiONW, phiVENW2, phiVENW, phiVONW2, phiVONW, phiVO_hwNW2, phiVO_hwNW;
    rewrite ?blkW2_eq; reflexivity.
Qed.
End lin3e1b_fastphi2.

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

Module lin3s2_level0.
Import Individual62 ES_v3 lin3r_rules lin3t_round lin3b1_jump lin3b2_rle lin3b2_sim lin3c7_ovf lin3d1_sim6 lin3d1_cycle lin3d1_level2 lin3d24_leftend
 lin3d38_level0 List Arith Lia NArith Bool ListNotations.
Definition run_eqb (a b : run) : bool := sym_eqb (fst a) (fst b) && N.eqb (snd a) (snd b).
Fixpoint runs_eqb (A B : list run) : bool :=
  match A, B with
  | [], [] => true
  | a :: A', b :: B' => run_eqb a b && runs_eqb A' B'
  | _, _ => false
  end.
Lemma runs_eqb_eq A : forall B, runs_eqb A B = true -> A = B.
Proof.
  induction A as [|[a n] A IH]; intros [|[b m] B] H; cbn in H; try discriminate; [reflexivity|].
  apply andb_prop in H as [H1 H2]. unfold run_eqb in H1. cbn in H1. apply andb_prop in H1 as [H1 H3].
  apply sym_eqb_true in H1. apply N.eqb_eq in H3. subst. f_equal. apply IH, H2.
Qed.
Definition pushm (b : Sym) (n : N) (LL : list run) : list run :=
  match n with
  | N0 => LL
  | _ => match LL with
         | (b', k) :: L' => if sym_eqb b b' then (b', (n + k)%N) :: L' else (b, n) :: LL
         | [] => [(b, n)]
         end
  end.
Lemma pushm_den b n LL r : den (pushm b n LL) r = [b]^^(N.to_nat n) *> den LL r.
Proof.
  destruct n as [|p]; [reflexivity|]. unfold pushm. destruct LL as [|[b' k] L']; [reflexivity|].
  destruct (sym_eqb b b') eqn:E; [|reflexivity]. apply sym_eqb_true in E. subst b'. cbn [den].
  rewrite N2Nat.inj_add, app_lpow_add. reflexivity.
Qed.
Definition normM (R : list run) : list run := fold_right (fun x acc => pushm (fst x) (snd x) acc) [] R.
Lemma normM_den R r : den (normM R) r = den R r.
Proof.
  induction R as [|[b n] R IH]; [reflexivity|]. cbn [normM fold_right fst snd den].
  rewrite pushm_den. fold (normM R). rewrite IH. reflexivity.
Qed.
Definition LL0 : list run := [(S0, 2%N); (S1, 156%N)].
Definition pre0 : list run := rle_cells (S0 :: flat XP ++ tc t1).
Lemma lm_out_LL0 R : lm_out [] 156 XP t1 R = (C, LL0, S1, pre0 ++ R).
Proof. reflexivity. Qed.
Definition preB : list run := normM (pre0 ++ RR0B).
Definition preA : list run := normM (pre0 ++ RR0A ++ RRtr).
Lemma den_preB r : den preB r = den (pre0 ++ RR0B) r.
Proof. apply normM_den. Qed.
Lemma den_preA r : den preA r = den (pre0 ++ RR0A ++ RRtr) r.
Proof. apply normM_den. Qed.
Definition NBN : N := 484302324.
Definition NWN : N := Wstar.
Definition try_L0B (c : rcfg) : option (rcfg * N) :=
  match c with
  | (C, LL, S1, RR) =>
    if runs_eqb LL LL0 then
    match strip preB RR with
    | Some ((S0, g) :: Rr) =>
      if (NBN <=? g)%N then Some ((C, LL0, S1, preA ++ pushm S0 (g - NBN) Rr), 0%N)
      else None
    | _ => None
    end
    else None
  | _ => None
  end.
Definition outAO (g : N) (Rr : list run) : list run :=
  preB ++ normM ((S0, NBN + gD + 4)%N :: rle_cells Dw) ++ pushm S0 (g - NWN - 4) Rr.
Definition try_L0A (c : rcfg) : option (rcfg * N) :=
  match c with
  | (C, LL, S1, RR) =>
    if runs_eqb LL LL0 then
    match strip preA RR with
    | Some ((S0, g) :: Rr) =>
      if (NWN + 4 <=? g)%N then Some ((C, LL0, S1, outAO g Rr), 0%N) else None
    | _ => None
    end
    else None
  | _ => None
  end.
Definition try_L0 (c : rcfg) : option (rcfg * N) :=
  match try_L0B c with Some r => Some r | None => try_L0A c end.
Lemma LB_of_progress c c' : c -[tm]->+ c' -> LB c c' 0.
Proof.
  intro H. apply progress_evstep in H. apply multistep_evstep_iff in H. destruct H as [t Ht].
  exists t. split; [lia|exact Ht].
Qed.
Lemma Barr0_eq v : Barr0 v = (C, (den LL0 0inf, S1, den (pre0 ++ RR0B) v)).
Proof. unfold Barr0. rewrite lm_out_LL0. rewrite denoteF_eq. reflexivity. Qed.
Lemma L0B_run g Rr : (NBN <= g)%N ->
  denote (C, LL0, S1, preB ++ (S0, g) :: Rr) -[tm]->+
  denote (C, LL0, S1, preA ++ pushm S0 (g - NBN) Rr).
Proof.
  intro Hg. pose proof (level0_B ([S0]^^(N.to_nat (g - NBN)) *> den Rr 0inf)) as H.
  unfold Barr0, Aarr in H. rewrite !lm_out_LL0, !denoteF_eq in H. rewrite !denote_eq.
  rewrite !den_app, den_preB, den_preA, pushm_den.
  repeat rewrite den_app in H. repeat rewrite den_app.
  cbn [den] in H |- *. rewrite app_lpow_add in H.
  replace (NB + N.to_nat (g - NBN)) with (N.to_nat g) in H by (unfold NB, NBN in *; lia).
  exact H.
Qed.
Lemma L0A_run g Rr : (NWN + 4 <= g)%N ->
  denote (C, LL0, S1, preA ++ (S0, g) :: Rr) -[tm]->+ denote (C, LL0, S1, outAO g Rr).
Proof.
  intro Hg. pose proof (level0_AO ([S0]^^(N.to_nat (g - NWN - 4)) *> den Rr 0inf)) as H.
  unfold Barr0, Aarr in H. rewrite !lm_out_LL0, !denoteF_eq in H. rewrite !denote_eq. unfold outAO.
  rewrite !den_app, den_preB, den_preA, normM_den, pushm_den.
  repeat rewrite den_app in H. repeat rewrite den_app.
  cbn [den] in H |- *. repeat rewrite den_app. rewrite rle_cells_den.
  rewrite app_lpow_add in H.
  replace (NW + 4 + N.to_nat (g - NWN - 4)) with (N.to_nat g) in H by (unfold NW, NWN in *; lia).
  replace (N.to_nat (NBN + gD + 4)) with (NB + (gDn + 4)) by (unfold NB, NBN, gDn; lia).
  rewrite <- app_lpow_add. unfold Dw in H |- *. rewrite !Str_app_assoc. exact H.
Qed.
Theorem try_L0_sound c c' k : try_L0 c = Some (c', k) -> LB (denote c) (denote c') k.
Proof.
  unfold try_L0. destruct (try_L0B c) as [[c1 k1]|] eqn:EB.
  - intro H. apply Some_pair_inj in H. destruct H as [<- <-]. revert EB.
    destruct c as [[[q LL] s] RR]. destruct q, s; cbn [try_L0B]; try discriminate.
    destruct (runs_eqb LL LL0) eqn:EL; [|discriminate]. apply runs_eqb_eq in EL. subst LL.
    destruct (strip preB RR) as [[|[[] g] Rr]|] eqn:E; try discriminate.
    destruct (N.leb_spec NBN g) as [Hg|]; [|discriminate].
    intro H. apply Some_pair_inj in H. destruct H as [<- <-].
    apply strip_spec in E. subst RR. apply LB_of_progress, L0B_run, Hg.
  - destruct c as [[[q LL] s] RR]. destruct q, s; cbn [try_L0A]; try discriminate.
    destruct (runs_eqb LL LL0) eqn:EL; [|discriminate]. apply runs_eqb_eq in EL. subst LL.
    destruct (strip preA RR) as [[|[[] g] Rr]|] eqn:E; try discriminate.
    destruct (N.leb_spec (NWN + 4) g) as [Hg|]; [|discriminate].
    intro H. apply Some_pair_inj in H. destruct H as [<- <-].
    apply strip_spec in E. subst RR. apply LB_of_progress, L0A_run, Hg.
Qed.
End lin3s2_level0.

Module lin3s3_ret.
Import lin3r_rules lin3r_round lin3b2_rle lin3b2_sim lin3d1_cycle lin3d24_leftend lin3d38_level0 lin3s2_level0.
Fixpoint stackN (Tk : list N) : list run :=
  match Tk with [] => [] | t :: Tk' => (S0, 1%N) :: (S1, t) :: stackN Tk' end.
Lemma stackN_den Tk L r : den (stackN Tk ++ L) r = ls (den L r) (map N.to_nat Tk).
Proof.
  induction Tk as [|t Tk IH]; [reflexivity|]. cbn [stackN app den map ls]. rewrite IH. reflexivity.
Qed.
Definition KAR : list run := stackN KA_N.
Lemma KAR_den r : den KAR r = ls r KA.
Proof. unfold KAR. pose proof (stackN_den KA_N [] r) as H. rewrite app_nil_r in H. exact H. Qed.
Fixpoint parseTop (fuel : nat) (LL : list run) : option (list N) :=
  if runs_eqb LL KAR then Some [] else
  match fuel with
  | O => None
  | S f =>
    match LL with
    | (S0, o) :: (S1, t) :: L' =>
      if (N.eqb o 1 && N.leb 2 t)%bool then
        match parseTop f L' with Some Tk => Some (t :: Tk) | None => None end
      else None
    | _ => None
    end
  end.
Lemma parseTop_spec fuel : forall LL Tk, parseTop fuel LL = Some Tk ->
  LL = stackN Tk ++ KAR /\ Forall (le 2) (map N.to_nat Tk).
Proof.
  induction fuel as [|f IH]; intros LL Tk H; cbn [parseTop] in H.
  - destruct (runs_eqb LL KAR) eqn:E; [|discriminate]. injection H as <-.
    apply runs_eqb_eq in E. subst. split; [reflexivity|constructor].
  - destruct (runs_eqb LL KAR) eqn:E.
    + injection H as <-. apply runs_eqb_eq in E. subst. split; [reflexivity|constructor].
    + destruct LL as [|[[] o] [|[[] t] L']]; try discriminate.
      destruct (N.eqb o 1 && N.leb 2 t)%bool eqn:E2; [|discriminate].
      apply andb_prop in E2 as [E2 E3]. apply N.eqb_eq in E2. apply N.leb_le in E3. subst o.
      destruct (parseTop f L') as [Tk'|] eqn:E4; [|discriminate]. injection H as <-.
      destruct (IH _ _ E4) as [-> HF]. split; [reflexivity|]. cbn [map]. constructor; [lia|exact HF].
Qed.
Fixpoint retV (Tk : list N) (V : list run) : list run :=
  match Tk with
  | [] => V
  | t :: Tk' => retV Tk' (pushm S0 (t - 2) (pushm S1 3 V))
  end.
Lemma rs_tl0_wstep (t : nat) W r : 2 <= t -> lin3w_wipe.startsPO' W = true ->
  rs (tl0 (wstep t W)) r = [0]^^(t - 2) *> [1;1;1] *> rs (tl0 W) r.
Proof.
  intros Ht HW. unfold wstep. destruct (t - 2) as [|m] eqn:Em.
  - cbn [repeat app tl0 rs rc lpow Str_app]. reflexivity.
  - cbn [repeat app tl0]. rewrite rs_repP. cbn [rs rc].
    change ([0; 1; 1; 1] *> rs (tl0 W) r) with ([0]^^1 *> [1; 1; 1] *> rs (tl0 W) r).
    rewrite app_lpow_add. rewrite Nat.add_1_r. reflexivity.
Qed.
Lemma retV_den Tk : forall W V r, Forall (le 2) (map N.to_nat Tk) -> lin3w_wipe.startsPO' W = true ->
  rs (tl0 W) r = den V 0inf ->
  rs (tl0 (lin3w_episodes.fw (map N.to_nat Tk) W)) r = den (retV Tk V) 0inf.
Proof.
  induction Tk as [|t Tk IH]; intros W V r HF HW HV; [exact HV|].
  inversion HF as [|x y Ht HF']; subst.
  cbn [map retV]. change (lin3w_episodes.fw (N.to_nat t :: map N.to_nat Tk) W)
    with (lin3w_episodes.fw (map N.to_nat Tk) (wstep (N.to_nat t) W)).
  apply IH; [exact HF'| |].
  - unfold wstep. destruct (N.to_nat t - 2); reflexivity.
  - rewrite rs_tl0_wstep by assumption. rewrite !pushm_den, HV.
    replace (N.to_nat (t - 2)) with (N.to_nat t - 2) by lia. reflexivity.
Qed.
Lemma ls_app3 l (K1 K2 : list nat) : ls l (K1 ++ K2) = ls (ls l K2) K1.
Proof. induction K1 as [|t K1 IH]; [reflexivity|]. cbn [app ls]. rewrite IH. reflexivity. Qed.
Lemma ret_run Tk a Rr : Forall (le 2) (map N.to_nat Tk) -> (2 <= a)%N ->
  denote (C, stackN Tk ++ KAR, S1, (S0, a) :: Rr) -[tm]->+
  denote (C, LL0, S1, preB ++ retV Tk (pushm S0 (a - 2) Rr)).
Proof.
  intros HF Ha.
  set (r := den (pushm S0 (a - 2) Rr) 0inf).
  pose proof (leftend_ret_frame (map N.to_nat Tk) [Tp] r HF eq_refl) as H.
  assert (E1 : denote (C, stackN Tk ++ KAR, S1, (S0, a) :: Rr) =
               lin3w_wipe.CHr 0inf (map N.to_nat Tk ++ KA) [Tp] r).
  { rewrite denote_eq, stackN_den, KAR_den. unfold lin3w_wipe.CHr. rewrite ls_app3.
    unfold r. rewrite pushm_den. cbn [den rs rc].
    replace (N.to_nat a) with (2 + N.to_nat (a - 2)) by lia. rewrite <- app_lpow_add.
    reflexivity. }
  rewrite E1. eapply progress_evstep_trans; [exact H|].
  rewrite Barr0_eq, denote_eq.
  pose proof den_preB as HPB. revert HPB.
  generalize preB (pre0 ++ RR0B) (den LL0 0inf). intros PB P0 L0 HPB.
  rewrite den_app, HPB.
  rewrite (retV_den Tk [Tp] (pushm S0 (a - 2) Rr) r HF eq_refl) by (cbn [tl0 rs]; reflexivity).
  apply evstep_refl.
Qed.
End lin3s3_ret.

Module lin3s3_fdesc.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3b2_sim lin3b2_fast lin3e0_sim7 lin3c1_entry lin3s3_ret.
Theorem fstep q T s n G l0 r Y' T' c : T = tE \/ T = t1 -> 2 <= q -> s <= 2 * Lp q ->
  roundT (enc (phiO (q - 1) (2 * Lp (q - 1) - 1))) T = Some (Y', T', c) ->
  usedF (FO q T) s s + usedEnd (FO q T) + c <= G ->
  Y' = enc (phiO (q - 1) (2 * Lp (q - 1) - 2)) /\ T' = T /\
  cfgR l0 n (enc (phiO q s)) (tc T *> [S0]^^G *> r) -[tm]->*
  cfgR (ls l0 [2; 6 + 3 * s + n]) 2 (enc (phiO (q - 1) (2 * Lp (q - 1) - 2)))
       (tc T *> [S0]^^(G - (usedF (FO q T) s s + usedEnd (FO q T) + c)) *> r).
Proof.
  intros HT Hq Hs HR HG.
  set (p := q - 1). assert (Eq : q = S p) by (unfold p; lia). rewrite Eq in *.
  replace (S p - 1) with p in * by lia. fold p in HR.
  assert (Hp : 1 <= p) by lia. pose proof (Lp_ge5 p Hp) as H5.
  destruct (conjO p (2 * Lp p - 1) T HT ltac:(lia)) as [c0 Hc0].
  replace (2 * Lp p - 1 - 1) with (2 * Lp p - 2) in Hc0 by lia.
  rewrite HR in Hc0. injection Hc0 as EY ET Ec. subst Y' T' c0.
  split; [reflexivity|]. split; [reflexivity|].
  set (b := usedF (FO (S p) T) s s + usedEnd (FO (S p) T) + c) in *.
  set (g := G - b).
  assert (EG : G = usedF (FO (S p) T) s s + usedEnd (FO (S p) T) + (c + g)) by (unfold g, b in *; lia).
  rewrite EG.
  assert (HF : famOK (FO (S p) T)) by (cbn; exact HT).
  destruct (phi_life_end (FO (S p) T) s (c + g) l0 n r HF ltac:(cbn [maxS]; exact Hs)) as (t1 & _ & H1).
  cbn [phiF endF fst snd] in H1.
  destruct (shed_out_split p) as (Y & HY1 & HY2).
  rewrite <- HY2 in HR.
  pose proof (shedT_sound l0 (3 * S s + n) Y _ T T c ([S0]^^g *> r) HR) as H2.
  eapply evstep_trans; [apply (without_counter _ _ _ _ H1)|].
  rewrite zeros_add, HY1. apply progress_evstep in H2.
  rewrite lin3d26_debris.shed_base_ls in H2.
  replace (3 + (3 * S s + n)) with (6 + 3 * s + n) in H2 by lia.
  replace (G - b) with g by reflexivity. exact H2.
Qed.
Definition phiOF (q : nat) (x : N) : list nat := lin3e1b_fastphi2.phiONW2 q x.
Lemma phiOF_eq q x : phiOF q (N.of_nat x) = phiO q x.
Proof.
  unfold phiOF. pose proof (lin3e1b_fastphi2.phiFNW2_eq (FO q tE) (N.of_nat x)) as E.
  rewrite phiFN_eq in E. cbn [lin3e1b_fastphi2.phiFNW2 phiF] in E. injection E as E. exact E.
Qed.
Definition usedEndF (q : nat) (T : tailT) : nat :=
  cdiff (enc (phiOF q 0)) T (enc (1 :: 0 :: dg (blkFast q (lin3e0_fastphi.LpF q - 1)) ++ [0])%nat) T.
Lemma usedEndF_eq q T : usedEndF q T = usedEnd (FO q T).
Proof.
  unfold usedEndF, usedEnd. cbn [phiF endF fst snd].
  change 0%N with (N.of_nat 0). rewrite phiOF_eq.
  rewrite blkFast_eq, lin3e0_fastphi.LpF_eq, LpN_eq. pose proof (Lp_pos q).
  replace (N.of_nat (Lp q) - 1)%N with (N.of_nat (Lp q - 1)) by lia. rewrite blkN_eq. reflexivity.
Qed.
Definition flevel (q : nat) (T : tailT) (s G : N) : option N :=
  match roundT (enc (phiOF (q - 1) (2 * lin3e0_fastphi.LpF (q - 1) - 1))) T with
  | Some (_, _, c) =>
    let b := (usedFN (FO q T) s s + N.of_nat (usedEndF q T) + N.of_nat c)%N in
    if (b <=? G)%N then Some b else None
  | None => None
  end.
Lemma flevel_spec q T s G b l0 n r : T = tE \/ T = t1 -> 2 <= q -> (s <= 2 * LpN q)%N ->
  flevel q T s G = Some b -> (b <= G)%N /\
  cfgR l0 n (enc (phiO q (N.to_nat s))) (tc T *> [S0]^^(N.to_nat G) *> r) -[tm]->*
  cfgR (ls l0 [2; 6 + 3 * N.to_nat s + n]) 2 (enc (phiO (q - 1) (2 * Lp (q - 1) - 2)))
       (tc T *> [S0]^^(N.to_nat (G - b)) *> r).
Proof.
  intros HT Hq Hs H. unfold flevel in H.
  pose proof (Lp_pos (q - 1)) as HL.
  assert (EX : phiOF (q - 1) (2 * lin3e0_fastphi.LpF (q - 1) - 1) = phiO (q - 1) (2 * Lp (q - 1) - 1)).
  { rewrite lin3e0_fastphi.LpF_eq, LpN_eq.
    replace (2 * N.of_nat (Lp (q - 1)) - 1)%N with (N.of_nat (2 * Lp (q - 1) - 1)) by lia. apply phiOF_eq. }
  rewrite EX in H.
  destruct (roundT (enc (phiO (q - 1) (2 * Lp (q - 1) - 1))) T) as [[[Y' T'] c]|] eqn:ER; [|discriminate].
  destruct (N.leb_spec (usedFN (FO q T) s s + N.of_nat (usedEndF q T) + N.of_nat c) G) as [Hb|]; [|discriminate].
  injection H as <-. split; [exact Hb|].
  rewrite LpN_eq in Hs.
  pose proof (usedFN_eq (FO q T) (N.to_nat s) (N.to_nat s)) as EU. rewrite N2Nat.id in EU.
  rewrite EU, usedEndF_eq in Hb |- *.
  destruct (fstep q T (N.to_nat s) n (N.to_nat G) l0 r Y' T' c HT Hq ltac:(lia) ER ltac:(lia)) as (_ & _ & Hrun).
  replace (N.to_nat (G - (N.of_nat (usedF (FO q T) (N.to_nat s) (N.to_nat s)) + N.of_nat (usedEnd (FO q T)) + N.of_nat c)))
    with (N.to_nat G - (usedF (FO q T) (N.to_nat s) (N.to_nat s) + usedEnd (FO q T) + c)) by lia.
  exact Hrun.
Qed.
Fixpoint fdesc (fuel q : nat) (T : tailT) (s n G : N) (acc : list N) : nat * N * N * N * list N :=
  match fuel with
  | O => (q, s, n, G, acc)
  | S f =>
    if Nat.leb 2 q then
      match flevel q T s G with
      | Some b => fdesc f (q - 1) T (2 * lin3e0_fastphi.LpF (q - 1) - 2)%N 2%N (G - b)%N
                        (2%N :: (6 + 3 * s + n)%N :: acc)
      | None => (q, s, n, G, acc)
      end
    else (q, s, n, G, acc)
  end.
Theorem fdesc_sound fuel : forall q T s n G acc q' s' n' G' acc' l0 r, T = tE \/ T = t1 -> 1 <= q ->
  (s <= 2 * LpN q)%N ->
  fdesc fuel q T s n G acc = (q', s', n', G', acc') ->
  cfgR (ls l0 (map N.to_nat acc)) (N.to_nat n) (enc (phiO q (N.to_nat s))) (tc T *> [S0]^^(N.to_nat G) *> r) -[tm]->*
  cfgR (ls l0 (map N.to_nat acc')) (N.to_nat n') (enc (phiO q' (N.to_nat s'))) (tc T *> [S0]^^(N.to_nat G') *> r).
Proof.
  induction fuel as [|f IH]; intros q T s n G acc q' s' n' G' acc' l0 r HT Hq Hs H; cbn [fdesc] in H.
  - injection H as <- <- <- <- <-. apply evstep_refl.
  - destruct (Nat.leb_spec 2 q) as [H2|H2]; [|injection H as <- <- <- <- <-; apply evstep_refl].
    destruct (flevel q T s G) as [b|] eqn:EF; [|injection H as <- <- <- <- <-; apply evstep_refl].
    destruct (flevel_spec q T s G b (ls l0 (map N.to_nat acc)) (N.to_nat n) r HT H2 Hs EF) as [Hb Hrun].
    eapply evstep_trans; [exact Hrun|].
    pose proof (Lp_pos (q - 1)) as HL.
    assert (ES : N.to_nat (2 * lin3e0_fastphi.LpF (q - 1) - 2) = 2 * Lp (q - 1) - 2)
      by (rewrite lin3e0_fastphi.LpF_eq, LpN_eq; lia).
    specialize (IH (q - 1) T (2 * lin3e0_fastphi.LpF (q - 1) - 2)%N 2%N (G - b)%N (2%N :: (6 + 3 * s + n)%N :: acc) q' s' n' G' acc' l0 r HT ltac:(lia)
                  ltac:(rewrite lin3e0_fastphi.LpF_eq; lia) H).
    rewrite ES in IH. cbn [map] in IH.
    replace (N.to_nat (6 + 3 * s + n)) with (6 + 3 * N.to_nat s + N.to_nat n) in IH by lia.
    change (N.to_nat 2) with 2 in IH. exact IH.
Qed.
Definition fdesc_out (n : N) (L0 : list run) (Dg : list nat) (T : tailT) (G : N) (Rt : option (list run))
  : option (rcfg * N) :=
  match decodeW Dg T with
  | Some (FO q Tq, s) =>
    if (Nat.leb 2 q && N.leb s (2 * LpN q) && list_nat_eqb Dg (phiOF q s))%bool then
      match fdesc q q T s n G [] with
      | (q', s', n', G', acc') =>
        if Nat.ltb q' q then
          Some (lm_out (stackN acc' ++ L0) n' (enc (phiOF q' s')) T
                  (match Rt with Some Rr => pushn S0 G' Rr | None => [] end), 0%N)
        else None
      end
    else None
  | _ => None
  end.
Definition try_fdesc (c : rcfg) : option (rcfg * N) :=
  match c with
  | (C, LL, S1, RR) =>
    match left_split LL with
    | Some (n, L0) =>
      match parse7 RR with
      | Some (Dg, T) =>
        if (tail_eqb T tE || tail_eqb T t1)%bool then
        match strip (rle_cells (S0 :: flat (enc Dg) ++ tc T)) RR with
        | Some ((S0, G) :: Rt) => fdesc_out n L0 Dg T G (Some Rt)
        | Some [] => fdesc_out n L0 Dg T (N.shiftl 1 (N.of_nat (2 * length Dg + 8))) None
        | _ => None
        end
        else None
      | None => None
      end
    | None => None
    end
  | _ => None
  end.
Lemma fdesc_bounds fuel : forall q T s n G acc q' s' n' G' acc', 1 <= q -> (s <= 2 * LpN q)%N ->
  fdesc fuel q T s n G acc = (q', s', n', G', acc') -> 1 <= q' /\ (s' <= 2 * LpN q')%N.
Proof.
  induction fuel as [|f IH]; intros q T s n G acc q' s' n' G' acc' Hq Hs H; cbn [fdesc] in H.
  - injection H as <- <- <- <- <-. split; assumption.
  - destruct (Nat.leb_spec 2 q); [|injection H as <- <- <- <- <-; split; assumption].
    destruct (flevel q T s G) as [b|]; [|injection H as <- <- <- <- <-; split; assumption].
    apply (IH (q - 1) T (2 * lin3e0_fastphi.LpF (q - 1) - 2)%N 2%N (G - b)%N _ _ _ _ _ _ ltac:(lia)
             ltac:(rewrite lin3e0_fastphi.LpF_eq; lia) H).
Qed.
Lemma fdesc_out_sound n L0 Dg T G Rt c' k R0 : T = tE \/ T = t1 ->
  fdesc_out n L0 Dg T G Rt = Some (c', k) ->
  den R0 0inf = [S0]^^(N.to_nat G) *> den (match Rt with Some Rr => Rr | None => [] end) 0inf ->
  LB (cfgR (den L0 0inf) (N.to_nat n) (enc Dg) (tc T *> den R0 0inf)) (denote c') k.
Proof.
  intros HT H HR0. unfold fdesc_out in H.
  destruct (decodeW Dg T) as [[[q Tq|q Tq|q|q] s]|]; try discriminate.
  destruct (Nat.leb 2 q && N.leb s (2 * LpN q) && list_nat_eqb Dg (phiOF q s))%bool eqn:EC; [|discriminate].
  apply andb_prop in EC as [EC E5]. apply andb_prop in EC as [E3 E4].
  apply Nat.leb_le in E3. apply N.leb_le in E4. apply list_nat_eqb_eq in E5.
  destruct (fdesc q q T s n G []) as [[[[q' s'] n'] G'] acc'] eqn:ED.
  destruct (Nat.ltb q' q); [|discriminate].
  apply Some_pair_inj in H. destruct H as [<- <-].
  rewrite lm_out_den. rewrite stackN_den. rewrite HR0.
  destruct (fdesc_bounds q q T s n G [] q' s' n' G' acc' ltac:(lia) E4 ED) as [Hq' Hs'].
  pose proof (fdesc_sound q q T s n G [] q' s' n' G' acc' (den L0 0inf)
                (den (match Rt with Some Rr => Rr | None => [] end) 0inf) HT ltac:(lia) E4 ED) as R.
  cbn [map ls] in R.
  rewrite E5. rewrite <- (N2Nat.id s), phiOF_eq. rewrite <- (N2Nat.id s'), phiOF_eq.
  apply multistep_evstep_iff in R. destruct R as [t Ht]. exists t. split; [lia|].
  destruct Rt as [Rr|].
  - rewrite pushn_den. exact Ht.
  - cbn [den] in Ht |- *. rewrite !zeros_inf in Ht |- *. rewrite (zeros_inf (N.to_nat G')) in Ht. exact Ht.
Qed.
Theorem try_fdesc_sound c c' k : try_fdesc c = Some (c', k) -> LB (denote c) (denote c') k.
Proof.
  destruct c as [[[q0 LL] sy] RR]. destruct q0, sy; cbn [try_fdesc]; try discriminate.
  destruct (left_split LL) as [[n L0]|] eqn:E1; [|discriminate].
  destruct (parse7 RR) as [[Dg T]|]; [|discriminate].
  destruct (tail_eqb T tE || tail_eqb T t1)%bool eqn:ET; [|discriminate].
  assert (HT : T = tE \/ T = t1).
  { apply orb_prop in ET as [E|E]; apply tail_eqb_eq in E; [left|right]; exact E. }
  destruct (strip (rle_cells (S0 :: flat (enc Dg) ++ tc T)) RR) as [R'|] eqn:E2; [|discriminate].
  assert (Hx : forall a b c2 k2, a = b -> LB b c2 k2 -> LB a c2 k2) by (intros a0 b0 c2 k2 ->; exact (fun h => h)).
  intro H. apply (Hx _ _ _ _ (lm_in LL RR n L0 (enc Dg) T R' E1 E2)).
  destruct R' as [|[[] G] Rt]; try discriminate.
  - apply (fdesc_out_sound n L0 Dg T _ None c' k [] HT H). cbn [den]. rewrite zeros_inf. reflexivity.
  - apply (fdesc_out_sound n L0 Dg T G (Some Rt) c' k _ HT H). reflexivity.
Qed.
End lin3s3_fdesc.

Module lin3e0_sim.
Import Individual62 ES_v3 lin3b1_jump lin3b2_rle lin3b2_sim List Arith Lia NArith PArith Bool ListNotations.
Definition run_eqb (x y : run) : bool := sym_eqb (fst x) (fst y) && N.eqb (snd x) (snd y).
Fixpoint runs_eqb (a b : list run) : bool :=
  match a, b with
  | [], [] => true
  | x :: a', y :: b' => run_eqb x y && runs_eqb a' b'
  | _, _ => false
  end.
Lemma LB_trans c1 c2 c3 a b : LB c1 c2 a -> LB c2 c3 b -> LB c1 c3 (a + b).
Proof.
  intros (t1 & H1 & E1) (t2 & H2 & E2). exists (t1 + t2). split; [lia|].
  eapply multistep_trans; eassumption.
Qed.
End lin3e0_sim.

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

Module lin3e1b_sim9.
Import Individual62 ES_v3 lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3b2_sim lin3b2_shift lin3b2_walk lin3b2_fast lin3e0_sim
 lin3e0_fastphi lin3e0_sim7 lin3e1b_fastphi2 lin3e1b_sim8 List Arith Lia NArith PArith Bool ListNotations.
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
    match walk_move c with
    | Some r => Some r
    | None => if is_wc c then macro c else
              match shift c with Some r => Some r | None => macro c end
    end
  end.
Lemma move9_sound c c' k : move9 c = Some (c', k) -> LB (denote c) (denote c') k.
Proof.
  unfold move9. destruct (at_lm9 c) as [[c1 k1]|] eqn:E.
  - intro H. apply Some_pair_inj in H. destruct H as [<- <-]. apply at_lm9_sound. exact E.
  - destruct (walk_move c) as [[c1 k1]|] eqn:EW.
    + intro H. apply Some_pair_inj in H. destruct H as [<- <-]. apply walk_move_sound. exact EW.
    + destruct (is_wc c).
      * intro H. exists (N.to_nat k). split; [lia|]. apply macro_sound. exact H.
      * destruct (shift c) as [[c2 k2]|] eqn:E2.
        -- intro H. apply Some_pair_inj in H. destruct H as [<- <-].
           exists (N.to_nat k2). split; [lia|]. apply shift_sound. exact E2.
        -- intro H. exists (N.to_nat k). split; [lia|]. apply macro_sound. exact H.
Qed.
End lin3e1b_sim9.

Module lin3s4_sim.
Import lin3b2_rle lin3b2_sim lin3e1b_sim9.
Definition mac := rcfg -> option (rcfg * N).
Definition MSound (f : mac) : Prop := forall c c' k, f c = Some (c', k) -> LB (denote c) (denote c') k.
End lin3s4_sim.

Module lin3s3_walk.
Import lin3b2_rle lin3s3_ret.
Fixpoint parseToks (fuel : nat) (LL : list run) : list N * list run :=
  match fuel with
  | O => ([], LL)
  | S f =>
    match LL with
    | (S0, o) :: (S1, t) :: L' =>
      if (N.eqb o 1 && N.leb 2 t)%bool then let '(Tk, Lr) := parseToks f L' in (t :: Tk, Lr) else ([], LL)
    | _ => ([], LL)
    end
  end.
Lemma parseToks_spec fuel : forall LL Tk Lr, parseToks fuel LL = (Tk, Lr) ->
  LL = stackN Tk ++ Lr /\ Forall (le 2) (map N.to_nat Tk).
Proof.
  induction fuel as [|f IH]; intros LL Tk Lr H; cbn [parseToks] in H.
  - injection H as <- <-. split; [reflexivity|constructor].
  - destruct LL as [|[[] o] [|[[] t] L']]; try (injection H as <- <-; split; [reflexivity|constructor]).
    destruct (N.eqb o 1 && N.leb 2 t)%bool eqn:E; [|injection H as <- <-; split; [reflexivity|constructor]].
    apply andb_prop in E as [E1 E2]. apply N.eqb_eq in E1. apply N.leb_le in E2. subst o.
    destruct (parseToks f L') as [Tk' Lr'] eqn:E3. injection H as <- <-.
    destruct (IH _ _ _ E3) as [-> HF]. split; [reflexivity|]. cbn [map]. constructor; [lia|exact HF].
Qed.
Lemma walk2_all K W : Forall (le 2) K -> lin3w_wipe.walk2 K W = ([], lin3w_episodes.fw K W).
Proof.
  revert W. induction K as [|t K IH]; intros W HF; [reflexivity|].
  inversion HF as [|x y Ht HF']; subst. cbn [lin3w_wipe.walk2].
  replace (2 <=? t) with true by (symmetry; apply Nat.leb_le; exact Ht). apply IH, HF'.
Qed.
End lin3s3_walk.

Module lin3r2_halt.
Import lin3r_rules.
Definition Dpat (c : Q * tape) : Prop :=
  exists l r, c = (D, (l, S1, Cons S0 (Cons S1 (Cons S0 r)))).
Lemma Dpat_halts : forall l r,
  halts_in tm (D, (l, S1, Cons S0 (Cons S1 (Cons S0 r)))) 3.
Proof.
  intros l r. eexists. split.
  - eapply multistep_S; [eapply step_right; reflexivity|]. cbn.
    eapply multistep_S; [eapply step_right; reflexivity|]. cbn.
    eapply multistep_S; [eapply step_right; reflexivity|]. cbn.
    apply multistep_0.
  - reflexivity.
Qed.
End lin3r2_halt.

Module lin3r6_sym.
Import lin3r_rules lin3r_round lin3b2_rle lin3s3_ret lin3s3_walk lin3r2_halt.
Record env := mkEnv { ex : nat -> N; eG : nat -> list N; eT : nat -> list N }.
Definition trainToks (G : list N) : list N := flat_map (fun g => [2%N; g]) G.
Definition img1 (t : nat) (r : side) : side := [0]^^(t - 2) *> [1;1;1] *> r.
Fixpoint imgS (K : list nat) (r : side) : side :=
  match K with [] => r | t :: K' => imgS K' (img1 t r) end.
Fixpoint imgR (H : list N) (d : N) (r : side) : side :=
  match H with [] => r | h :: H' => [0]^^(N.to_nat (h - 2 - d)) *> [1]^^6 *> imgR H' 0 r end.
Record bnds := mkB { bx : list (nat * N); bg : list (nat * N); bt : list nat }.
Definition wfE (Bd : bnds) (e : env) : Prop :=
  Forall (fun p => (snd p <= ex e (fst p))%N) (bx Bd) /\
  Forall (fun p => eG e (fst p) <> [] /\ Forall (fun g => (snd p <= g)%N) (eG e (fst p))) (bg Bd) /\
  Forall (fun v => Forall (fun t => (2 <= t)%N) (eT e v)) (bt Bd).
Fixpoint lookupB (LI : list (nat * N)) (v : nat) : option N :=
  match LI with [] => None | (w, b) :: LI' => if Nat.eqb w v then Some b else lookupB LI' v end.
Lemma lookupB_In LI v b : lookupB LI v = Some b -> In (v, b) LI.
Proof.
  induction LI as [|[w c] LI IH]; cbn [lookupB]; [discriminate|].
  destruct (Nat.eqb_spec w v) as [->|]; intro H; [injection H as ->; left; reflexivity|right; auto].
Qed.
Lemma wf_x Bd e v b : wfE Bd e -> lookupB (bx Bd) v = Some b -> (b <= ex e v)%N.
Proof.
  intros [H _] Hl. apply lookupB_In in Hl. rewrite Forall_forall in H. exact (H _ Hl).
Qed.
Lemma wf_g Bd e v b : wfE Bd e -> lookupB (bg Bd) v = Some b -> eG e v <> [] /\ Forall (fun g => (b <= g)%N) (eG e v).
Proof.
  intros [_ [H _]] Hl. apply lookupB_In in Hl. rewrite Forall_forall in H. exact (H _ Hl).
Qed.
Lemma wf_t Bd e v : wfE Bd e -> existsb (Nat.eqb v) (bt Bd) = true -> Forall (fun t => (2 <= t)%N) (eT e v).
Proof.
  intros [_ [_ H]] Hl. apply existsb_exists in Hl. destruct Hl as [w [Hw Ew]].
  apply Nat.eqb_eq in Ew. subst w. rewrite Forall_forall in H. exact (H _ Hw).
Qed.
Lemma lpow2 (b : Sym) n (r : side) : 2 <= n -> [b]^^n *> r = [b; b] *> [b]^^(n - 2) *> r.
Proof. intro H. replace n with (S (S (n - 2))) at 1 by lia. reflexivity. Qed.
Lemma imgR_peek H d r lb : H <> [] -> Forall (fun g => (lb <= g)%N) H -> (d + 7 <= lb)%N ->
  imgR H d r = [S0; S0] *> imgR H (d + 2) r.
Proof.
  intros HH HF Hd. destruct H as [|h H']; [congruence|]. inversion HF; subst. cbn [imgR].
  rewrite (lpow2 S0 (N.to_nat (h - 2 - d))) by lia.
  replace (N.to_nat (h - 2 - d) - 2) with (N.to_nat (h - 2 - (d + 2))) by lia. reflexivity.
Qed.
Lemma imgS_app Ai Bd r : imgS (Ai ++ Bd) r = imgS Bd (imgS Ai r).
Proof. revert r. induction Ai as [|t Ai IH]; intro r; [reflexivity|]. cbn [app imgS]. apply IH. Qed.
Lemma rs_tl0_fw K : forall W r, Forall (le 2) K -> lin3w_wipe.startsPO' W = true ->
  rs (tl0 (lin3w_episodes.fw K W)) r = imgS K (rs (tl0 W) r).
Proof.
  induction K as [|t K IH]; intros W r HF HW; [reflexivity|].
  inversion HF as [|x y Ht HF']; subst.
  change (lin3w_episodes.fw (t :: K) W) with (lin3w_episodes.fw K (lin3r_round.wstep t W)).
  rewrite IH; [|exact HF'|unfold lin3r_round.wstep; destruct (t - 2); reflexivity].
  cbn [imgS]. f_equal. rewrite rs_tl0_wstep by assumption. reflexivity.
Qed.
Lemma walk_sym K l r : Forall (le 2) K ->
  (C, (ls l K, S1, S0 >> S0 >> r)) -[tm]->* (C, (l, S1, S0 >> S0 >> imgS K r)).
Proof.
  intro HF.
  pose proof (lin3w_wipe.walk2_sound K [Tp] l r eq_refl) as H.
  rewrite walk2_all in H by exact HF. cbn [fst snd] in H.
  unfold lin3w_wipe.CHr in H. cbn [ls rs rc Str_app] in H.
  rewrite (lin3w_wipe.rs_tl0r _ r (lin3d38_level0.startsPO'_fw K [Tp] eq_refl)) in H.
  rewrite (rs_tl0_fw K [Tp] r HF eq_refl) in H. cbn [tl0 rs] in H. exact H.
Qed.
Lemma ls_cons1 l t K : ls l (t :: K) = [S0] *> [S1]^^t *> ls l K.
Proof.
  pose proof (stackN_den [N.of_nat t] [] (ls l K)) as H. cbn [stackN app den map] in H.
  rewrite Nat2N.id in H. cbn [ls] in H |- *. rewrite <- H. reflexivity.
Qed.
Lemma ls_app6 l Ai Bd : ls l (Ai ++ Bd) = ls (ls l Bd) Ai.
Proof. induction Ai as [|t Ai IH]; cbn [ls app]; [reflexivity|]. rewrite IH. reflexivity. Qed.
Lemma imgS_train G r : imgS (map N.to_nat (trainToks G)) r = imgR (rev G) 0 r.
Proof.
  induction G as [|g G IH] using rev_ind; [reflexivity|].
  unfold trainToks. rewrite flat_map_app, map_app, imgS_app. fold (trainToks G). rewrite IH.
  rewrite rev_app_distr. cbn [rev app flat_map map imgS imgR img1].
  replace (N.to_nat (g - 2 - 0)) with (N.to_nat g - 2) by lia.
  reflexivity.
Qed.
Lemma run_noDpat c n c' c'' : c -[tm]->> n / c' -> c' -[tm]->> 4 / c'' ->
  forall i ci, i <= n -> c -[tm]->> i / ci -> ~ Dpat ci.
Proof.
  intros Hn H4 i ci Hi Hci HD.
  assert (Hall : c -[tm]->> (n + 4) / c'') by (eapply multistep_trans; eassumption).
  destruct (rewind_split' i (n + 4 - i) tm (n + 4) c c'' Hall ltac:(lia)) as [cm [Hm1 Hm2]].
  pose proof (multistep_deterministic tm i c ci cm Hci Hm1) as <-.
  destruct HD as [l [r ->]]. pose proof (Dpat_halts l r) as [ch [Hh Hhalt]].
  destruct (rewind_split' 3 (n + 4 - i - 3) tm (n + 4 - i) _ c'' Hm2 ltac:(lia)) as [cm3 [Ha Hb]].
  pose proof (multistep_deterministic tm 3 _ ch cm3 Hh Ha) as <-.
  exact (halted_no_multistep tm ch c'' (n + 4 - i - 3) ltac:(lia) Hhalt Hb).
Qed.
End lin3r6_sym.

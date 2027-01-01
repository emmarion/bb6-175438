(* The evaluator lets a register cross a train by its size, value and counter, and writes the word only at the end. *)
(* The moves of the evaluated runs at a register. A register is read as a word (readReg), and a word goes on by its value: every move
   ends at a word that is built from the digits of a number (guess). Nothing has to be proved about how it is built; it is enough to check that
   it is a word of the register (proper) and what it is worth. *)
From BusyCoq Require Import Individual62.
From Coq Require Import Bool List NArith ZArith Lia.
From L3 Require digit_pass register_state register_cells reading_table word_top register_round tape_runs word_block word_value register_head.
From L3 Require register_view tape_walk register_climb train_left fall_free price_register sweep_round.
From L3 Require Import start_train_cross fall_train raw_register raw_table.
Import ListNotations register_state register_cells reading_table machine_rules sweep_round register_round digit_pass register_jump tape_walk tape_runs register_view word_block word_value train_left
 fall_free register_head price_register.
Local Open Scope N_scope.
(* One turn of any register, digit by digit: in its gap, or by contact with the marker that it has come down to. *)
Definition once (e : tapeEdge) (v : lmv) : option rcfg :=
  let '(o, R0) := match vR v with (S0, 2) :: (S1, 6) :: rr => (mcontact (vDg v) (vT v) 2, rr) | RR => (roundT (vDg v) (vT v), RR) end in
  match o with
  | Some (Y, T, c) => match take_gap e R0 (N.of_nat c) with Some R2 => Some (lm_out (vL0 v) (vn v + 3) (enc Y) T R2) | None => None end
  | None => None end.
Theorem once_sound e : VSound e (once e).
Proof.
  intros [n L0 Dg T RR] d. unfold once, readV. lmred. destruct (match RR with [] => _ | _ => _ end) as [o R'] eqn:Q.
  destruct o as [[[Y T'] c]|]; [|discriminate]. destruct (take_gap e R' _) as [R2|] eqn:G; [|discriminate].
  intros H l r. apply Some_inj in H as <-. apply (take_gap_spec _ _ _ _ r) in G. rewrite Nat2N.id in G. rewrite lm_out_display.
  replace (N.to_nat (n + 3)) with (3 + N.to_nat n)%nat by lia. apply progress_evstep.
  assert (F : (roundT Dg T, RR) = (Some (Y, T', c), R') \/ mcontact Dg T 2 = Some (Y, T', c) /\ RR = (S0, 2) :: (S1, 6) :: R').
  { repeat match type of Q with context [match ?x with _ => _ end] => is_var x; destruct x end; auto; right; injection Q as -> ->; auto. }
  destruct F as [F|[M ->]]; [injection F as M ->; rewrite G; exact (roundT_sound _ _ _ _ _ _ _ _ M)|].
  cbn [den]. rewrite G. exact (mcontact_sound _ _ _ _ _ _ _ _ _ M).
Qed.
(* Read the letters back from their digits. The result is checked. *)
Fixpoint letters (D : list nat) : list ps :=
  match D with
  | a :: b :: D' => match a, b with
    | O, O => pC | O, S O => pD | O, _ => pDp | _, O => pA | _, S O => pB | _, _ => pBp end :: letters D'
  | _ => [] end.
(* The low digit of the last letter, if it stands in the tail *)
Definition lowDigit (T : tailT) : option nat := match T with t11 => Some 0%nat | t011 => Some 1%nat | t0011 => Some 2%nat | _ => None end.
(* The ending of a register, its head and its word. An even number of digits after the first 2 includes a head digit. *)
Definition readReg (D : list nat) (T : tailT) : option (bool * list nat * list ps) :=
  let D1 := tl D in
  let '(Hd, D2) := match D1 with d :: D2 => if Nat.even (length D1) then ([d], D2) else ([], D1) | [] => ([], []) end in
  let '(v, w) := match lowDigit T with Some l => (true, letters (D2 ++ [l])) | None => (false, letters D2) end in
  if (hok Hd && list_nat_eqb D (if v then vbody Hd w else 2 :: Hd ++ dg w ++ [0]) && tail_eqb T (tin v T w) && Nat.leb 1 (length w))%nat%bool
  then Some (v, Hd, w) else None.
Lemma readReg_ok D T v Hd w : readReg D T = Some (v, Hd, w) -> hok Hd = true /\ enc D = rin v Hd w /\ T = tin v T w /\ inOK v T w /\ (1 <= length w)%nat.
Proof.
  unfold readReg. cbv zeta. destruct (match tl D with [] => _ | _ => _ end) as [H1 D2].
  destruct (match lowDigit T with Some _ => _ | None => _ end) as [v1 w1] eqn:R. destruct (_ && _)%bool eqn:E; [|discriminate]. intro H. injection H as -> -> ->.
  apply andb_prop in E as [E L]. apply andb_prop in E as [E HT]. apply andb_prop in E as [O E]. apply list_nat_eqb_eq in E. apply tail_eqb_eq in HT. apply Nat.leb_le in L.
  split; [exact O|]. split; [rewrite E; destruct v; reflexivity|]. split; [exact HT|]. split; [|exact L].
  destruct v; [intros ->; cbn in L; lia|]. destruct T; cbn in R; try discriminate; [left|right]; reflexivity.
Qed.
Definition value (w : list ps) : Z := (4 * fold_left (fun a x => 4 * a + edg x) w 0)%Z.
Lemma value_ok w : value w = Ew w.
Proof.
  assert (H : forall w a, (4 * fold_left (fun a x => 4 * a + edg x) w a = p4 (S (length w)) * a + Ew w)%Z).
  { clear w. induction w as [|x w IH]; intro a; cbn [fold_left length Ew]; [change (p4 1)%Z with 4%Z; ring|]. rewrite IH, (fourS (S (length w))). ring. }
  unfold value. rewrite H. ring.
Qed.
(* Is w a word of the register? l is LpN of the length of a suffix and d the distance from the suffix to the last index, as long as b holds.
   From l = 8192 on both stop growing and are lower bounds. *)
Fixpoint far (w : list ps) : option (N * N * bool) :=
  match w with
  | [] => Some (1, 1, true)
  | x :: s =>
    match far s with
    | Some (l, d, b) =>
      let last := b && (d =? 1) in
      let '(ok, y) := match x with
        | pA => (1 <? d, d - 1) | pB => (true, l + d - 1) | pBp => (last, 2 * l)
        | pC => (true, 2 * l + d) | pD => (true, 3 * l + d) | pDp => (last, 4 * l + 1) end in
      if ok then Some (if l <? 8192 then (4 * l + 1, y, b) else match x with pA => (l, y, b) | _ => (l, l, false) end) else None
    | None => None end end.
Definition proper (w : list ps) : bool := match far w with Some _ => true | None => false end.
Lemma proper_ok w : proper w = true -> okG w.
Proof.
  unfold proper. assert (H : match far w with Some (l, d, b) => okG w /\ (l = LpN (length w) \/ 8192 <= l <= LpN (length w)) /\
    1 <= d /\ (Z.of_N d + ix w <= Z.of_N (LpN (length w)))%Z /\ (b = true -> (Z.of_N d + ix w = Z.of_N (LpN (length w)))%Z) | None => True end).
  { induction w as [|x s IH]; cbn [far]; [cbn; repeat split; lia|]. destruct (far s) as [[[l d] b]|]; [|exact Logic.I]. destruct IH as (K & Hl & D1 & D2 & D3).
    destruct (ix_ok _ K) as [Bi _]. cbn [length okG ix]. rewrite LpN_S, LpN_eq in *. set (i := ix s) in *. set (L := Lp (length s)) in *. clearbody i L.
    destruct x; cbn [letterAt]; cbv zeta; try (destruct b; [|exact Logic.I]; specialize (D3 eq_refl); destruct (N.eqb_spec d 1); [|exact Logic.I]);
      try (destruct (N.ltb_spec 1 d); [|exact Logic.I]); cbn [andb]; destruct (N.ltb_spec l 8192);
      (split; [split; [exact K|first [exact Logic.I|lia]]|]); (split; [lia|]); (split; [lia|]); (split; [lia|]); intro B; first [discriminate B|try specialize (D3 B); lia]. }
  destruct (far w) as [[[l d] b]|]; [|discriminate]. intros _. exact (proj1 H).
Qed.
(* The word of M letters that is worth t or little more, and what is left of the number for a head. The digits of t / 4 are the letters. Where pA has no room
   (the suffix is too near to its last index) the word goes up to the next number with zeros. Below 0 the last indices are left: zeros, pDp and a run of pA. *)
Fixpoint up (M : nat) (q c l d : N) (acc : list ps) : list ps * N :=
  match M with
  | O => (acc, q + c)
  | S M =>
    let a := N.land q 3 + c in let q := N.shiftr q 2 in let l' := if l <? 8192 then 4 * l + 1 else l in
    if a <? 3 then up M q 0 l' l (pairOf a :: acc)
    else if (a =? 3) && (1 <? d) then up M q 0 l' (d - 1) (pA :: acc)
    else up M q 1 l' l (pD :: (if a =? 3 then map (fun _ => pD) acc else acc))
  end.
Definition guess (M : nat) (t : Z) : list ps * N :=
  if (t <? 0)%Z then let m := N.to_nat (N.min (N.of_nat M) (Z.to_N ((- t - 8) / 3))) in (repeat pD (M - m) ++ match m with O => [] | S p => pDp :: word_top.topWord 1 p end, 0)
  else up M (Z.to_N ((t + 3) / 4)) 0 1 1 [].
Definition land (M : nat) (Hd : list nat) (t : Z) : option (list nat * list ps) :=
  let '(X, q) := guess M t in
  if proper X && Nat.eqb (length X) M then Some (match Hd with [O] => if q =? 1 then [0%nat] else [1%nat] | _ => Hd end, X) else None.
Lemma land_ok M Hd t Hd' X : hok Hd = true -> land M Hd t = Some (Hd', X) -> okG X /\ length X = M /\ hok Hd' = true /\ length Hd' = length Hd.
Proof.
  intro O. unfold land. destruct (guess M t) as [Y q]. destruct (_ && _)%bool eqn:E; [|discriminate]. intro H. injection H as <- ->.
  apply andb_prop in E as [E L]. split; [exact (proper_ok _ E)|]. split; [apply Nat.eqb_eq, L|].
  destruct (hok_cases Hd O) as [->|[->| ->]]; [|destruct (q =? 1)|]; split; reflexivity.
Qed.
(* What a register is worth, and its cells up to a number that depends only on its length *)
Definition worth (Hd : list nat) (w : list ps) : Z := (value w + match Hd with [O] => p4 (S (length w)) | _ => 0 end)%Z.
Definition cellsH (Hd : list nat) (w : list ps) : N := cellsW w + N.of_nat (hc Hd).
Lemma worth_ok Hd w : hok Hd = true -> (worth Hd w = Eh Hd w + Z.of_nat (length Hd) * p4 (S (length w)))%Z.
Proof. intro O. unfold worth, Eh. rewrite value_ok. destruct (hok_cases Hd O) as [->|[->| ->]]; cbn [hv length]; lia. Qed.
Section Train.
Variables (Hd : list nat) (T : tailT) (L0 : list run).
(* The register has M letters, c counts all its cells with the gap, and Y is its value less the gap. In front of a gap H it goes on to
   a word that surely lies in the gap. *)
Definition landIn (M : nat) (c : N) (Y : Z) (H : N) (rr : list run) : option rcfg :=
  match land M Hd Y with
  | Some (Hd', X) =>
    let G := (worth Hd' X - Y)%Z in
    if ((0 <=? G) && (G + 8 * Z.of_nat M + 14 <=? Z.of_N H))%Z
    then Some (lm_out L0 (c - cellsH Hd' X - 6 * N.of_nat M - Z.to_N G) (regP Hd' X) T (pushm S0 (Z.to_N G) rr)) else None
  | None => None end.
(* A marker and the gap H behind it make 4 Y + 4 - H out of Y, whatever the word is. *)
Fixpoint go (rr : list run) (M : nat) (c : N) (Y : Z) : option rcfg :=
  match rr with
  | (S1, m) :: (S0, H) :: r1 =>
    if ((m =? 6) && (6 <=? H) && N.even H && (24 <=? Y)%Z)%bool then
      let c1 := c + 6 + H in let Y1 := (4 * Y + 4 - Z.of_N H)%Z in
      match go r1 (S M) c1 Y1 with Some d => Some d | None => landIn (S M) c1 Y1 H r1 end
    else None
  | _ => None end.
Variable k : kd.
Hypothesis HT : k <> KV /\ T = kT k.
Hypothesis O : hok Hd = true.
(* The register as raw digits: it is worth Y more than its gap. *)
Definition raw (M : nat) (Y : Z) : sst := (k, Hd, M, Y - Z.of_nat (length Hd) * p4 (S M))%Z.
Lemma word_cells D w : hok D = true -> N.of_nat (cl k D w) = cellsH D w + 6 * N.of_nat (length w) + N.of_nat (8 + tlen T).
Proof. intro H. rewrite (cl_P k D w (proj1 HT) H), (proj2 HT). unfold cellsH. lia. Qed.
Lemma landIn_ok M c Y H rr d n x G : landIn M c Y H rr = Some d -> (1 <= M)%nat -> Rep (raw M Y) x G -> H <= G + 9 ->
  N.of_nat (n + clS (raw M Y) x) + G = c + N.of_nat (8 + tlen T) ->
  forall l r, cfgS (raw M Y) x (den L0 l) n ([S0]^^(N.to_nat G) *> den rr r) -[tm]->* denoteAt d l r.
Proof.
  intros E M1 R HG C l r. unfold landIn in E. destruct (land M Hd Y) as [[Hd' X]|] eqn:A; [|discriminate]. destruct (land_ok _ _ _ _ _ O A) as (KX & LX & O' & Len).
  cbv zeta in E. destruct (_ && _)%bool eqn:B; [|discriminate]. apply Some_inj in E as <-. apply andb_prop in B as [B1 B2]. apply Z.leb_le in B1, B2.
  rewrite (worth_ok _ _ O'), LX, Len in *. set (G2 := (_ - Y)%Z) in *.
  destruct (reaches_word _ _ Hd' _ _ _ _ X (Z.to_N G2) R KX Len) as (j & Cj & Go).
  { split; [intros ->; cbn in LX; lia|]. split; [exact LX|]. split; [exact O'|]. lia. }
  { clear - HG B1 B2. lia. }
  rewrite lm_out_display, pushm_den. pose proof (word_cells Hd' X O') as CW. rewrite LX in CW. fold (raw M Y) in Cj, Go.
  replace (N.to_nat (c - _ - _ - _)) with (j + n)%nat by (clear - C Cj CW B1; lia). pose proof (Go (den L0 l) n (den rr r)) as J. unfold cfgK in J. destruct HT as [NV ET]. rewrite ET in *. destruct k; [exact J|exact J|destruct (NV eq_refl)].
Qed.
Lemma go_ok : forall rr M c Y d x G n, go rr M c Y = Some d -> (1 <= M)%nat -> (2 | Y)%Z -> Rep (raw M Y) x G ->
  N.of_nat (n + clS (raw M Y) x) + G = c + N.of_nat (8 + tlen T) ->
  forall l r, cfgS (raw M Y) x (den L0 l) n ([S0]^^(N.to_nat G) *> den rr r) -[tm]->* denoteAt d l r.
Proof.
  fix IH 1. intros [|[[] m] [|[[] H] r1]] M c Y d x G n; cbn [go]; try discriminate. cbv zeta.
  destruct (_ && _)%bool eqn:B; [|discriminate]. intros E M1 Ev R C l r. apply andb_prop in B as [B Y0]. apply andb_prop in B as [B EH]. apply andb_prop in B as [Hm H6].
  apply N.eqb_eq in Hm as ->. apply N.leb_le in H6. apply N.even_spec in EH as [y EH]. apply Z.leb_le in Y0.
  assert (St : StepD false (raw M Y) (fun r => mk6 *> [S0]^^(N.to_nat H) *> r) (fun r => r) (N.to_nat H) (raw (S M) (4 * Y + 4 - Z.of_N H))).
  { unfold raw. replace (4 * Y + 4 - Z.of_N H - _)%Z with (4 * (Y - Z.of_nat (length Hd) * p4 (S M)) + 4 - Z.of_nat (N.to_nat H))%Z by (rewrite (fourS (S M)); lia).
    apply one_mark; [exact (proj1 HT)|exact O|exact M1| |unfold whole; lia|lia].
    destruct Ev as [v ->]. rewrite fourS. exists (v - Z.of_nat (length Hd) * 2 * p4 M)%Z. ring. }
  destruct (St x G R) as (x1 & G1 & j & R1 & HG & Run). cbn [moves] in Run.
  assert (C1 : N.of_nat (j + n + clS (raw (S M) (4 * Y + 4 - Z.of_N H)) x1) + G1 = c + 6 + H + N.of_nat (8 + tlen T)).
  { pose proof (run_cells _ _ _ _ _ _ _ _ _ _ _ _ (word_mark (N.to_nat H)) word_id (fun l r => Run l n r)) as K. unfold clS in *. cbn [raw kindS] in *. lia. }
  cbn [den]. change ([S1]^^(N.to_nat 6)) with mk6. eapply evstep_trans; [exact (Run _ n _)|].
  destruct (go r1 _ _ _) as [d1|] eqn:F.
  - apply Some_inj in E as <-. exact (IH r1 _ _ _ _ x1 G1 _ F ltac:(lia) ltac:(destruct Ev as [v ->]; exists (4 * v + 2 - Z.of_N y)%Z; lia) R1 C1 l r).
  - exact (landIn_ok _ _ _ _ _ _ _ x1 G1 E ltac:(lia) R1 ltac:(lia) C1 l r).
Qed.
End Train.
(* The gap for all the levels of a register: with n on its counter it loses one level (lose_size), and the fresh register behind it falls to the end (dies). *)
(* The train of a register of size q with L = LpN q, written in runs *)
Fixpoint trainRuns (L : N) (q : nat) (rr : list run) : list run :=
  match q with O => rr | S q' => let L' := N.shiftr L 2 in (S1, 6) :: (S0, 6 * L') :: trainRuns L' q' rr end.
Definition endRuns (T : tailT) (rr : list run) : list run :=
  match T with tE => (S1, 6) :: (S0, 1) :: (S1, 7) :: rr | _ => (S1, 12) :: (S0, 1) :: (S1, 2) :: rr end.
Lemma trainRuns_den q rr r : den (trainRuns (LpN q) q rr) r = trainR (dts q) (den rr r).
Proof.
  induction q as [|q IH]; [reflexivity|]. cbn [trainRuns]. cbv zeta.
  replace (N.shiftr (LpN (S q)) 2) with (LpN q) by (rewrite LpN_S, N.shiftr_div_pow2; change (2 ^ 2) with 4; lia).
  cbn [den dts trainR]. rewrite IH, LpN_eq. replace (N.to_nat (6 * N.of_nat (Lp q))) with (6 * Lp q)%nat by lia. reflexivity.
Qed.
Definition fall (e : tapeEdge) (n : N) (L0 : list run) (Hd : list nat) (w : list ps) (T : tailT) (R : list run) : option rcfg :=
  match Hd, length w with
  | [_], S (S _ as p) => let L := LpN p in let W := worth Hd w in
    match take_gap e R (Z.to_N (W + Z.of_N (8 * L + 8))) with
    | Some rr => Some (C, stackN [3 + Z.to_N (W + Z.of_N (cellsH Hd w + 2 * N.of_nat (S p))) + n] ++ L0, S1, (S0, 2 + 6 * L) :: trainRuns L p (endRuns T rr))
    | None => None end
  | _, _ => None end.
Lemma fall_ok e n L0 Hd w T R d : fall e n L0 Hd w T R = Some d -> hok Hd = true -> tail T -> okG w ->
  forall l r, cfgR (den L0 l) (N.to_nat n) (regP Hd w) (tc T *> den R (edgeTail e r)) -[tm]->* denoteAt d l (edgeTail e r).
Proof.
  unfold fall, cellsH. intros J O HT K l r. destruct Hd as [|h [|]]; [discriminate| |discriminate]. rewrite (worth_ok _ _ O) in J. destruct (length w) as [|[|q]] eqn:L; [discriminate|discriminate|]. set (p := S q) in *. cbv zeta in J.
  destruct (take_gap _ _ _) as [rr|] eqn:G; [|discriminate]. apply Some_inj in J as <-. rewrite (take_gap_spec _ _ _ _ r G).
  destruct (ix_ok w K) as [Pos _]. pose proof (ix3 w) as I. rewrite L in I. pose proof (LpN_eq p) as EL. pose proof (LpN_Z p) as Q. assert (Hp : (1 <= p)%nat) by (unfold p; lia).
  apply Nat.leb_le in O. assert (Hc : (Ew w <= Eh [h] w + p4 (S (S p)))%Z) by (pose proof (four_pos (S (S p))); unfold Eh; rewrite L; destruct h as [|[|]]; cbn [hv]; lia).
  destruct (fresh_word p Hp) as (_ & _ & _ & V). pose proof (AP_fresh p Hp) as A. pose proof (toll_nonneg p) as T0. pose proof (word_bounds.cellsW_le w) as Cl. rewrite L in Cl. pose proof (register_climb.Lp_ge p).
  cbn [length hc] in *. set (X := N.to_nat (5 + Z.to_N (Eh [h] w + Z.of_nat 1 * p4 (S (S p)) + Z.of_N (cellsW w + N.of_nat (3 + h) + 2 * N.of_nat (S p))) + n)). eapply evstep_trans.
  { apply progress_evstep, (lose_size false T p h w (N.to_nat n) _ (Z.to_nat (tollL p)) X HT Hp O K L); [unfold tollL in *; lia|unfold X; lia]. }
  eapply evstep_trans; [apply progress_evstep, (dies false T p HT Hp _ _ 0); lia|].
  cbn [denoteAt den]. rewrite stackN_den, trainRuns_den. unfold openTrain, train_left.train.
  replace (N.to_nat (2 + 6 * LpN p)) with (2 + 6 * Lp p)%nat by lia. cbn [pileOn]. unfold pushMark. replace (2 + N.to_nat _)%nat with X by (unfold X; lia).
  destruct HT as [-> | ->]; apply evstep_refl.
Qed.
(* A register turns in its gap as often as the gap pays for. With blanks to the end it goes to its last index. *)
Definition glide (e : tapeEdge) (n : N) (L0 : list run) (v : bool) (Hd : list nat) (w : list ps) (T : tailT) (R : list run) : option rcfg :=
  let W := worth Hd w in
  match land (length w) Hd (match gap e R with Some g => W - Z.of_N g | None => - 8 * Z.of_nat (length w) end) with
  | Some (Hd', X) =>
    let u := (W - worth Hd' X)%Z in
    if (0 <? u)%Z then
      match take_gap e R (Z.to_N u) with
      | Some R2 => Some (lm_out L0 (n + cellsH Hd w + Z.to_N u - cellsH Hd' X) (rin v Hd' X) (tin v T X) R2)
      | None => None end
    else None
  | None => None end.
Lemma glide_ok e n L0 v Hd w T R d : glide e n L0 v Hd w T R = Some d -> hok Hd = true -> inOK v T w -> (1 <= length w)%nat -> okG w ->
  forall l r, cfgR (den L0 l) (N.to_nat n) (rin v Hd w) (tc (tin v T w) *> den R (edgeTail e r)) -[tm]->* denoteAt d l (edgeTail e r).
Proof.
  unfold glide. cbv zeta. intros J O HI L K l r. destruct (land _ _ _) as [[Hd' X]|] eqn:A; [|discriminate]. destruct (land_ok _ _ _ _ _ O A) as (KX & LX & O' & Len).
  destruct (Z.ltb_spec 0 (worth Hd w - worth Hd' X)) as [U|]; [|discriminate]. destruct (take_gap _ _ _) as [R2|] eqn:G; [|discriminate]. apply Some_inj in J as <-.
  rewrite (take_gap_spec _ _ _ _ r G), lm_out_display. rewrite (worth_ok _ _ O), (worth_ok _ _ O'), LX, Len in *. set (u := (_ - _)%Z) in *. unfold cellsH.
  destruct (jump_word v T Hd Hd' w X (Z.to_N u) 0 HI ltac:(intros ->; cbn in L; lia) O O' Len K KX LX ltac:(unfold u in *; lia) ltac:(left; lia)) as (d & C & Run).
  replace (N.to_nat (n + _ + _ - _)) with (d + N.to_nat n)%nat by lia. exact (Run _ _ _).
Qed.
Definition turn (e : tapeEdge) (x : lmv) (v : bool) (Hd : list nat) (w : list ps) : option rcfg :=
  if proper w then
    match (if v then None else fall e (vn x) (vL0 x) Hd w (vT x) (vR x)) with
    | Some d => Some d
    | None => glide e (vn x) (vL0 x) v Hd w (vT x) (vR x) end
  else None.
(* The register crosses the markers in front of it and lands behind the last one that leaves it room. *)
Definition train (x : lmv) (v : bool) (Hd : list nat) (w : list ps) : option rcfg :=
  match v, vR x with
  | false, (S0, G) :: rr =>
    let Y := (worth Hd w - Z.of_N G)%Z in
    if ((0 <=? Y)%Z && Z.even Y)%bool then go Hd (vT x) (vL0 x) rr (length w) (vn x + cellsH Hd w + 6 * N.of_nat (length w) + G) Y else None
  | _, _ => None end.
Definition atRegister (e : tapeEdge) (x : lmv) : option rcfg :=
  match (match readReg (vDg x) (vT x) with
         | Some (v, Hd, w) => match train x v Hd w with Some d => Some d | None => turn e x v Hd w end
         | None => None end) with
  | Some d => Some d
  | None => once e x end.
Theorem atRegister_ok e : VSound e (atRegister e).
Proof.
  intros [n L0 D T R] d. unfold atRegister. lmred. destruct (match readReg D T with Some _ => _ | None => _ end) as [d1|] eqn:M; [|apply once_sound].
  intro H. apply Some_inj in H as ->. destruct (readReg D T) as [[[v Hd] w]|] eqn:E; [|discriminate]. destruct (readReg_ok _ _ _ _ _ E) as (O & ED & ET & HI & L). clear E.
  intros l r. unfold readV. lmred. rewrite ED, ET. destruct (train _ v Hd w) as [d2|] eqn:F.
  - apply Some_inj in M as ->. unfold train in F. cbn [vR vT vL0 vn] in F. destruct v; [discriminate|]. destruct R as [|[[] G] rr]; try discriminate.
    cbv zeta in F. destruct (_ && _)%bool eqn:B; [|discriminate]. apply andb_prop in B as [Y0 EY]. apply Z.leb_le in Y0. apply Z.even_spec in EY as [y EY].
    assert (exists k, k <> KV /\ T = kT k) as (k & HT) by (destruct HI as [-> | ->]; [exists KE|exists K1]; split; (discriminate || reflexivity)).
    rewrite (worth_ok _ _ O) in *.
    destruct (of_word k Hd (length w) (Eh Hd w + Z.of_nat (length Hd) * p4 (S (length w)) - Z.of_N G - Z.of_nat (length Hd) * p4 (S (length w))) w G) as (x & Rx & Sx & Cx);
      [split; [intros ->; cbn in L; lia|]; split; [reflexivity|]; split; [exact O|lia]|unfold whole; lia|].
    pose proof (word_cells T k HT Hd w O) as CW. rewrite <- Cx in CW. cbn [den tin rin].
    pose proof (go_ok Hd T L0 k HT O rr _ _ _ d x G (N.to_nat n) F L) as Q. specialize (Q ltac:(exists y; lia) Rx ltac:(unfold raw; lia) l (edgeTail e r)).
    unfold raw in Q. rewrite Sx in Q. destruct HT as [NV EK]. rewrite EK in *. destruct k; [exact Q|exact Q|destruct (NV eq_refl)].
  - unfold turn in M. cbn [vR vT vL0 vn] in M. destruct (proper w) eqn:P; [|discriminate]. apply proper_ok in P.
    destruct (if v then None else _) as [d2|] eqn:F'; [|exact (glide_ok _ _ _ _ _ _ _ _ _ M O HI L P l r)].
    apply Some_inj in M as ->. destruct v; [discriminate|]. exact (fall_ok _ _ _ _ _ _ _ _ F' O HI P l r).
Qed.

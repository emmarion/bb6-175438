(* 2 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62.
From L3 Require Import b2_to_s3_walk c1_to_s8_bor d25_to_s5_absorb e0_to_e0_fastphi r_to_t_count.
From L3 Require lin3r13_tlaw lin3s8_absorb lin3s8_chain.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope N_scope.

Module lin3c4_cdiv.
Import lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3s7_blk lin3s7_cells lin3s7_child lin3s8_bor lin3s8_chain lin3s8_absorb.
Definition rd (T e : N) : N := N.land (N.shiftr T e) 3.
Lemma rd_eq T e : rd T e = (T / 2 ^ e) mod 4.
Proof. symmetry. apply lin3c1_cchild.divmod4_shift. Qed.
Lemma rd4_eq T k : rd T (2 * k) = (T / 4 ^ k) mod 4.
Proof. rewrite rd_eq, N.pow_mul_r. reflexivity. Qed.
Lemma pow_e2 e : 4 * 2 ^ e = 2 ^ (e + 2).
Proof. rewrite N.pow_add_r. change (2 ^ 2) with 4. lia. Qed.
Fixpoint lowWD (T : N) (h : nat) : list ps :=
  match h with O => [] | S h' => pairOf (rd T (2 * N.of_nat (S h'))) :: lowWD T h' end.
Lemma lowWD_eq T h : lowWD T h = lowW T h.
Proof. induction h as [|h IH]; [reflexivity|]. cbn [lowWD lowW]. rewrite rd4_eq, IH. reflexivity. Qed.
Definition critbHD (P : nat) (T D : N) (h : nat) : bool :=
  if Nat.leb P h then okb (lowWD T P)
  else ((D + 7 <=? 4 ^ N.of_nat h) && negb (rd T (2 * N.of_nat h) =? 3) && okb (lowWD T h))%bool.
Lemma critbHD_eq P T D h : critbHD P T D h = critbH P T D h.
Proof. unfold critbHD, critbH. rewrite rd4_eq, !lowWD_eq. reflexivity. Qed.
Definition critbD (P : nat) (T D : N) : bool := critbHD P T D (N.to_nat (N.log2 (D + 7) / 2 + 1)).
Lemma critbD_eq P T D : critbD P T D = critb P T D.
Proof. unfold critbD. rewrite critbHD_eq. reflexivity. Qed.
Definition critb8D (P : nat) (T D : N) : bool :=
  let h := N.to_nat (N.log2 (D + 7) / 2 + 1) in
  (critbHD P T D h || critbHD P T D (S h) || critbHD P T D (S (S h)) || critbHD P T D (S (S (S h))))%bool.
Lemma critb8D_eq P T D : critb8D P T D = critb8 P T D.
Proof. unfold critb8D, critb8. rewrite !critbHD_eq. reflexivity. Qed.
Fixpoint borrowZ2 (T e : N) (fuel : nat) : option nat :=
  match fuel with
  | O => None
  | S f => let d := rd T e in
           if d =? 0 then option_map S (borrowZ2 T (e + 2) f) else if (d =? 1) || (d =? 3) then Some O else None
  end.
Lemma borrowZ2_eq fuel : forall T e, borrowZ2 T e fuel = borrowZ T (2 ^ e) fuel.
Proof.
  induction fuel as [|f IH]; intros T e; [reflexivity|]. cbn [borrowZ2 borrowZ].
  rewrite rd_eq, pow_e2, IH. reflexivity.
Qed.
Definition patOK83 (T e : N) (fuel : nat) : bool :=
  let t := rd T e in
  if ((t =? 2) || (t =? 3))%N%bool then true
  else if (t <=? 1)%N then match lin3c1_cchild.borrowC2 T (e + 2) fuel with Some _ => true | None => false end
  else false.
Lemma patOK83_eq T e fuel : patOK83 T e fuel = patOK8 T (2 ^ e) fuel.
Proof. unfold patOK83, patOK8. rewrite rd_eq, pow_e2, lin3c1_cchild.borrowC2_eq. reflexivity. Qed.
Lemma pow4_2 k : 4 ^ k = 2 ^ (2 * k).
Proof. rewrite N.pow_mul_r. reflexivity. Qed.
Lemma isP4_LpN p : (1 <= p)%nat -> isP4 (6 * LpN p) = Some (LpN p).
Proof.
  intro Hp. unfold isP4.
  replace (6 * LpN p / 6) with (LpN p) by (rewrite N.mul_comm, N.div_mul; [reflexivity|discriminate]).
  pose proof (lin3e0_fastphi.LpN_q p) as Hq. rewrite Hq, pow4_2, N.log2_pow2 by lia.
  rewrite !N.eqb_refl.
  replace (N.even (2 * N.of_nat (S p))) with true by (symmetry; apply N.even_spec; exists (N.of_nat (S p)); reflexivity).
  replace (4 <=? 2 * N.of_nat (S p)) with true by (symmetry; apply N.leb_le; lia).
  reflexivity.
Qed.
Definition isP4E (G : N) : option (N * N) :=
  let X := G + 2 in
  let e1 := N.log2 X in
  if ((X =? N.shiftl 1 e1) && N.odd e1 && (5 <=? e1))%bool
  then Some (lin3e0_fastphi.LpF (N.to_nat (N.div2 e1) - 1), N.pred e1) else None.
Lemma isP4E_eq G :
  isP4E G = match isP4 G with Some Lj => Some (Lj, N.log2 (3 * Lj + 1)) | None => None end.
Proof.
  unfold isP4E. cbv zeta.
  destruct ((G + 2 =? N.shiftl 1 (N.log2 (G + 2))) && N.odd (N.log2 (G + 2)) && (5 <=? N.log2 (G + 2)))%bool eqn:E.
  - apply andb_prop in E as [E H5]. apply andb_prop in E as [EX Ho].
    apply N.eqb_eq in EX. apply N.leb_le in H5. rewrite N.shiftl_1_l in EX.
    set (e1 := N.log2 (G + 2)) in *.
    pose proof (N.div2_odd e1) as Hd. rewrite Ho in Hd. cbn [N.b2n] in Hd.
    set (m := N.div2 e1) in *.
    set (p := (N.to_nat m - 1)%nat).
    assert (Em : m = N.of_nat (S p)) by (unfold p; lia).
    pose proof (lin3e0_fastphi.LpN_q p) as Hq. rewrite <- Em in Hq.
    assert (HG : G = 6 * LpN p).
    { rewrite Hd, N.pow_add_r, <- pow4_2 in EX. change (2 ^ 1) with 2 in EX. lia. }
    rewrite HG, isP4_LpN by (unfold p; lia). rewrite lin3e0_fastphi.LpF_eq.
    rewrite Hq, pow4_2, N.log2_pow2 by lia. f_equal. f_equal. lia.
  - destruct (isP4 G) as [Lj|] eqn:E4; [|reflexivity]. exfalso.
    destruct (isP4_spec _ _ E4) as (j & EL & EG).
    pose proof (lin3e0_fastphi.LpN_q (S j)) as Hq.
    assert (EX : G + 2 = 2 ^ (2 * N.of_nat (S (S j)) + 1)).
    { rewrite N.pow_add_r, <- pow4_2. change (2 ^ 1) with 2. lia. }
    rewrite EX, N.log2_pow2, N.shiftl_1_l, N.eqb_refl in E by lia.
    replace (N.odd (2 * N.of_nat (S (S j)) + 1)) with true in E
      by (symmetry; apply N.odd_spec; exists (N.of_nat (S (S j))); reflexivity).
    replace (5 <=? 2 * N.of_nat (S (S j)) + 1) with true in E by (symmetry; apply N.leb_le; lia).
    discriminate.
Qed.
Definition fastStep8D (P : nat) (rho D : N) (b : ps) (G : N) : option (N * N * N) :=
  match isP4E G with
  | Some (Lj, e) =>
    let T := 3 * rho - D in
    let rho' := rho - 2 * Lj in
    let D' := Dnext b D in
    let T' := 3 * rho' - D' in
    if (lin3c1_cchild.patOK3 T e && isDDp b && critbD P T' D')%bool then Some (2 * Lj, 4 * rho' - D', D')
    else if (patOK83 T e P && isDDp b && critb8D P T' D')%bool then Some (2 * Lj, 4 * rho' - D', D')
    else if (rd T e <=? 1) && isDDp b then
      match borrowZ2 T (e + 2) P with
      | Some _ =>
        let k1 := 2 * Lj - 1 in
        let rho2 := rho - k1 in
        let D2 := Dnext b D + 3 in
        if critb8D P (3 * rho2 - D2) D2 then Some (k1, 4 * rho2 - D2, D2) else None
      | None => None
      end
    else None
  | None => None
  end.
Lemma fastStep8D_eq P rho D b G : fastStep8D P rho D b G = fastStep8 P rho D b G.
Proof.
  unfold fastStep8D, fastStep8, fastStep, fastStepC, fastStepZ. rewrite isP4E_eq.
  destruct (isP4 G) as [Lj|] eqn:E; [|reflexivity]. cbv zeta.
  pose proof (lin3c1_cchild.isP4_pow G Lj E) as HQ.
  rewrite lin3c1_cchild.patOK3_eq, patOK83_eq, rd_eq, borrowZ2_eq, <- pow_e2, critbD_eq, !critb8D_eq, <- HQ.
  destruct (patOK (3 * rho - D) (3 * Lj + 1) && isDDp b && critb P (3 * (rho - 2 * Lj) - Dnext b D) (Dnext b D))%bool;
    [reflexivity|].
  destruct (patOK8 (3 * rho - D) (3 * Lj + 1) P && isDDp b && critb8 P (3 * (rho - 2 * Lj) - Dnext b D) (Dnext b D))%bool;
    reflexivity.
Qed.
Definition chFD (P : nat) (f : fstate) (R : list run) : option (N * fstate * list run) :=
  let '(LP, xm, rho, Dv, b) := f in
  match R with
  | (S0, G) :: (S1, m) :: (S0, h) :: R' =>
    if ((m =? 6)%N && (8 <? h)%N)%bool then
      match fastStep8D P rho Dv b G with
      | Some (k1, rho2, D2) => Some ((3 * k1)%N, ((4 * LP + 1)%N, xm, rho2, D2, pDp), pushn S0 h R')
      | None => None
      end
    else None
  | _ => None
  end.
Lemma chFD_eq P f R : chFD P f R = chF P f R.
Proof.
  unfold chFD, chF. destruct f as [[[[LP xm] rho] Dv] b].
  destruct R as [|[[] G] [|[[] m] [|[[] h] R']]]; try reflexivity.
  rewrite fastStep8D_eq. reflexivity.
Qed.
Definition chOD (F : fam) (f : option fstate) (R : list run) : option (N * fam * N * fstate * list run) :=
  match F, f with
  | FO P tE, Some f0 =>
    match chFD P f0 R with
    | Some (inc, f2, R2) => let '(LP2, xm2, rho2, _, _) := f2 in Some (inc, FO (S P) tE, sOf xm2 LP2 rho2, f2, R2)
    | None => None
    end
  | FE P tE, Some f0 =>
    match chFD P f0 R with
    | Some (inc, f2, R2) => let '(LP2, xm2, rho2, _, _) := f2 in Some (inc, FE (S P) tE, rho2, f2, R2)
    | None => None
    end
  | _, _ => None
  end.
Lemma chOD_eq F f R : chOD F f R = chO F f R.
Proof.
  unfold chOD, chO. destruct F as [P T|P T|P|P]; try reflexivity; destruct T; try reflexivity;
    destruct f as [f0|]; try reflexivity; rewrite chFD_eq; reflexivity.
Qed.
Definition absFD (F : fam) (a : fstate) (R : list run) : option (N * fam * N * fstate * list run) :=
  let '(LP, xm, rho, Dv, b) := a in
  match famPT F with
  | Some P =>
    match R with
    | (S0, G) :: (S1, m) :: (S0, H) :: R' =>
      if ((m =? 6)%N && (4 <=? H)%N && (2 <=? P)%nat && isDp b)%bool then
        match fastStep8D P rho Dv pDp (G + 4) with
        | Some (k1, rho2, D2) =>
          let LP2 := (4 * LP + 1)%N in
          Some ((3 * k1)%N, famS F, (vOf (famS F) xm LP2 rho2 - 1)%N, (LP2, xm, rho2, D2, pDp), pushn S0 (H - 4) R')
        | None => None
        end
      else None
    | _ => None
    end
  | None => None
  end.
Lemma absFD_eq F a R : absFD F a R = absF F a R.
Proof.
  unfold absFD, absF. destruct a as [[[[LP xm] rho] Dv] b]. destruct (famPT F) as [P|]; [|reflexivity].
  destruct R as [|[[] G] [|[[] m] [|[[] H] R']]]; try reflexivity.
  rewrite fastStep8D_eq. reflexivity.
Qed.
Definition absOD (F : fam) (a : option fstate) (R : list run) : option (N * fam * N * fstate * list run) :=
  match a with Some a0 => absFD F a0 R | None => None end.
End lin3c4_cdiv.

Module lin3r14_win.
Import lin3k_phi lin3b1_jump lin3e0_fastphi lin3s7_blk lin3s7_child lin3s8_bor lin3r13_tlaw.
Lemma pow4_pos (a : nat) : 4 ^ N.of_nat a <> 0.
Proof. apply N.pow_nonzero. lia. Qed.
Lemma digit_mod T (a b : nat) : (a < b)%nat ->
  ((T mod 4 ^ N.of_nat b) / 4 ^ N.of_nat a) mod 4 = (T / 4 ^ N.of_nat a) mod 4.
Proof.
  intro Hab.
  replace (4 ^ N.of_nat b) with (4 ^ N.of_nat a * (4 * 4 ^ N.of_nat (b - S a)))
    by (rewrite <- pow4_S, <- N.pow_add_r; f_equal; lia).
  rewrite N.Div0.mod_mul_r.
  pose proof (N.mod_lt T (4 ^ N.of_nat a) (pow4_pos a)) as Hlt.
  rewrite N.mul_comm, N.div_add by apply pow4_pos.
  rewrite N.div_small by exact Hlt. rewrite N.add_0_l.
  rewrite N.Div0.mod_mul_r. rewrite N.mul_comm, N.Div0.mod_add. apply N.Div0.mod_mod.
Qed.
Lemma lowW_mod T h : forall b, (h < b)%nat -> lowW (T mod 4 ^ N.of_nat b) h = lowW T h.
Proof.
  induction h as [|h IH]; intros b Hb; [reflexivity|]. rewrite !lowW_S. rewrite digit_mod by lia.
  rewrite IH by lia. reflexivity.
Qed.
Definition winOK (u : N) (j : nat) : bool :=
  negb ((u / 4 ^ N.of_nat j) mod 4 =? 3) && okb (lowW u j).
Lemma winOK_mod u j b : (j < b)%nat -> winOK (u mod 4 ^ N.of_nat b) j = winOK u j.
Proof. intro H. unfold winOK. rewrite digit_mod, lowW_mod by lia. reflexivity. Qed.
Lemma hlev_spec D : let h := N.to_nat (N.log2 (D + 7) / 2 + 1) in
  4 ^ N.of_nat (h - 1) <= D + 7 /\ D + 7 < 4 ^ N.of_nat h /\ (1 <= h)%nat.
Proof.
  intro h. pose proof (N.log2_spec (D + 7) ltac:(lia)) as [H1 H2].
  set (L := N.log2 (D + 7)) in *.
  assert (EL : L = 2 * (L / 2) + L mod 2) by (apply N.Div0.div_mod).
  assert (Eh : N.of_nat h = L / 2 + 1) by (unfold h; lia).
  assert (Eh1 : N.of_nat (h - 1) = L / 2) by (unfold h; lia).
  rewrite Eh, Eh1. replace 4 with (2 ^ 2) by reflexivity. rewrite <- !N.pow_mul_r.
  split; [|split; [|unfold h; lia]].
  - eapply N.le_trans; [|exact H1]. apply N.pow_le_mono_r; lia.
  - eapply N.lt_le_trans; [exact H2|]. apply N.pow_le_mono_r; (clear - EL L;lia).
Qed.
Lemma pow4_lt_mono (a b : nat) : 4 ^ N.of_nat a < 4 ^ N.of_nat b -> (a < b)%nat.
Proof.
  intro H. destruct (Nat.lt_ge_cases a b) as [|Hge]; [assumption|].
  exfalso. assert (4 ^ N.of_nat b <= 4 ^ N.of_nat a) by (apply N.pow_le_mono_r; lia). lia.
Qed.
Theorem critb8_win W P (j : nat) : NF W -> length W = P -> (1 <= j)%nat -> (j < P)%nat ->
  sD W + 7 < 4 ^ N.of_nat j -> 4 ^ N.of_nat j <= 256 * (sD W + 7) -> winOK (Tv W) j = true ->
  critb8 P (Tv W) (sD W) = true.
Proof.
  intros Hn Hl Hj1 HjP Hlo Hhi Hw. unfold critb8.
  destruct (hlev_spec (sD W)) as (H1 & H2 & H3).
  set (h := N.to_nat (N.log2 (sD W + 7) / 2 + 1)) in *.
  assert (Hhj : (h <= j)%nat).
  { assert (4 ^ N.of_nat (h - 1) < 4 ^ N.of_nat j) by lia. apply pow4_lt_mono in H. lia. }
  assert (Hjh : (j <= h + 3)%nat).
  { assert (E : 4 ^ N.of_nat j = 256 * 4 ^ N.of_nat (j - 4) \/ (j < 4)%nat).
    { destruct (Nat.lt_ge_cases j 4) as [|Hj4]; [right; assumption|left].
      replace j with (4 + (j - 4))%nat at 1 by (clear - Hj4 h;lia). rewrite Nat2N.inj_add, N.pow_add_r. reflexivity. }
    destruct E as [E|E]; [|lia].
    assert (4 ^ N.of_nat (j - 4) < 4 ^ N.of_nat h) by lia. apply pow4_lt_mono in H. lia. }
  assert (Hc : critbH P (Tv W) (sD W) j = true).
  { unfold critbH. destruct (Nat.leb_spec P j) as [|_]; [lia|].
    unfold winOK in Hw. apply andb_prop in Hw as [Hd Hok].
    rewrite Hd, Hok. replace (sD W + 7 <=? 4 ^ N.of_nat j) with true by (symmetry; apply N.leb_le; lia).
    reflexivity. }
  assert (Ej : j = h \/ j = S h \/ j = S (S h) \/ j = S (S (S h))) by lia.
  destruct Ej as [-> | [-> | [-> | ->]]]; rewrite Hc; rewrite ?orb_true_r; reflexivity.
Qed.
Lemma cntB_le w : cntB w <= N.of_nat (length w).
Proof. induction w as [|x w IH]; [cbn; lia|]. destruct x; cbn [cntB length]; lia. Qed.
Lemma cntC_le w : cntC w <= N.of_nat (length w).
Proof. induction w as [|x w IH]; [cbn; lia|]. destruct x; cbn [cntC length]; lia. Qed.
Lemma sD_NF_bnd w : NF w -> 2 * N.of_nat (length w) <= sD w <= 4 * N.of_nat (length w).
Proof. intro H. pose proof (sD_count w H). pose proof (cntB_le w). pose proof (cntC_le w). lia. Qed.
Lemma scanCZ T fuel : forall Q, Q <> 0 -> 1 <= T / Q -> T / Q < 4 ^ N.of_nat fuel ->
  (exists c, borrowC T Q fuel = Some c) \/ (borrowC T Q fuel = None /\ exists c, borrowZ T Q fuel = Some c).
Proof.
  induction fuel as [|f IH]; intros Q HQ H1 H2; [cbn in H2; lia|].
  cbn [borrowC borrowZ].
  set (X := T / Q) in *.
  destruct (N.eqb_spec (X mod 4) 0) as [E0|E0].
  - assert (EX : T / (4 * Q) = X / 4) by (unfold X; rewrite N.Div0.div_div, N.mul_comm; reflexivity).
    pose proof (N.Div0.div_mod X 4) as Ed. rewrite E0 in Ed.
    assert (H1' : 1 <= T / (4 * Q)) by (rewrite EX; lia).
    assert (H2' : T / (4 * Q) < 4 ^ N.of_nat f) by (rewrite EX, pow4_S in *; apply N.Div0.div_lt_upper_bound; (clear - H2 X;lia)).
    destruct (IH (4 * Q) ltac:(clear - E0 EX Ed H1 H1' HQ X;lia) H1' H2') as [[c Hc]|[Hc [c Hz]]].
    + left. exists (S c). rewrite Hc. reflexivity.
    + right. rewrite Hc, Hz. split; [reflexivity|]. exists (S c). reflexivity.
  - destruct (N.eqb_spec (X mod 4) 2) as [E2|E2].
    + left. exists O. reflexivity.
    + right. split; [reflexivity|]. exists O.
      replace ((X mod 4 =? 1) || (X mod 4 =? 3))%bool with true; [reflexivity|].
      symmetry. apply orb_true_iff. destruct (N.eqb_spec (X mod 4) 1); [left; reflexivity|].
      right. apply N.eqb_eq. lia.
Qed.
Lemma fs8_of_CZ P rho D b G : (exists r, fastStepC P rho D b G = Some r) \/ (exists r, fastStepZ P rho D b G = Some r) ->
  exists r, fastStep8 P rho D b G = Some r.
Proof.
  intro H. unfold fastStep8. destruct (fastStep P rho D b G) as [r|]; [exists r; reflexivity|].
  destruct (fastStepC P rho D b G) as [r|] eqn:E; [exists r; reflexivity|].
  destruct H as [[r Hr]|Hz]; [discriminate|exact Hz].
Qed.
Theorem fs8_some P rho D b p : (1 <= p)%nat -> InvB P rho D b -> 2 * 4 ^ N.of_nat (S p) <= 3 * rho - D ->
  (forall W', NF W' -> length W' = P -> Tv W' + 2 * 4 ^ N.of_nat (S p) = 3 * rho - D + bD b ->
     D + 2 <= sD W' + bD b -> critb8 P (Tv W') (sD W') = true) ->
  exists r, fastStep8 P rho D b (6 * LpN p) = Some r.
Proof.
  intros Hp HI HT Hcr. apply fs8_of_CZ.
  destruct p as [|j]; [lia|].
  pose proof (lin3c4_cdiv.isP4_LpN (S j) Hp) as E4.
  pose proof HI as (w & Hok & Hnf & Hlen & Hval & HsD & Hb).
  set (W := w ++ [b]) in *.
  assert (HlW : length W = P) by (unfold W; rewrite length_app; cbn; lia).
  pose proof (T_rel W) as ETW. rewrite Hval, HsD in ETW.
  pose proof (Tv_bnd W) as HTb. rewrite HlW in HTb.
  pose proof (LpN_q (S j)) as EQ.
  set (Lj := LpN (S j)) in *.
  assert (HD3 : b = pD -> 3 <= D).
  { intro Eb. rewrite <- HsD. unfold W. rewrite Eb, sD_app. cbn [sD dlt]. lia. }
  assert (HTW : forall W', NF W' -> length W' = P -> 3 * valW W' = Tv W' + sD W' ->
             (valW W' + 2 * Lj = rho /\ sD W' = Dnext b D) \/ (valW W' + 2 * Lj = rho + 1 /\ sD W' = Dnext b D + 3) ->
             Tv W' + 2 * 4 ^ N.of_nat (S (S j)) = 3 * rho - D + bD b /\
             critb8 P (Tv W') (sD W') = true).
  { intros W' Hn' Hl' ET' Hc. assert (E : Tv W' + 2 * 4 ^ N.of_nat (S (S j)) = 3 * rho - D + bD b).
    { destruct Hb as [-> | ->]; cbn [Dnext bD] in *; [|specialize (HD3 eq_refl)]; destruct Hc as [[H1 H2]|[H1 H2]]; (clear - EQ ET' ETW H1 H2 HD3 HT Hp Lj W;lia). }
    assert (ED : D + 2 <= sD W' + bD b).
    { destruct Hb as [-> | ->]; cbn [Dnext bD] in *; [|specialize (HD3 eq_refl)]; destruct Hc as [[H1 H2]|[H1 H2]]; lia. }
    split; [exact E | exact (Hcr W' Hn' Hl' E ED)]. }
  set (T := 3 * rho - D) in *.
  set (t := (T / (3 * Lj + 1)) mod 4).
  assert (HC : patOK8 T (3 * Lj + 1) P = true -> exists r, fastStepC P rho D b (6 * Lj) = Some r).
  { intro Hpat.
    destruct (jump_core8 P rho D b j Lj P HI eq_refl Hpat) as (W0 & W' & _ & _ & _ & Hn' & Hl' & Hv' & Hs' & _).
    pose proof (T_rel W') as ET'.
    destruct (HTW W' Hn' Hl' ET' (or_introl (conj Hv' Hs'))) as [_ Hc8].
    unfold fastStepC. rewrite E4. cbv zeta. fold T. rewrite Hpat.
    replace (isDDp b) with true by (destruct Hb as [-> | ->]; reflexivity).
    replace (3 * (rho - 2 * Lj) - Dnext b D) with (Tv W') by (clear - EQ ET' ETW HT Hp Hs' HsD Hv' Hval Lj T W; lia). rewrite <- Hs', Hc8. eexists; reflexivity. }
  destruct ((t =? 2) || (t =? 3))%bool eqn:Ht.
  - left. apply HC. unfold patOK8. fold t. rewrite Ht. reflexivity.
  - assert (Ht1 : t <= 1) by (apply orb_false_iff in Ht as [H2 H3]; apply N.eqb_neq in H2; apply N.eqb_neq in H3; lia).
    assert (HQ : 3 * Lj + 1 <> 0) by (clear - EQ HT Hp Lj T;lia).
    assert (HX : 2 <= T / (3 * Lj + 1)) by (apply N.div_le_lower_bound; [exact HQ | rewrite EQ; (clear - HT T;lia)]).
    pose proof (N.Div0.div_mod (T / (3 * Lj + 1)) 4) as Ed. fold t in Ed.
    assert (H1 : 1 <= T / (4 * (3 * Lj + 1))) by (rewrite N.mul_comm, <- N.Div0.div_div; (clear - Ed HQ HX Hp Ht1 Lj T t;lia)).
    assert (H2 : T / (4 * (3 * Lj + 1)) < 4 ^ N.of_nat P).
    { apply (N.le_lt_trans _ (T / 4)); [apply N.div_le_compat_l; (clear - H1 HQ HX Hp Lj T; lia)|].
      apply N.Div0.div_lt_upper_bound. rewrite <- pow4_S. (clear - ETW HTb Lj T W; lia). }
    destruct (scanCZ T P (4 * (3 * Lj + 1)) ltac:((clear - H1 HQ HX Hp Lj T; lia)) H1 H2) as [[c Hc]|[HcN [c Hz]]].
    + left. apply HC. unfold patOK8. fold t. rewrite Ht.
      replace (t <=? 1) with true by (symmetry; apply N.leb_le; exact Ht1). rewrite Hc. reflexivity.
    + right.
      destruct (jump_coreZ P rho D b j Lj c P HI eq_refl Ht1 Hz) as (W0 & W' & _ & _ & _ & Hn' & Hl' & Hv' & Hs' & _).
      pose proof (T_rel W') as ET'.
      destruct (HTW W' Hn' Hl' ET' (or_intror (conj Hv' Hs'))) as [_ Hc8].
      unfold fastStepZ. rewrite E4. cbv zeta. fold T. fold t.
      replace (t <=? 1) with true by (symmetry; apply N.leb_le; exact Ht1).
      replace (isDDp b) with true by (destruct Hb as [-> | ->]; reflexivity). cbn [andb]. rewrite Hz.
      replace (3 * (rho - (2 * Lj - 1)) - (Dnext b D + 3)) with (Tv W') by (pose proof (LpN_pos (S j)); (clear - EQ ET' H Hs' Hv' Lj T; lia)).
      rewrite <- Hs', Hc8. eexists; reflexivity.
Qed.
Definition winAt (n : nat) (Dlo : N) (U : Z) : Prop :=
  exists j, (1 <= j)%nat /\ (j < n)%nat /\ 4 * N.of_nat n + 7 < 4 ^ N.of_nat j /\
            4 ^ N.of_nat j <= 256 * (Dlo + 7) /\ winOK (Z.to_N U) j = true.
Lemma winAt_critb8 n Dlo U W' : (0 <= U)%Z -> winAt n Dlo U -> NF W' -> length W' = n -> Tv W' = Z.to_N U -> Dlo <= sD W' ->
  critb8 n (Tv W') (sD W') = true.
Proof.
  intros HU (j & H1 & H2 & H3 & H4 & H5) Hn Hl ET HD.
  pose proof (sD_NF_bnd W' Hn) as Hb. rewrite Hl in Hb.
  apply (critb8_win W' n j Hn Hl H1 H2); [lia | lia | rewrite ET; exact H5].
Qed.
Local Open Scope Z_scope.
Definition pw (n : nat) : Z := 4 ^ Z.of_nat n.
Lemma pw_add a b : pw (a + b) = pw a * pw b.
Proof. unfold pw. rewrite Nat2Z.inj_add, Z.pow_add_r by lia. reflexivity. Qed.
Lemma pw_pos n : 0 < pw n.
Proof. unfold pw. apply Z.pow_pos_nonneg; lia. Qed.
Lemma pw_S n : pw (S n) = 4 * pw n.
Proof. unfold pw. rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia. ring. Qed.
Fixpoint Sz (p k : nat) : Z :=
  match k with O => 2 * pw (S p) | S k' => Sz p k' + 2 * pw (p + 1 + 2 * S k') end.
Lemma Sz_cons k : forall q, Sz q (S k) = 2 * pw (S q) + 4 * Sz (S q) k.
Proof.
  induction k as [|k IH]; intro q.
  - cbn [Sz]. replace (q + 1 + 2 * 1)%nat with (S (S (S q))) by lia. rewrite !pw_S. ring.
  - change (Sz q (S (S k))) with (Sz q (S k) + 2 * pw (q + 1 + 2 * S (S k))).
    rewrite IH. cbn [Sz]. replace (q + 1 + 2 * S (S k))%nat with (S (S q + 1 + 2 * S k)) by lia. rewrite (pw_S (S q + 1 + 2 * S k)). ring.
Qed.
Lemma Sz_closed k : forall p, 15 * Sz p k = 2 * pw (S p) * (16 ^ Z.of_nat (S k) - 1).
Proof.
  induction k as [|k IH]; intro p; cbn [Sz].
  - change (16 ^ Z.of_nat 1) with 16. ring.
  - rewrite Z.mul_add_distr_l, IH.
    replace (p + 1 + 2 * S k)%nat with (S p + 2 * S k)%nat by lia. rewrite pw_add.
    assert (E : pw (2 * S k) = 16 ^ Z.of_nat (S k)).
    { unfold pw. rewrite Nat2Z.inj_mul, Z.pow_mul_r by lia. reflexivity. }
    rewrite E. rewrite (Nat2Z.inj_succ (S k)), (Z.pow_succ_r 16 (Z.of_nat (S k))) by lia. ring.
Qed.
Lemma Sz_div p k : exists c, Sz p k = c * pw (S p).
Proof.
  induction k as [|k IH]; cbn [Sz]; [exists 2; ring|].
  destruct IH as [c Hc]. exists (c + 2 * pw (2 * S k)). rewrite Hc.
  replace (p + 1 + 2 * S k)%nat with (S p + 2 * S k)%nat by lia. rewrite pw_add. ring.
Qed.
Definition Uz (T0 : Z) (p0 k : nat) : Z := pw k * T0 - Sz (p0 - k) k.
Lemma Uz_0 T0 p0 : Uz T0 p0 0 = T0 - 2 * pw (S p0).
Proof. unfold Uz. rewrite Nat.sub_0_r. cbn [Sz]. change (pw 0) with 1%Z. ring. Qed.
Lemma Uz_step T0 p0 k : (S k <= p0)%nat -> Uz (4 * Uz T0 p0 0) (Nat.pred p0) k = Uz T0 p0 (S k).
Proof.
  intro Hk. rewrite Uz_0. unfold Uz.
  replace (Nat.pred p0 - k)%nat with (p0 - S k)%nat by lia.
  cbn [Sz]. replace (p0 - S k + 1 + 2 * S k)%nat with (S k + S p0)%nat by lia.
  rewrite pw_add, (pw_S k). ring.
Qed.
Lemma Uz_mono T0 p0 k : (S k <= p0)%nat -> Uz T0 p0 (S k) <= 4 * Uz T0 p0 k.
Proof.
  intro Hk. unfold Uz. replace (p0 - k)%nat with (S (p0 - S k)) by lia. rewrite Sz_cons, pw_S.
  pose proof (pw_pos (S (p0 - S k))). lia.
Qed.
Lemma Uz_nonneg T0 p0 M : forall k, (k <= M)%nat -> (M <= p0)%nat -> 0 <= Uz T0 p0 M -> 0 <= Uz T0 p0 k.
Proof.
  induction M as [|M IH]; intros k Hk HM H.
  - replace k with O by lia. exact H.
  - destruct (Nat.eq_dec k (S M)) as [->|Hne]; [exact H|].
    apply IH; [lia|lia|]. pose proof (Uz_mono T0 p0 M ltac:(lia)). lia.
Qed.
Local Close Scope Z_scope.
Lemma fastStep8_D P rho D b G k1 rho2 D2 : InvB P rho D b -> fastStep8 P rho D b G = Some (k1, rho2, D2) ->
  D + 2 <= D2 + bD b.
Proof.
  intros HI Hf. pose proof HI as (w & _ & _ & _ & _ & HsD & Hb).
  assert (HD3 : b = pD -> 3 <= D) by (intro Eb; rewrite <- HsD, Eb, sD_app; cbn [sD dlt]; lia).
  assert (Hd : forall D', (D' = Dnext b D \/ D' = Dnext b D + 3) -> D + 2 <= D' + bD b)
    by (intros D' HD; destruct Hb as [-> | ->]; cbn [Dnext bD] in *; [|specialize (HD3 eq_refl)]; lia).
  unfold fastStep8 in Hf.
  destruct (fastStep P rho D b G) as [r|] eqn:E1.
  - injection Hf as ->. unfold fastStep in E1. destruct (isP4 G); [|discriminate].
    destruct (_ && _ && _)%bool; [|discriminate]. injection E1 as _ _ <-. apply Hd; left; reflexivity.
  - destruct (fastStepC P rho D b G) as [r|] eqn:E2.
    + injection Hf as ->. unfold fastStepC in E2. destruct (isP4 G); [|discriminate].
      destruct (_ && _ && _)%bool; [|discriminate]. injection E2 as _ _ <-. apply Hd; left; reflexivity.
    + unfold fastStepZ in Hf. destruct (isP4 G); [|discriminate]. destruct (_ && _)%bool; [|discriminate].
      destruct (borrowZ _ _ _); [|discriminate]. destruct (critb8 _ _ _); [|discriminate].
      injection Hf as _ _ <-. apply Hd; right; reflexivity.
Qed.
Theorem fsRun_regW M : forall P rho D b p0 Dlo, InvB P rho D b -> (M <= p0)%nat -> 2 * 4 ^ N.of_nat (S p0) <= 3 * rho - D ->
  Dlo + bD b <= D + 2 ->
  (forall k, (k < M)%nat -> winAt (P + k) Dlo (Uz (Z.of_N (3 * rho - D + bD b)) p0 k)) ->
  (0 <= Uz (Z.of_N (3 * rho - D + bD b)) p0 (M - 1))%Z ->
  exists k rho' D', fsRun P rho D b (regGaps p0 M) = Some (k, rho', D').
Proof.
  induction M as [|M IH]; intros P rho D b p0 Dlo HI HM HT HDl Hw HU; [exists 0, rho, D; reflexivity|].
  set (T0 := Z.of_N (3 * rho - D + bD b)) in *. replace (S M - 1)%nat with M in HU by lia.
  assert (HU0 : (0 <= Uz T0 p0 0)%Z) by (apply (Uz_nonneg _ _ M); lia).
  assert (Hp : (1 <= p0)%nat) by lia.
  destruct (fs8_some P rho D b p0 Hp HI HT) as [[[k1 rho2] D2] Hf].
  { intros W' Hn Hl ET ED. specialize (Hw O ltac:(lia)). rewrite Nat.add_0_r in Hw.
    apply (winAt_critb8 P Dlo (Uz T0 p0 0) W' HU0 Hw Hn Hl); [|lia].
    pose proof HU0 as HU0'. rewrite Uz_0 in HU0' |- *. unfold T0, pw in *.
    apply N2Z.inj. rewrite Z2N.id by exact HU0'.
    rewrite <- ET. rewrite N2Z.inj_add, N2Z.inj_mul, N2Z.inj_pow, nat_N_Z. lia. }
  destruct (fastStep8_T _ _ _ _ _ _ _ _ HI Hf) as (_ & _ & _ & ET2).
  destruct (fastStep8_ok P true rho D b _ 0 k1 rho2 D2 HI Hf) as [_ HI2].
  pose proof (fastStep8_D _ _ _ _ _ _ _ _ HI Hf) as HD2.
  assert (EG : 6 * LpN p0 + 2 = 2 * 4 ^ N.of_nat (S p0)) by (pose proof (LpN_q p0); lia).
  rewrite EG in ET2.
  assert (ET2z : Z.of_N (3 * rho2 - D2 + bD pDp) = (4 * Uz T0 p0 0)%Z).
  { rewrite Uz_0. cbn [bD]. rewrite N.add_0_r, ET2. unfold T0, pw.
    rewrite N2Z.inj_mul, N2Z.inj_sub.
    - rewrite N2Z.inj_mul, N2Z.inj_pow, nat_N_Z. reflexivity.
    - rewrite Uz_0 in HU0. unfold pw, T0 in HU0. apply N2Z.inj_le. rewrite N2Z.inj_mul, N2Z.inj_pow, nat_N_Z. lia. }
  cbn [regGaps fsRun]. rewrite Hf.
  destruct M as [|M].
  { cbn [regGaps fsRun]. exists (k1 + 0), rho2, D2. reflexivity. }
  destruct (IH (S P) rho2 D2 pDp (Nat.pred p0) Dlo HI2 ltac:(lia)) as (k & rho' & D' & Hr).
  -
    assert (H1 : (0 <= Uz T0 p0 1)%Z) by (apply (Uz_nonneg _ _ (S M)); lia).
    rewrite <- (Uz_step T0 p0 0) in H1 by lia. rewrite (Uz_0 (4 * Uz T0 p0 0)) in H1. unfold pw in H1.
    rewrite <- ET2z in H1. cbn [bD] in H1. rewrite N.add_0_r in H1.
    apply N2Z.inj_le. rewrite N2Z.inj_mul, N2Z.inj_pow, nat_N_Z. change (Z.of_N 2) with 2%Z. change (Z.of_N 4) with 4%Z. lia.
  - cbn [bD]. lia.
  - intros k Hk. rewrite ET2z, Uz_step by lia. replace (S P + k)%nat with (P + S k)%nat by lia. apply Hw. lia.
  - rewrite ET2z, Uz_step by lia. replace (S (S M - 1))%nat with (S M) by lia. exact HU.
  - rewrite Hr. exists (k1 + k), rho', D'. reflexivity.
Qed.
Local Open Scope Z_scope.
Definition SzC (p k : nat) : Z := 2 * pw (S p) * ((16 ^ Z.of_nat (S k) - 1) / 15).
Lemma SzC_eq p k : SzC p k = Sz p k.
Proof.
  pose proof (Sz_closed k p) as H. unfold SzC.
  assert (D : (16 ^ Z.of_nat (S k) - 1) mod 15 = 0).
  { clear. induction (S k) as [|m IH]; [reflexivity|].
    rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia.
    replace (16 * 16 ^ Z.of_nat m - 1) with ((16 ^ Z.of_nat m - 1) + 15 * 16 ^ Z.of_nat m) by ring.
    rewrite Z.add_mod, IH, Z.mul_comm, Z.mod_mul by lia. reflexivity. }
  apply Z.mod_divide in D; [|lia]. destruct D as [q Hq]. rewrite Hq, Z.div_mul by lia.
  rewrite Hq in H. lia.
Qed.
Definition UzC (T0 : Z) (p0 k : nat) : Z := pw k * T0 - SzC (p0 - k) k.
Lemma UzC_eq T0 p0 k : UzC T0 p0 k = Uz T0 p0 k.
Proof. unfold UzC, Uz. rewrite SzC_eq. reflexivity. Qed.
Lemma Sz_congr J q k : (J <= k)%nat -> exists c, Sz q k = Sz q J + c * pw J.
Proof.
  intro H. induction k as [|k IH].
  - replace J with O by lia. exists 0. ring.
  - destruct (Nat.eq_dec J (S k)) as [->|Hne]; [exists 0; ring|].
    destruct (IH ltac:(lia)) as [c Hc]. cbn [Sz]. rewrite Hc.
    exists (c + 2 * pw (q + 1 + 2 * S k - J)).
    replace (pw (q + 1 + 2 * S k)) with (pw (q + 1 + 2 * S k - J) * pw J) by (rewrite <- pw_add; f_equal; lia). ring.
Qed.
Definition vwin (p J : nat) : Z := (- Sz p J) mod pw J.
Lemma Uz_far T0 p0 k J : (J <= k)%nat -> Uz T0 p0 k mod pw J = vwin (p0 - k) J.
Proof.
  intro H. unfold Uz, vwin. destruct (Sz_congr J (p0 - k) k H) as [c Hc]. rewrite Hc.
  replace (pw k * T0 - (Sz (p0 - k) J + c * pw J)) with (- Sz (p0 - k) J + (pw (k - J) * T0 - c) * pw J)
    by (replace (pw k) with (pw (k - J) * pw J) by (rewrite <- pw_add; f_equal; lia); ring).
  apply Z_mod_plus_full.
Qed.
Lemma vwin_zero p J : (J <= S p)%nat -> vwin p J = 0.
Proof.
  intro H. unfold vwin. destruct (Sz_div p J) as [c Hc]. rewrite Hc.
  replace (pw (S p)) with (pw (S p - J) * pw J) by (rewrite <- pw_add; f_equal; lia).
  replace (- (c * (pw (S p - J) * pw J))) with ((- c * pw (S p - J)) * pw J) by ring.
  apply Z_mod_mult.
Qed.
Local Close Scope Z_scope.
Definition jl (n : nat) : nat := N.to_nat (N.log2 (4 * N.of_nat n + 7) / 2 + 1).
Lemma jl_mono n n' : (n <= n')%nat -> (jl n <= jl n')%nat.
Proof.
  intro H. unfold jl.
  assert (N.log2 (4 * N.of_nat n + 7) <= N.log2 (4 * N.of_nat n' + 7)) by (apply N.log2_le_mono; lia).
  assert (N.log2 (4 * N.of_nat n + 7) / 2 <= N.log2 (4 * N.of_nat n' + 7) / 2) by (apply N.Div0.div_le_mono; lia).
  lia.
Qed.
Definition jlo (P M : nat) : nat := jl (P + M).
Definition Jw (P M : nat) : nat := (jlo P M + 4)%nat.
Definition validJ (nlo nhi : nat) (Dlo : N) (j : nat) : bool :=
  (Nat.leb 1 j && Nat.ltb j nlo && (4 * N.of_nat nhi + 7 <? 4 ^ N.of_nat j) &&
   (4 ^ N.of_nat j <=? 256 * (Dlo + 7)))%bool.
Definition winAny (nlo nhi : nat) (Dlo : N) (u : N) : bool :=
  existsb (fun j => validJ nlo nhi Dlo j && winOK u j) [jl nhi; S (jl nhi); S (S (jl nhi)); S (S (S (jl nhi)))].
Lemma winAny_at P M nlo nhi Dlo U V : winAny nlo nhi Dlo (Z.to_N V) = true -> (nhi <= P + M)%nat -> (0 <= U)%Z -> (0 <= V)%Z ->
  (U mod pw (Jw P M) = V mod pw (Jw P M))%Z -> forall n, (nlo <= n <= nhi)%nat -> winAt n Dlo U.
Proof.
  intros Hw Hhi HU HV Em n Hn. unfold winAny in Hw. apply existsb_exists in Hw as (j & Hin & Hj).
  apply andb_prop in Hj as [Hv Hok].
  assert (HjJ : (j < Jw P M)%nat) by (pose proof (jl_mono _ _ Hhi); unfold Jw, jlo; cbn in Hin; (clear - Em H Hin;lia)).
  unfold validJ in Hv. repeat (apply andb_prop in Hv as [Hv ?]).
  apply Nat.leb_le in Hv. match goal with H : Nat.ltb _ _ = true |- _ => apply Nat.ltb_lt in H end.
  repeat match goal with H : (_ <? _) = true |- _ => apply N.ltb_lt in H | H : (_ <=? _) = true |- _ => apply N.leb_le in H end.
  exists j. split; [lia|]. split; [(clear - H1 Hn;lia)|]. split; [lia|]. split; [lia|].
  assert (Ep : Z.to_N (pw (Jw P M)) = 4 ^ N.of_nat (Jw P M)).
  { unfold pw. rewrite <- nat_N_Z. rewrite Z2N.inj_pow by lia. rewrite N2Z.id. reflexivity. }
  rewrite <- (winOK_mod _ j (Jw P M) HjJ). rewrite <- (winOK_mod (Z.to_N V) j (Jw P M) HjJ) in Hok.
  rewrite <- Ep, <- !Z2N.inj_mod in * by (try (clear - Ep HU HV;lia); apply pw_pos).
  rewrite Em. exact Hok.
Qed.
Definition trainChk (P : nat) (T0 D : N) (b : ps) (p0 M : nat) : bool :=
  let T0' := Z.of_N (T0 + bD b) in
  let Dlo := D + 2 - bD b in
  let J := Jw P M in
  (Nat.leb 1 M && Nat.leb M p0 && (2 * 4 ^ N.of_nat (S p0) <=? T0) && (0 <=? UzC T0' p0 (M - 1))%Z &&
   forallb (fun k => winAny (P + k) (P + k) Dlo (Z.to_N (UzC T0' p0 k))) (seq 0 (Nat.min M J)) &&
   (if Nat.leb M J then true else
      winAny P (P + M) Dlo 0 && forallb (fun p => winAny P (P + M) Dlo (Z.to_N (vwin p J)))
                                    (seq (p0 - M + 1) (S (Nat.min (p0 - J) J) - (p0 - M + 1)))))%bool.
Theorem trainChk_sound P rho D b p0 M : InvB P rho D b -> trainChk P (3 * rho - D) D b p0 M = true ->
  (1 <= M <= p0)%nat /\ exists k rho' D', fsRun P rho D b (regGaps p0 M) = Some (k, rho', D').
Proof.
  intros HI H. unfold trainChk in H.
  set (T0 := Z.of_N (3 * rho - D + bD b)) in H.
  set (J := Jw P M) in H.
  apply andb_prop in H as [H H6]. apply andb_prop in H as [H H5]. apply andb_prop in H as [H H4].
  apply andb_prop in H as [H H3]. apply andb_prop in H as [H1 H2].
  apply Nat.leb_le in H1. apply Nat.leb_le in H2. apply N.leb_le in H3. apply Z.leb_le in H4.
  rewrite UzC_eq in H4. split; [lia|].
  assert (Hnn : forall k, (k < M)%nat -> (0 <= Uz T0 p0 k)%Z) by (intros k Hk; apply (Uz_nonneg _ _ (M - 1)); lia).
  assert (HDl : D + 2 - bD b + bD b <= D + 2).
  { pose proof HI as (w & _ & _ & _ & _ & HsD & Hb). destruct Hb as [-> | ->]; cbn [bD]; [lia|].
    rewrite <- HsD, sD_app. cbn [sD dlt]. lia. }
  apply (fsRun_regW M P rho D b p0 (D + 2 - bD b) HI H2 H3 HDl); [|exact H4].
  intros k Hk. fold T0.
  destruct (Nat.lt_ge_cases k J) as [HkJ|HkJ].
  - rewrite forallb_forall in H5. specialize (H5 k (proj2 (in_seq _ _ _) (conj (Nat.le_0_l k) (Nat.min_glb_lt M J k Hk HkJ)))). cbv beta in H5.
    rewrite UzC_eq in H5.
    exact (winAny_at P M (P + k) (P + k) _ _ _ H5 ltac:(lia) (Hnn k Hk) (Hnn k Hk) eq_refl (P + k) ltac:(lia)).
  - destruct (Nat.leb_spec M J) as [|HMJ]; [lia|]. apply andb_prop in H6 as [H0 H6].
    pose proof (Uz_far T0 p0 k J HkJ) as Ef.
    assert (Hv0 : (0 <= vwin (p0 - k) J)%Z) by (unfold vwin; apply Z.mod_pos_bound, pw_pos).
    destruct (Nat.le_gt_cases (p0 - k) J) as [Hp|Hp].
    + assert (Hin : In (p0 - k)%nat (seq (p0 - M + 1) (S (Nat.min (p0 - J) J) - (p0 - M + 1)))).
      { apply in_seq. destruct (Nat.min_spec (p0 - J) J) as [[_ Emin]|[_ Emin]]; rewrite Emin; (first [clear - Emin H1 H2 H3 HMJ Hk HkJ Hp J T0; lia | clear - Emin H1 H2 H3 HMJ Hk HkJ J T0; lia | clear - Emin H2 H3 HMJ Hk HkJ Hp J T0; lia | lia]). }
      rewrite forallb_forall in H6. specialize (H6 (p0 - k)%nat Hin). cbv beta in H6.
      apply (winAny_at P M P (P + M) _ _ _ H6 ltac:(lia) (Hnn k Hk) Hv0); [|lia].
      fold J. rewrite Ef. unfold vwin. rewrite Z.mod_mod by (pose proof (pw_pos J); lia). reflexivity.
    + rewrite vwin_zero in Ef by lia.
      apply (winAny_at P M P (P + M) _ _ 0%Z H0 ltac:(lia) (Hnn k Hk) ltac:(lia)); [|lia].
      fold J. rewrite Ef. reflexivity.
Qed.
End lin3r14_win.

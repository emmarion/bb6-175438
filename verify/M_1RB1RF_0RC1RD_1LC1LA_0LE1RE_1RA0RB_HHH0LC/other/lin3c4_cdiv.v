From BusyCoq Require BB62.
From L3 Require lin3c1_cchild lin3e0_fastphi.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3s7_blk lin3s7_cells lin3s7_child lin3s8_bor lin3s8_chain lin3s8_absorb.
From Coq Require Import List Arith Lia ZArith NArith Bool.
Import ListNotations.
Local Open Scope N_scope.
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
    assert (Hm : 2 <= m) by lia.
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
  set (e := N.log2 (3 * Lj + 1)) in *.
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

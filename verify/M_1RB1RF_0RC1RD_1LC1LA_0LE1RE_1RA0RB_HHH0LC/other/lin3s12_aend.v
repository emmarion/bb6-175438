From BusyCoq Require BB62.
From L3 Require lin3d14_kappa lin3m2_rcfg lin3s4_aend lin3s9_uo.
From BusyCoq Require Import Individual62.
From L3 Require Import lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3b2_sim lin3d32_rho lin3d32_climb lin3d32_dd lin3s10_lm.
From Coq Require Import List Arith Lia ZArith NArith Bool.
Import ListNotations.
Local Open Scope Z_scope.
Fixpoint bdig (n : nat) (V : Z) : list nat :=
  match n with O => [] | S n' => bdig n' (Z.shiftr V 2) ++ [Z.to_nat (Z.land V 3)] end.
Lemma shiftr2 V : Z.shiftr V 2 = V / 4.
Proof. rewrite Z.shiftr_div_pow2 by lia. reflexivity. Qed.
Lemma land3 V : Z.land V 3 = V mod 4.
Proof. change 3 with (Z.ones 2). rewrite Z.land_ones by lia. reflexivity. Qed.
Lemma digsZ_spec n : forall V acc,
  digsZ n V acc = if andb (0 <=? V) (V <? 4 ^ Z.of_nat n) then Some (bdig n V ++ acc) else None.
Proof.
  induction n as [|n IH]; intros V acc.
  - cbn [digsZ bdig app]. change (4 ^ Z.of_nat 0) with 1.
    destruct (Z.eqb_spec V 0) as [->|H]; [reflexivity|].
    destruct (Z.leb_spec 0 V); destruct (Z.ltb_spec V 1); cbn; try reflexivity; lia.
  - cbn [digsZ bdig]. rewrite IH. rewrite shiftr2, land3.
    pose proof (Z.pow_pos_nonneg 4 (Z.of_nat n) ltac:(lia) ltac:(lia)) as Hp.
    rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia.
    pose proof (Z.div_mod V 4 ltac:(lia)) as Hd. pose proof (Z.mod_pos_bound V 4 ltac:(lia)) as Hm.
    set (q := V / 4) in *. set (r := V mod 4) in *. set (M := 4 ^ Z.of_nat n) in *.
    destruct (Z.leb_spec 0 q); destruct (Z.ltb_spec q M); destruct (Z.leb_spec 0 V);
      destruct (Z.ltb_spec V (4 * M)); cbn [andb];
      first [reflexivity | (rewrite <- app_assoc; reflexivity) | (exfalso; lia)].
Qed.
Lemma bdig_mod k : forall V, bdig k V = bdig k (V mod 4 ^ Z.of_nat k).
Proof.
  induction k as [|k IH]; intro V; [reflexivity|].
  cbn [bdig]. rewrite !shiftr2, !land3. rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia.
  pose proof (Z.pow_pos_nonneg 4 (Z.of_nat k) ltac:(lia) ltac:(lia)) as Hp.
  rewrite Z.rem_mul_r by lia.
  set (X := (V / 4) mod 4 ^ Z.of_nat k).
  pose proof (Z.mod_pos_bound V 4 ltac:(lia)).
  replace ((V mod 4 + 4 * X) / 4) with X.
  2:{ rewrite Z.add_comm, Z.mul_comm, Z.div_add_l by lia. rewrite Z.div_small by lia. lia. }
  replace ((V mod 4 + 4 * X) mod 4) with (V mod 4).
  2:{ rewrite Z.mul_comm, Z.mod_add by lia. rewrite Z.mod_mod by lia. reflexivity. }
  rewrite (IH (V / 4)). reflexivity.
Qed.
Lemma bdig_split k : forall a V, bdig (a + k) V = bdig a (V / 4 ^ Z.of_nat k) ++ bdig k V.
Proof.
  induction k as [|k IH]; intros a V.
  - rewrite Nat.add_0_r. cbn [bdig]. rewrite app_nil_r. change (4 ^ Z.of_nat 0) with 1. rewrite Z.div_1_r. reflexivity.
  - rewrite Nat.add_succ_r. cbn [bdig]. rewrite IH. rewrite app_assoc. f_equal. f_equal.
    rewrite shiftr2, Z.div_div by (try lia; apply Z.pow_pos_nonneg; lia).
    rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia. reflexivity.
Qed.
Fixpoint bdigA (n : nat) (V : Z) (acc : list nat) : list nat :=
  match n with O => acc | S n' => bdigA n' (Z.shiftr V 2) (Z.to_nat (Z.land V 3) :: acc) end.
Lemma bdigA_spec n : forall V acc, bdigA n V acc = bdig n V ++ acc.
Proof. induction n as [|n IH]; intros V acc; [reflexivity|]. cbn [bdigA bdig]. rewrite IH, <- app_assoc. reflexivity. Qed.
Fixpoint bdigC (m : nat) (V : Z) (acc : list nat) : list nat :=
  match m with O => acc | S m' => bdigC m' (Z.shiftr V 32) (bdigA 16 (Z.land V 4294967295) acc) end.
Lemma bdigC_spec m : forall V acc, bdigC m V acc = bdig (16 * m) V ++ acc.
Proof.
  induction m as [|m IH]; intros V acc; [reflexivity|].
  cbn [bdigC]. rewrite IH, bdigA_spec. change 4294967295 with (Z.ones 32). rewrite Z.land_ones by lia.
  replace (2 ^ 32) with (4 ^ Z.of_nat 16) by reflexivity.
  rewrite <- bdig_mod. replace (16 * S m)%nat with (16 * m + 16)%nat by lia.
  rewrite bdig_split, app_assoc. f_equal. f_equal. f_equal.
  rewrite Z.shiftr_div_pow2 by lia. reflexivity.
Qed.
Definition bdigF (n : nat) (V : Z) : list nat :=
  bdig (n mod 16) (Z.shiftr V (32 * Z.of_nat (n / 16))) ++ bdigC (n / 16) V [].
Lemma bdigF_eq n V : bdigF n V = bdig n V.
Proof.
  unfold bdigF. rewrite bdigC_spec, app_nil_r.
  assert (E : bdig n V = bdig (n mod 16 + 16 * (n / 16)) V)
    by (f_equal; pose proof (Nat.div_mod_eq n 16); lia).
  rewrite E, bdig_split. f_equal. f_equal.
  rewrite Z.shiftr_div_pow2 by lia. rewrite Nat2Z.inj_mul.
  replace (4 ^ (Z.of_nat 16 * Z.of_nat (n / 16))) with (2 ^ (32 * Z.of_nat (n / 16))); [reflexivity|].
  replace 4 with (2 ^ 2) by reflexivity. rewrite <- Z.pow_mul_r by lia. f_equal. lia.
Qed.
Definition digsF (n : nat) (V : Z) (acc : list nat) : option (list nat) :=
  if andb (0 <=? V) (negb (4 ^ Z.of_nat n <=? V)) then Some (bdigF n V ++ acc) else None.
Lemma digsF_eq n V acc : digsF n V acc = digsZ n V acc.
Proof. unfold digsF. rewrite digsZ_spec, bdigF_eq, Z.ltb_antisym. reflexivity. Qed.
Definition candF (P : nat) (f : Z) : list (nat * list ps) :=
  let V := Z.shiftr (f mod 4 - f) 2 in
  (match digsF (S P) V [] with Some (d :: ds) => if (d <=? 1)%nat then [(1 - d, map letter ds)%nat] else [] | _ => [] end) ++
  (match digsF (S P) (V + 1) [] with
   | Some (d :: ds) => if (d <=? 1)%nat then [(1 - d, removelast (map letter ds) ++ [pDp])%nat] else []
   | _ => [] end).
Lemma candF_eq P f : candF P f = cand P f.
Proof. unfold candF, cand. rewrite shiftr2, !digsF_eq. reflexivity. Qed.
Definition LZ (n : nat) : Z := Z.of_nat (Lp n).
Lemma LZ_S n : LZ (S n) = 4 * LZ n + 1.
Proof. unfold LZ. cbn [Lp]. lia. Qed.
Lemma LZ_pos n : 1 <= LZ n.
Proof. induction n as [|n IH]; [reflexivity|]. rewrite LZ_S. lia. Qed.
Lemma LZ_pow n : 3 * LZ n + 1 = 4 ^ (Z.of_nat n + 1).
Proof.
  induction n as [|n IH]; [reflexivity|]. rewrite LZ_S, Nat2Z.inj_succ.
  replace (Z.succ (Z.of_nat n) + 1) with (Z.succ (Z.of_nat n + 1)) by lia.
  rewrite Z.pow_succ_r by lia. lia.
Qed.
Definition cX (x : ps) : Z := match x with pA => 3 | pB => 2 | pC => 1 | _ => 0 end.
Definition eX (x : ps) : Z := match x with pA | pB => 2 | _ => 1 end.
Definition isRes (x : ps) : bool := match x with pDp | pBp => true | _ => false end.
Fixpoint rval (w : list ps) : Z :=
  match w with
  | [] => 0
  | x :: w' => match x with pDp => 0 | pBp => 2 * LZ (length w') + 1 | _ => cX x * LZ (length w') + eX x + rval w' end
  end.
Fixpoint validE (w : list ps) : option Z :=
  match w with
  | [] => Some 1
  | x :: w' =>
      match validE w' with
      | None => None
      | Some d =>
          let l := LZ (length w') in
          match x with
          | pA => if 2 <=? d then Some (d - 1) else None
          | pB => Some (l - 1 + d)
          | pC => Some (2 * l + d)
          | pD => Some (3 * l + d)
          | pDp => if d =? 1 then Some (4 * l + 1) else None
          | pBp => if d =? 1 then Some (2 * l) else None
          end
      end
  end.
Theorem rhoT_val w :
  rhoT w = match validE w with Some _ => Some (rval w, LZ (length w)) | None => None end /\
  (forall d, validE w = Some d -> d = LZ (length w) - rval w).
Proof.
  induction w as [|x w [IH1 IH2]].
  - split; [reflexivity|]. intros d H. cbn in H. injection H as <-. reflexivity.
  - rewrite rhoT_cons, IH1. cbn [validE length]. rewrite LZ_S.
    destruct (validE w) as [d|] eqn:Ev; [|split; [reflexivity|discriminate]].
    specialize (IH2 d eq_refl).
    destruct x; cbn [rval cX eX]; remember (LZ (length w)) as l eqn:El.
    + destruct (Z.leb_spec (rval w + 2) l); destruct (Z.leb_spec 2 d); try lia.
      * split; [reflexivity|]. intros d' Hd. pose proof (f_equal (fun o => match o with Some x => x | None => 0 end) Hd) as Hd2. cbv beta iota in Hd2. lia.
      * split; [reflexivity|discriminate].
    + split; [f_equal; f_equal; lia|]. intros d' Hd. pose proof (f_equal (fun o => match o with Some x => x | None => 0 end) Hd) as Hd2. cbv beta iota in Hd2. lia.
    + destruct (Z.eqb_spec (rval w) (l - 1)); destruct (Z.eqb_spec d 1); try lia.
      * split; [reflexivity|]. intros d' Hd. pose proof (f_equal (fun o => match o with Some x => x | None => 0 end) Hd) as Hd2. cbv beta iota in Hd2. lia.
      * split; [reflexivity|discriminate].
    + split; [f_equal; f_equal; lia|]. intros d' Hd. pose proof (f_equal (fun o => match o with Some x => x | None => 0 end) Hd) as Hd2. cbv beta iota in Hd2. lia.
    + split; [f_equal; f_equal; lia|]. intros d' Hd. pose proof (f_equal (fun o => match o with Some x => x | None => 0 end) Hd) as Hd2. cbv beta iota in Hd2. lia.
    + destruct (Z.eqb_spec (rval w) (l - 1)); destruct (Z.eqb_spec d 1); try lia.
      * split; [reflexivity|]. intros d' Hd. pose proof (f_equal (fun o => match o with Some x => x | None => 0 end) Hd) as Hd2. cbv beta iota in Hd2. lia.
      * split; [reflexivity|discriminate].
Qed.
Lemma validE_pos w d : validE w = Some d -> 1 <= d.
Proof.
  revert d. induction w as [|x w IH]; intros d H; [cbn in H; injection H as <-; lia|].
  cbn [validE] in H. destruct (validE w) as [d0|]; [|discriminate]. specialize (IH d0 eq_refl).
  pose proof (LZ_pos (length w)). remember (LZ (length w)) as l eqn:El.
  pose proof (f_equal (fun o => match o with Some x => x | None => 0 end) H) as H2. cbv beta iota in H2.
  destruct x.
  - destruct (Z.leb_spec 2 d0); [lia|discriminate].
  - lia.
  - destruct (Z.eqb_spec d0 1); [lia|discriminate].
  - lia.
  - lia.
  - destruct (Z.eqb_spec d0 1); [lia|discriminate].
Qed.
Inductive vst := VS1 (l d : Z) | VS2 (d : Z) | VS3.
Definition vnorm (K l d : Z) : vst := if l <=? K then VS1 l d else if d <=? K then VS2 d else VS3.
Definition vstep (K : Z) (x : ps) (s : vst) : option vst :=
  match s with
  | VS1 l d =>
      match x with
      | pA => if 2 <=? d then Some (vnorm K (4 * l + 1) (d - 1)) else None
      | pB => Some (vnorm K (4 * l + 1) (l - 1 + d))
      | pC => Some (vnorm K (4 * l + 1) (2 * l + d))
      | pD => Some (vnorm K (4 * l + 1) (3 * l + d))
      | pDp => if d =? 1 then Some (vnorm K (4 * l + 1) (4 * l + 1)) else None
      | pBp => if d =? 1 then Some (vnorm K (4 * l + 1) (2 * l)) else None
      end
  | VS2 d =>
      match x with
      | pA => if 2 <=? d then Some (VS2 (d - 1)) else None
      | pB | pC | pD => Some VS3
      | pDp | pBp => if d =? 1 then Some VS3 else None
      end
  | VS3 => match x with pDp | pBp => None | _ => Some VS3 end
  end.
Fixpoint vrun (K : Z) (w : list ps) : option vst :=
  match w with [] => Some (vnorm K 1 1) | x :: w' => match vrun K w' with Some s => vstep K x s | None => None end end.
Definition vrel (K : Z) (w : list ps) (s : vst) : Prop :=
  match s with
  | VS1 l d => l = LZ (length w) /\ validE w = Some d
  | VS2 d => K < LZ (length w) /\ validE w = Some d
  | VS3 => K < LZ (length w) /\ exists d, validE w = Some d /\ K - Z.of_nat (length w) <= d
  end.
Lemma vnorm_rel K w l d : l = LZ (length w) -> validE w = Some d -> vrel K w (vnorm K l d) \/ False.
Proof.
  intros El Ev. left. unfold vnorm. destruct (Z.leb_spec l K); [cbn; auto|].
  destruct (Z.leb_spec d K); cbn; [split; [lia|exact Ev]|].
  split; [lia|]. exists d. split; [exact Ev|lia].
Qed.
Lemma vs1_step K x w d : validE w = Some d ->
  match vstep K x (VS1 (LZ (length w)) d) with Some s => vrel K (x :: w) s | None => validE (x :: w) = None end.
Proof.
  intro Ev. pose proof (LZ_S (length w)) as HS.
  assert (G : forall d', validE (x :: w) = Some d' -> vrel K (x :: w) (vnorm K (4 * LZ (length w) + 1) d')).
  { intros d' E'. destruct (vnorm_rel K (x :: w) (4 * LZ (length w) + 1) d' ltac:(cbn [length]; lia) E') as [H|[]].
    exact H. }
  destruct x; cbn [vstep]; [destruct (Z.leb_spec 2 d) | | destruct (Z.eqb_spec d 1) | | | destruct (Z.eqb_spec d 1)];
    try (apply G; cbn [validE]; rewrite Ev; cbv zeta;
         first [rewrite (proj2 (Z.leb_le 2 d)) by lia | rewrite (proj2 (Z.eqb_eq d 1)) by lia | idtac]; reflexivity);
    cbn [validE]; rewrite Ev; cbv zeta;
    first [rewrite (proj2 (Z.leb_gt 2 d)) by lia | rewrite (proj2 (Z.eqb_neq d 1)) by lia]; reflexivity.
Qed.
Ltac vfin Ev := cbn [vrel length validE]; rewrite Ev; cbv zeta.
Lemma vs2_step K x w d : K < LZ (length w) -> validE w = Some d ->
  match vstep K x (VS2 d) with Some s => vrel K (x :: w) s | None => validE (x :: w) = None end.
Proof.
  intros HK Ev. pose proof (LZ_S (length w)). pose proof (LZ_pos (length w)). pose proof (validE_pos _ _ Ev).
  destruct x; cbn [vstep].
  - destruct (Z.leb_spec 2 d).
    + vfin Ev. rewrite (proj2 (Z.leb_le 2 d)) by lia. split; [lia|reflexivity].
    + cbn [validE]. rewrite Ev. cbv zeta. rewrite (proj2 (Z.leb_gt 2 d)) by lia. reflexivity.
  - vfin Ev. split; [lia|]. eexists; split; [reflexivity|lia].
  - destruct (Z.eqb_spec d 1).
    + vfin Ev. rewrite (proj2 (Z.eqb_eq d 1)) by lia. split; [lia|]. eexists; split; [reflexivity|lia].
    + cbn [validE]. rewrite Ev. cbv zeta. rewrite (proj2 (Z.eqb_neq d 1)) by lia. reflexivity.
  - vfin Ev. split; [lia|]. eexists; split; [reflexivity|lia].
  - vfin Ev. split; [lia|]. eexists; split; [reflexivity|lia].
  - destruct (Z.eqb_spec d 1).
    + vfin Ev. rewrite (proj2 (Z.eqb_eq d 1)) by lia. split; [lia|]. eexists; split; [reflexivity|lia].
    + cbn [validE]. rewrite Ev. cbv zeta. rewrite (proj2 (Z.eqb_neq d 1)) by lia. reflexivity.
Qed.
Lemma vs3_step K x w d : Z.of_nat (length w) + 3 <= K -> K < LZ (length w) -> validE w = Some d ->
  K - Z.of_nat (length w) <= d ->
  match vstep K x VS3 with Some s => vrel K (x :: w) s | None => validE (x :: w) = None end.
Proof.
  intros HK0 HK Ev Hd. pose proof (LZ_S (length w)). pose proof (LZ_pos (length w)). pose proof (validE_pos _ _ Ev).
  destruct x; cbn [vstep].
  - vfin Ev. rewrite (proj2 (Z.leb_le 2 d)) by lia. split; [lia|]. eexists; split; [reflexivity|lia].
  - vfin Ev. split; [lia|]. eexists; split; [reflexivity|lia].
  - cbn [validE]. rewrite Ev. cbv zeta. rewrite (proj2 (Z.eqb_neq d 1)) by lia. reflexivity.
  - vfin Ev. split; [lia|]. eexists; split; [reflexivity|lia].
  - vfin Ev. split; [lia|]. eexists; split; [reflexivity|lia].
  - cbn [validE]. rewrite Ev. cbv zeta. rewrite (proj2 (Z.eqb_neq d 1)) by lia. reflexivity.
Qed.
Lemma vrun_rel K w : Z.of_nat (length w) + 2 <= K ->
  match vrun K w with Some s => vrel K w s | None => validE w = None end.
Proof.
  induction w as [|x w IH]; intro HK.
  - cbn [vrun]. destruct (vnorm_rel K [] 1 1 eq_refl eq_refl) as [H|[]]. exact H.
  - cbn [length] in HK. rewrite Nat2Z.inj_succ in HK. specialize (IH ltac:(lia)).
    cbn [vrun].
    destruct (vrun K w) as [s|]; [|cbn [validE]; rewrite IH; reflexivity].
    destruct s as [l d|d|]; cbn [vrel] in IH.
    + destruct IH as [El Ev]. subst l. exact (vs1_step K x w d Ev).
    + destruct IH as [HKl Ev]. exact (vs2_step K x w d HKl Ev).
    + destruct IH as [HKl [d [Ev Hd]]]. exact (vs3_step K x w d ltac:(lia) HKl Ev Hd).
Qed.
Definition validF (w : list ps) : bool :=
  match vrun (Z.of_nat (length w) + 3) w with Some _ => true | None => false end.
Lemma validF_spec w : validF w = match validE w with Some _ => true | None => false end.
Proof.
  unfold validF. pose proof (vrun_rel (Z.of_nat (length w) + 3) w ltac:(lia)) as H.
  destruct (vrun _ w) as [s|]; [|rewrite H; reflexivity].
  destruct s; cbn [vrel] in H; [destruct H as [_ ->]|destruct H as [_ ->]|destruct H as [_ [d [-> _]]]]; reflexivity.
Qed.
Fixpoint sig (b : nat) (u : list ps) : Z :=
  match u with [] => 0 | x :: u' => cX x * LZ (b + length u') + eX x + sig b u' end.
Fixpoint BE (u : list ps) : Z := match u with [] => 0 | x :: u' => cX x * 4 ^ Z.of_nat (length u') + BE u' end.
Fixpoint Cs (u : list ps) : Z := match u with [] => 0 | x :: u' => cX x + Cs u' end.
Fixpoint Es (u : list ps) : Z := match u with [] => 0 | x :: u' => eX x + Es u' end.
Lemma cX_bound x : 0 <= cX x <= 3.
Proof. destruct x; cbn; lia. Qed.
Lemma rval_app u r : forallb (fun x => negb (isRes x)) u = true -> rval (u ++ r) = sig (length r) u + rval r.
Proof.
  induction u as [|x u IH]; intro H; [reflexivity|].
  cbn [forallb] in H. apply andb_prop in H as [Hx H].
  cbn [app sig]. specialize (IH H).
  destruct x; cbn in Hx; try discriminate; cbn [rval]; rewrite IH, length_app, (Nat.add_comm (length u)); ring.
Qed.
Lemma sig_closed b u : 3 * (sig b u - Es u) = 4 ^ (Z.of_nat b + 1) * BE u - Cs u /\ 0 <= sig b u - Es u.
Proof.
  induction u as [|x u [IH1 IH2]]; [cbn; lia|].
  cbn [sig Es BE Cs length]. pose proof (LZ_pow (b + length u)) as HL. pose proof (LZ_pos (b + length u)).
  pose proof (cX_bound x).
  assert (E : 4 ^ (Z.of_nat b + 1) * 4 ^ Z.of_nat (length u) = 4 ^ (Z.of_nat (b + length u) + 1)).
  { rewrite <- Z.pow_add_r by lia. f_equal. lia. }
  split; [|nia].
  rewrite Z.mul_add_distr_l, Z.mul_assoc, (Z.mul_comm (4 ^ (Z.of_nat b + 1)) (cX x)), <- Z.mul_assoc, E.
  rewrite <- HL. nia.
Qed.
Lemma BE_app a b : BE (a ++ b) = BE a * 4 ^ Z.of_nat (length b) + BE b.
Proof.
  induction a as [|x a IH]; [cbn; lia|].
  cbn [app BE length]. rewrite IH, length_app, Nat2Z.inj_add, Z.pow_add_r by lia. ring.
Qed.
Definition hstep (a : Z) (x : ps) : Z := 4 * a + cX x.
Lemma hstep_spec u : forall acc, fold_left hstep u acc = acc * 4 ^ Z.of_nat (length u) + BE u.
Proof.
  induction u as [|x u IH]; intro acc; [cbn; lia|].
  cbn [fold_left length BE]. rewrite IH. unfold hstep. rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia. ring.
Qed.
Fixpoint BEacc (fuel : nat) (acc : Z) (u : list ps) : Z :=
  match fuel with
  | O => acc * 4 ^ Z.of_nat (length u) + BE u
  | S f => match u with
           | [] => acc
           | _ => let c := firstn 16 u in BEacc f (acc * 4 ^ Z.of_nat (length c) + fold_left hstep c 0) (skipn 16 u)
           end
  end.
Lemma BEacc_spec f : forall acc u, BEacc f acc u = acc * 4 ^ Z.of_nat (length u) + BE u.
Proof.
  induction f as [|f IH]; intros acc u; [reflexivity|].
  destruct u as [|x u']; [cbn; lia|].
  cbn [BEacc]. rewrite IH, hstep_spec. set (u := x :: u').
  replace (length u) with (length (firstn 16 u) + length (skipn 16 u))%nat
    by (rewrite <- length_app, firstn_skipn; reflexivity).
  replace (BE u) with (BE (firstn 16 u ++ skipn 16 u)) by (rewrite firstn_skipn; reflexivity).
  rewrite BE_app, Nat2Z.inj_add, Z.pow_add_r by lia. ring.
Qed.
Definition BEc (u : list ps) : Z := BEacc (length u) 0 u.
Lemma BEc_eq u : BEc u = BE u.
Proof. unfold BEc. rewrite BEacc_spec. lia. Qed.
Fixpoint splitR (w : list ps) : list ps * list ps :=
  match w with
  | [] => ([], [])
  | x :: w' => if isRes x then ([], w) else let '(u, r) := splitR w' in (x :: u, r)
  end.
Definition r0 (r : list ps) : Z := match r with pBp :: v => 2 * Z.of_N (LpN (length v)) + 1 | _ => 0 end.
Lemma LpN_LZ n : Z.of_N (LpN n) = LZ n.
Proof. unfold LZ. rewrite LpN_eq. apply nat_N_Z. Qed.
Lemma splitR_spec w : let '(u, r) := splitR w in
  w = u ++ r /\ forallb (fun x => negb (isRes x)) u = true /\ rval r = r0 r.
Proof.
  induction w as [|x w IH]; [cbn; auto|].
  cbn [splitR]. destruct (isRes x) eqn:Hx.
  - split; [reflexivity|]. split; [reflexivity|]. unfold r0. rewrite LpN_LZ.
    destruct x; cbn in Hx; try discriminate; reflexivity.
  - destruct (splitR w) as [u r]. destruct IH as (-> & Hu & Hr).
    split; [reflexivity|]. split; [cbn [forallb]; rewrite Hx, Hu; reflexivity|exact Hr].
Qed.
Definition rvalF (w : list ps) : Z :=
  let '(u, r) := splitR w in
  Z.of_N (N.div (Z.to_N (4 ^ (Z.of_nat (length r) + 1) * BEc u - Cs u)) 3) + Es u + r0 r.
Lemma rvalF_eq w : rvalF w = rval w.
Proof.
  unfold rvalF. pose proof (splitR_spec w) as H. destruct (splitR w) as [u r]. destruct H as (-> & Hu & Hr).
  rewrite rval_app by exact Hu. rewrite Hr, BEc_eq.
  destruct (sig_closed (length r) u) as [E1 E2]. rewrite <- E1.
  rewrite N2Z.inj_div, Z2N.id by lia. change (Z.of_N 3) with 3.
  rewrite Z.mul_comm, Z.div_mul by lia. lia.
Qed.
Definition rhoTF (w : list ps) : option (Z * Z) :=
  if validF w then Some (rvalF w, Z.of_N (LpN (length w))) else None.
Theorem rhoTF_eq w : rhoTF w = rhoT w.
Proof.
  unfold rhoTF. rewrite validF_spec, rvalF_eq, LpN_LZ. destruct (rhoT_val w) as [H _]. rewrite H.
  destruct (validE w); reflexivity.
Qed.
Definition contactChkF (P : nat) (f : Z) (h : nat) (w : list ps) : bool :=
  match rhoTF w with
  | None => false
  | Some (r, l) =>
      (Nat.eqb (length w) P) && (Nat.leb h 1) && negb (hasBp w) &&
      ((Ud P h w r l + f =? 0) || (Ud P h w r l + f =? 2))
  end.
Lemma contactChkF_eq P f h w : contactChkF P f h w = contactChk P f h w.
Proof. unfold contactChkF, contactChk. rewrite rhoTF_eq. reflexivity. Qed.
Definition gapOfF (P : nat) (f : Z) (h : nat) (w : list ps) : nat :=
  match rhoTF w with None => 0%nat | Some (r, l) => Z.to_nat (Ud P h w r l + f) end.
Lemma gapOfF_eq P f h w : gapOfF P f h w = gapOf P f h w.
Proof. unfold gapOfF, gapOf. rewrite rhoTF_eq. reflexivity. Qed.
Definition outWF (h : nat) (w : list ps) (g : nat) : option (nat * list ps) :=
  let '(w', c, e) := rnd (w ++ [if Nat.eqb g 0 then pC else pDp]) in
  let h' := if c then S h else h in
  match andb e (Nat.leb h' 1), rhoTF w' with
  | true, Some _ => Some (h', w')
  | _, _ => None
  end.
Lemma outWF_eq h w g : outWF h w g = outW h w g.
Proof. unfold outWF, outW. destruct (rnd _) as [[w' c] e]. rewrite rhoTF_eq. reflexivity. Qed.
Fixpoint firstOKF (P : nat) (f : Z) (cs : list (nat * list ps)) : option (nat * list ps) :=
  match cs with
  | [] => None
  | (h, w) :: cs' =>
      if contactChkF P f h w then
        match outWF h w (gapOfF P f h w) with Some o => Some o | None => firstOKF P f cs' end
      else firstOKF P f cs'
  end.
Lemma firstOKF_eq P f cs : firstOKF P f cs = firstOK P f cs.
Proof.
  induction cs as [|[h w] cs IH]; [reflexivity|]. cbn [firstOKF firstOK].
  rewrite contactChkF_eq, gapOfF_eq, outWF_eq, IH. reflexivity.
Qed.
Definition outWG (h : nat) (w : list ps) (g : nat) : option (nat * list ps) :=
  let '(w', c, e) := rnd (w ++ [if Nat.eqb g 0 then pC else pDp]) in
  let h' := if c then S h else h in
  if andb (andb e (Nat.leb h' 1)) (validF w') then Some (h', w') else None.
Lemma outWG_eq h w g : outWG h w g = outW h w g.
Proof.
  rewrite <- outWF_eq. unfold outWG, outWF. destruct (rnd _) as [[w' c] e]. unfold rhoTF.
  destruct (andb e _), (validF w'); reflexivity.
Qed.
Fixpoint dsw (w : list ps) : nat := match w with [] => 0%nat | x :: w' => (dsum (pdig x) + dsw w')%nat end.
Lemma dsw_eq w : dsum (dg w) = dsw w.
Proof. induction w as [|x w IH]; [reflexivity|]. cbn [dg dsw]. rewrite lin3d14_kappa.dsum_app, IH. reflexivity. Qed.
Definition UdF (P h : nat) (w : list ps) (r l : Z) : Z :=
  (3 * r + (if Nat.eqb h 0 then 3 * l else 0) - 2 * Z.of_nat P + 1 - Z.of_nat h - Z.of_nat (dsw w))%Z.
Lemma UdF_eq P h w r l : UdF P h w r l = Ud P h w r l.
Proof. unfold UdF, Ud. rewrite dsw_eq. reflexivity. Qed.
Fixpoint firstOKG (P : nat) (f : Z) (cs : list (nat * list ps)) : option (nat * list ps) :=
  match cs with
  | [] => None
  | (h, w) :: cs' =>
      match rhoTF w with
      | None => firstOKG P f cs'
      | Some (r, l) =>
          let g := (UdF P h w r l + f)%Z in
          if (Nat.eqb (length w) P) && (Nat.leb h 1) && negb (hasBp w) && ((g =? 0)%Z || (g =? 2)%Z) then
            match outWG h w (Z.to_nat g) with Some o => Some o | None => firstOKG P f cs' end
          else firstOKG P f cs'
      end
  end.
Lemma firstOKG_eq P f cs : firstOKG P f cs = firstOK P f cs.
Proof.
  rewrite <- firstOKF_eq. induction cs as [|[h w] cs IH]; [reflexivity|]. cbn [firstOKG firstOKF].
  unfold contactChkF, gapOfF. destruct (rhoTF w) as [[r l]|]; [|exact IH]. cbv zeta.
  rewrite UdF_eq, outWG_eq, <- outWF_eq, IH. reflexivity.
Qed.
Lemma firstOKG_app P f a b : firstOKG P f (a ++ b) = match firstOKG P f a with Some o => Some o | None => firstOKG P f b end.
Proof.
  induction a as [|[h w] a IH]; [reflexivity|]. cbn [app firstOKG].
  destruct (rhoTF w) as [[r l]|]; [|exact IH]. cbv zeta.
  destruct (_ && _)%bool; [|exact IH]. destruct (outWG _ _ _); [reflexivity|exact IH].
Qed.
Definition candF1 (P : nat) (f : Z) : list (nat * list ps) :=
  match digsF (S P) (Z.shiftr (f mod 4 - f) 2) [] with
  | Some (d :: ds) => if (d <=? 1)%nat then [(1 - d, map letter ds)%nat] else [] | _ => [] end.
Definition candF2 (P : nat) (f : Z) : list (nat * list ps) :=
  match digsF (S P) (Z.shiftr (f mod 4 - f) 2 + 1) [] with
  | Some (d :: ds) => if (d <=? 1)%nat then [(1 - d, removelast (map letter ds) ++ [pDp])%nat] else []
  | _ => [] end.
Lemma candF_split P f : candF P f = candF1 P f ++ candF2 P f.
Proof. reflexivity. Qed.
Definition firstOKL (P : nat) (f : Z) : option (nat * list ps) :=
  match firstOKG P f (candF1 P f) with Some o => Some o | None => firstOKG P f (candF2 P f) end.
Lemma firstOKL_eq P f : firstOKL P f = firstOK P f (cand P f).
Proof. unfold firstOKL. rewrite <- firstOKG_app, <- candF_split, candF_eq, firstOKG_eq. reflexivity. Qed.
Fixpoint climbChkG (P : nat) (f : Z) (Hz : list Z) (o : nat * list ps) : option (nat * Z * (nat * list ps)) :=
  match Hz with
  | [] => Some (P, f, o)
  | H :: Hz' =>
      if andb (andb (Z.leb f 2) (Z.even f)) (Z.leb 4 H) then
        match firstOKL P f with
        | None => None
        | Some o' => climbChkG (S P) (4 * f + H - 4)%Z Hz' o'
        end
      else None
  end.
Lemma climbChkG_eq Hz : forall P f o, climbChkG P f Hz o = climbChk P f Hz o.
Proof.
  induction Hz as [|H Hz IH]; intros P f o; [reflexivity|]. cbn [climbChkG climbChk].
  destruct (andb _ _); [|reflexivity].
  rewrite firstOKL_eq. destruct (firstOK _ _ _); [apply IH|reflexivity].
Qed.
Definition aendChkG (P : nat) (f : Z) (q k : nat) : option (list ps * Z * nat) :=
  match climbChkG P f (hcZ q) (0%nat, []) with
  | Some (Pt, ft, (h, w)) => if andb (Z.leb ft 2) (Z.eqb (ft mod 4) 2) then ddChk Pt ft h w k else None
  | None => None
  end.
Lemma aendChkG_eq P f q k : aendChkG P f q k = aendChk P f q k.
Proof. unfold aendChkG, aendChk. rewrite climbChkG_eq. reflexivity. Qed.
Local Close Scope Z_scope.
Definition try_aend4_vF (v : lmv) (c : rcfg) : option (rcfg * N) :=
  if N.eqb (vn v) 2 then
    let P := vP v in
    if (vmem v && tail_eqb (vT v) t1)%bool then
    match vR v with
    | (S0, G) :: Rt =>
      let q0 := (lin3m2_rcfg.nmk Rt - 1)%nat in
      match lin3s4_aend.hcm q0 Rt with
      | Some ((S0, Gd) :: Rr) =>
        match aendChkG P ((Z.of_N G - lin3s9_uo.UoQ P) + lin3m2_rcfg.c1F P)%Z q0 2 with
        | Some (wb, _, u) =>
          if (N.of_nat (4 + u) <=? Gd)%N then
            let XB := (2 :: dg wb ++ [0])%nat in
            Some (lm_out (vL0 v) (lin3m2_rcfg.nBN (vDg v) XB G q0 u) (enc XB) tE (pushn S0 (Gd - N.of_nat (4 + u)) Rr), 0%N)
          else None
        | None => None
        end
      | _ => None
      end
    | _ => None
    end
    else None
  else None.
Theorem try_aend4_vF_eq v c : try_aend4_vF v c = try_aend4_v v c.
Proof.
  unfold try_aend4_vF, try_aend4_v. destruct (N.eqb (vn v) 2); [|reflexivity]. cbv zeta.
  destruct (vmem v && tail_eqb (vT v) t1)%bool; [|reflexivity].
  destruct (vR v) as [|[[] G] Rt]; try reflexivity.
  destruct (lin3s4_aend.hcm _ Rt) as [[|[[] Gd] Rr]|]; try reflexivity.
  rewrite aendChkG_eq. reflexivity.
Qed.

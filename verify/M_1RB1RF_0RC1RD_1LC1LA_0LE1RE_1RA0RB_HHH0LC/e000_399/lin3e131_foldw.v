From BusyCoq Require BB62 Helper TM.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3k_phi lin3b1_jump lin3c3_marker lin3d25_train lin3e50_btrain lin3e17_val lin3e82_word lin3e51_wake lin3e51_wakef lin3e51_vbf lin3e51_sweepv lin3e93_frz lin3e93_sweep lin3e107_sweep.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e107_cfold lin3e126_foldz lin3e131_frzt1 lin3e131_frzv3.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition mv3Z (n P : Z) : Z := (2 * (n + 1) * (P + 6))%Z.
Lemma mv3_Z n P : mv3Z (Z.of_nat n) (Z.of_nat P) = Z.of_nat (mv3 n P). Proof. unfold mv3Z, mv3. lia. Qed.
Definition isW (s : sst) : bool :=
  match s with
  | (K1, _, _, Iv) => Nat.eqb (bres Iv) 1
  | (KV, _, _, Iv) => (Nat.eqb (bres Iv) 2 || Nat.eqb (bres Iv) 3)%bool
  | _ => false
  end.
Definition pW (s : sst) (p : nat) : nat := if isW s then p else pZ s p.
Definition bnW (s : sst) (p : nat) : N := if isW s then bneed p else bnZ s p.
Definition frz1F (Hd : list nat) (q : nat) (Iv : Z) (p : nat) : option sst :=
  let L := lval Hd q Iv in let qz := Z.of_nat q in let room := Z.of_N (6 * LpN p) in
  match Hd with
  | [hd] => if ((Z.of_nat hd <=? 1) && (8 <=? L) && (2 * L + 4 * (mfZ qz + 1) + 12 * qz + 44 <=? 8 * p4 q * (Z.of_nat hd + 1))
                && (4 * (mfZ qz + 1) + 12 * qz + 18 <=? room))%Z
            then Some (K1, [], S q, -2 * Iv - 34 + 8 * p4 q - (room - 6))%Z else None
  | _ => let F := (-2 * Iv - 34 + 4 * p4 q)%Z in let cb := (4 * (mfZ qz + 1) + 32 * qz + 8)%Z in
         if ((1 <=? qz) && (8 <=? L) && (2 * L + 4 * (mfZ qz + 1) + 32 * qz + 40 <=? 8 * p4 q) && (cb + 6 <=? room))%Z
         then (if (0 <=? F - cb)%Z then Some (K1, [0%nat], q, F - (room - 6))%Z
               else if (F <? -5 * qz)%Z then Some (K1, [1%nat], q, F - (room - 6))%Z else None)
         else None
  end.
Definition frzv3F (Hd : list nat) (q : nat) (Iv : Z) (p : nat) : option sst :=
  let L := lval Hd q Iv in let qz := Z.of_nat q in let room := Z.of_N (6 * LpN p) in let b := Z.of_nat (bres Iv) in
  match Hd with
  | [hd] => let m := mv3Z (2 * qz) qz in
            if ((Z.of_nat hd <=? 1) && (1 <=? qz) && (24 <=? L) && (L + 8 * (m + 1) + 24 * qz <=? 4 * p4 q * (Z.of_nat hd + 1))
                && (4 * (m + 1) + 12 * qz <=? room))%Z
            then Some (KE, [], q, (- Iv + 3 * b + 4 + 4 * p4 q) / 2 - room)%Z else None
  | _ => let m := mv3Z (2 * qz - 1) qz in let F := ((- Iv + 3 * b + 4 + 2 * p4 q) / 2)%Z in let cb := (4 * (m + 1) + 32 * qz)%Z in
         if ((2 <=? qz) && (24 <=? L) && (L + 8 * (m + 1) + 64 * qz <=? 4 * p4 q) && (cb <=? room))%Z
         then (if (0 <=? F - cb)%Z then Some (KE, [0%nat], (q - 1)%nat, F - room)%Z
               else if (F <? -5 * (qz - 1))%Z then Some (KE, [1%nat], (q - 1)%nat, F - room)%Z else None)
         else None
  end.
Definition vfrzW (s : sst) (p : nat) (g2 : N) : option sst :=
  match s with
  | (K1, Hd, q, Iv) => if Nat.eqb (bres Iv) 1 then (if bchk p g2 then frz1F Hd q Iv p else None) else vfrzZ s p g2
  | (KV, Hd, q, Iv) => if (Nat.eqb (bres Iv) 2 || Nat.eqb (bres Iv) 3)%bool then (if bchk p g2 then frzv3F Hd q Iv p else None) else vfrzZ s p g2
  | _ => vfrzZ s p g2
  end.
Theorem vfrzWC_ok s p g2 s1 : vfrzW s p g2 = Some s1 -> forall W G, Rep s W G -> forall l n r, exists W' G' n', Rep s1 W' G' /\
  cfgS s W l n ([S0]^^(N.to_nat G) *> fzB p ([S0]^^(N.to_nat g2) *> r)) -[tm]->*
  cfgS s1 W' l n' ([S0]^^(N.to_nat G') *> trainR (map N.to_nat (dtsN (pW s p))) (Db *> [S0]^^(N.to_nat (g2 - bnW s p)) *> r)) /\
  n' + clS s1 W' + N.to_nat G' + length (fbL (pW s p) (N.to_nat (g2 - bnW s p))) = n + clS s W + N.to_nat G + length (fzBL p (N.to_nat g2)).
Proof.
  destruct s as [[[k Hd] q] Iv]. intros HV W G HR. unfold vfrzW in HV. unfold pW, bnW, isW.
  destruct k; try exact (vfrzZC_ok _ p g2 s1 HV W G HR).
  -
    destruct (Nat.eqb (bres Iv) 1) eqn:CO; [|exact (vfrzZC_ok _ p g2 s1 HV W G HR)].
    pose proof HR as (Hne & LW & HH & HE). cbn [cfgS clS kT isV] in *. apply Nat.eqb_eq in CO.
    destruct (bchk p g2) eqn:CB; [|discriminate]. unfold frz1F in HV. cbv zeta in HV.
    destruct (bchk_ok p g2 CB) as (Hp & Hg2 & _ & HN).
    assert (Eg : N.to_nat g2 = N.to_nat (bneed p) + N.to_nat (g2 - bneed p)) by lia.
    assert (ER : Z.of_N (6 * LpN p) = Z.of_nat (6 * Lp p)) by (rewrite LpN_eq; lia).
    rewrite dts_dtsN, Eg. change (trainR (dts p) (Db *> [S0]^^(N.to_nat (g2 - bneed p)) *> ?r)) with (fbehind p (N.to_nat (g2 - bneed p)) r).
    set (g := N.to_nat (g2 - bneed p)) in *. set (Nb := N.to_nat (bneed p)) in *.
    destruct Hd as [|hd [|hd2 Hd]]; [| |discriminate HH].
    + destruct ((1 <=? Z.of_nat q) && (8 <=? lval [] q Iv) && (2 * lval [] q Iv + 4 * (mfZ (Z.of_nat q) + 1) + 32 * Z.of_nat q + 40 <=? 8 * p4 q)
                && (4 * (mfZ (Z.of_nat q) + 1) + 32 * Z.of_nat q + 8 + 6 <=? Z.of_N (6 * LpN p)))%Z eqn:C; [|discriminate]. bools.
      destruct (landingC K1 [] q Iv W G HR ltac:(lia)) as (X & HXne & LX & EX & EL & R). rewrite ?p4_eq, ?mq_Z, ?md_Z, ?mr_Z, ?mf_Z in *.
      rewrite CO in *.
      destruct (frozen_t1_g1_law_nil p Hp Nb g HN X ltac:(lia) ltac:(lia) ltac:(rewrite LX; lia) ltac:(rewrite LX; lia))
        as (h' & Z & kk & c & Hh' & A1 & A2 & A3 & A4 & A5 & RL).
      rewrite LX in *.
      destruct (head_of Z h' _ A1 A2 Hh' eq_refl) as [D0 D1].
      assert (ES : s1 = (K1, [h'], q, -2 * Iv - 34 + 4 * 4 ^ Z.of_nat q - Z.of_nat (6 * Lp p - 6))%Z).
      { destruct (0 <=? -2 * Iv - 34 + 4 * 4 ^ Z.of_nat q - (4 * (Z.of_nat (mf q) + 1) + 32 * Z.of_nat q + 8))%Z eqn:C2.
        - bools. apply Some_inj in HV. subst s1. rewrite D0 by lia. repeat f_equal. lia.
        - destruct (-2 * Iv - 34 + 4 * 4 ^ Z.of_nat q <? -5 * Z.of_nat q)%Z eqn:C3; [|discriminate]. bools. apply Some_inj in HV. subst s1.
          rewrite D1 by lia. repeat f_equal. lia. }
      rewrite ES.
      apply (fin_stepC K1 [] Iv W G K1 [h'] q (-2 * Iv - 34 + 4 * 4 ^ Z.of_nat q)%Z (6 * Lp p - 6) (4 * (mf q + 1) + 32 * q + 8) X
               (fun r => fzB p ([S0]^^(Nb + g) *> r)) (fun r => fbehind p g r) _ _ (fun r => fzB_L p (Nb + g) r) (fun r => fbehind_L p g r)).
      * intros l n r. rewrite CO. apply R.
      * lia.
      * exists Z, kk, c. split; [intro E0; subst Z; cbn [length] in A3; lia|]. split; [lia|]. split; [cbn [hok]; apply Nat.leb_le; exact Hh'|].
        split; [lia|]. split; [lia|]. rewrite CO. exact RL.
    + destruct ((Z.of_nat hd <=? 1) && (8 <=? lval [hd] q Iv)
                && (2 * lval [hd] q Iv + 4 * (mfZ (Z.of_nat q) + 1) + 12 * Z.of_nat q + 44 <=? 8 * p4 q * (Z.of_nat hd + 1))
                && (4 * (mfZ (Z.of_nat q) + 1) + 12 * Z.of_nat q + 18 <=? Z.of_N (6 * LpN p)))%Z eqn:C; [|discriminate]. bools. apply Some_inj in HV.
      destruct (landingC K1 [hd] q Iv W G HR ltac:(lia)) as (X & HXne & LX & EX & EL & R). rewrite ?p4_eq, ?mq_Z, ?md_Z, ?mr_Z, ?mf_Z in *.
      rewrite CO in *.
      destruct (frozen_t1_g1_law_hd p Hp Nb g HN hd X ltac:(lia) ltac:(lia) ltac:(rewrite LX; lia) ltac:(rewrite LX; lia))
        as (Z & kk & c & A1 & A2 & A3 & A4 & A5 & RL).
      rewrite LX in *.
      assert (ES : s1 = (K1, [], S q, -2 * Iv - 34 + 8 * 4 ^ Z.of_nat q - Z.of_nat (6 * Lp p - 6))%Z).
      { subst s1. repeat f_equal. lia. }
      rewrite ES.
      apply (fin_stepC K1 [hd] Iv W G K1 [] (S q) (-2 * Iv - 34 + 8 * 4 ^ Z.of_nat q)%Z (6 * Lp p - 6) (4 * (mf q + 1) + 12 * q + 12) X
               (fun r => fzB p ([S0]^^(Nb + g) *> r)) (fun r => fbehind p g r) _ _ (fun r => fzB_L p (Nb + g) r) (fun r => fbehind_L p g r)).
      * intros l n r. rewrite CO. apply R.
      * lia.
      * exists Z, kk, c. split; [intro E0; subst Z; cbn [length] in A3; lia|]. split; [lia|]. split; [reflexivity|].
        split; [lia|]. split; [lia|]. rewrite CO. exact RL.
  -
    destruct (Nat.eqb (bres Iv) 2 || Nat.eqb (bres Iv) 3)%bool eqn:CO; [|exact (vfrzZC_ok _ p g2 s1 HV W G HR)].
    pose proof HR as (Hne & LW & HH & HE). cbn [cfgS clS kT isV] in *.
    assert (Hgg : 2 <= bres Iv <= 3) by (apply orb_true_iff in CO as [CO|CO]; apply Nat.eqb_eq in CO; lia).
    destruct (bchk p g2) eqn:CB; [|discriminate]. unfold frzv3F in HV. cbv zeta in HV.
    destruct (bchk_ok p g2 CB) as (Hp & Hg2 & _ & HN).
    assert (Eg : N.to_nat g2 = N.to_nat (bneed p) + N.to_nat (g2 - bneed p)) by lia.
    assert (ER : Z.of_N (6 * LpN p) = Z.of_nat (6 * Lp p)) by (rewrite LpN_eq; lia).
    rewrite dts_dtsN, Eg. change (trainR (dts p) (Db *> [S0]^^(N.to_nat (g2 - bneed p)) *> ?r)) with (fbehind p (N.to_nat (g2 - bneed p)) r).
    set (g := N.to_nat (g2 - bneed p)) in *. set (Nb := N.to_nat (bneed p)) in *.
    destruct Hd as [|hd [|hd2 Hd]]; [| |discriminate HH].
    + destruct ((2 <=? Z.of_nat q) && (24 <=? lval [] q Iv) && (lval [] q Iv + 8 * (mv3Z (2 * Z.of_nat q - 1) (Z.of_nat q) + 1) + 64 * Z.of_nat q <=? 4 * p4 q)
                && (4 * (mv3Z (2 * Z.of_nat q - 1) (Z.of_nat q) + 1) + 32 * Z.of_nat q <=? Z.of_N (6 * LpN p)))%Z eqn:C; [|discriminate]. bools.
      replace (2 * Z.of_nat q - 1)%Z with (Z.of_nat (2 * q - 1)) in * by lia. rewrite mv3_Z in *.
      destruct (landingC KV [] q Iv W G HR ltac:(lia)) as (X & HXne & LX & EX & EL & R). rewrite ?p4_eq in *.
      destruct (frozen_V_g23_law_nil p Hp Nb g HN (bres Iv) X Hgg ltac:(lia) ltac:(lia) ltac:(rewrite LX; lia) ltac:(rewrite LX; lia))
        as (h' & Z & kk & c & Hh' & A1 & A2 & A3 & A4 & A5 & RL).
      rewrite LX in *.
      assert (EF2 : (Eh [h'] Z + Z.of_nat c = (- Iv + 3 * Z.of_nat (bres Iv) + 4 + 2 * 4 ^ Z.of_nat q) / 2)%Z).
      { assert (E2 : (- Iv + 3 * Z.of_nat (bres Iv) + 4 + 2 * 4 ^ Z.of_nat q = 2 * (Eh [h'] Z + Z.of_nat c))%Z) by lia. rewrite E2, Z.mul_comm, Z.div_mul by lia. reflexivity. }
      destruct (head_of Z h' _ A1 A2 Hh' eq_refl) as [D0 D1].
      assert (LZ : length Z = q - 1) by lia.
      assert (ES : s1 = (KE, [h'], (q - 1)%nat, (- Iv + 3 * Z.of_nat (bres Iv) + 4 + 2 * 4 ^ Z.of_nat q) / 2 - Z.of_nat (6 * Lp p))%Z).
      { destruct (0 <=? (- Iv + 3 * Z.of_nat (bres Iv) + 4 + 2 * 4 ^ Z.of_nat q) / 2 - (4 * (Z.of_nat (mv3 (2 * q - 1) q) + 1) + 32 * Z.of_nat q))%Z eqn:C2.
        - bools. apply Some_inj in HV. subst s1. rewrite D0 by lia. repeat f_equal. lia.
        - destruct ((- Iv + 3 * Z.of_nat (bres Iv) + 4 + 2 * 4 ^ Z.of_nat q) / 2 <? -5 * (Z.of_nat q - 1))%Z eqn:C3; [|discriminate]. bools. apply Some_inj in HV. subst s1.
          rewrite D1 by lia. repeat f_equal. lia. }
      rewrite ES.
      apply (fin_stepC KV [] Iv W G KE [h'] (q - 1) ((- Iv + 3 * Z.of_nat (bres Iv) + 4 + 2 * 4 ^ Z.of_nat q) / 2)%Z (6 * Lp p) (4 * (mv3 (2 * q - 1) q + 1) + 32 * q) X
               (fun r => fzB p ([S0]^^(Nb + g) *> r)) (fun r => fbehind p g r) _ _ (fun r => fzB_L p (Nb + g) r) (fun r => fbehind_L p g r)).
      * intros l n r. apply R.
      * lia.
      * exists Z, kk, c. split; [intro E0; subst Z; cbn [length] in A3; lia|]. split; [exact LZ|]. split; [cbn [hok]; apply Nat.leb_le; exact Hh'|].
        split; [exact EF2|]. split; [lia|]. exact RL.
    + destruct ((Z.of_nat hd <=? 1) && (1 <=? Z.of_nat q) && (24 <=? lval [hd] q Iv)
                && (lval [hd] q Iv + 8 * (mv3Z (2 * Z.of_nat q) (Z.of_nat q) + 1) + 24 * Z.of_nat q <=? 4 * p4 q * (Z.of_nat hd + 1))
                && (4 * (mv3Z (2 * Z.of_nat q) (Z.of_nat q) + 1) + 12 * Z.of_nat q <=? Z.of_N (6 * LpN p)))%Z eqn:C; [|discriminate]. bools.
      apply Some_inj in HV.
      replace (2 * Z.of_nat q)%Z with (Z.of_nat (2 * q)) in * by lia. rewrite mv3_Z in *.
      destruct (landingC KV [hd] q Iv W G HR ltac:(lia)) as (X & HXne & LX & EX & EL & R). rewrite ?p4_eq in *.
      destruct (frozen_V_g23_law_hd p Hp Nb g HN (bres Iv) hd X Hgg ltac:(lia) HXne ltac:(lia) ltac:(rewrite LX; lia) ltac:(rewrite LX; lia))
        as (Z & kk & c & A1 & A2 & A3 & A4 & A5 & RL).
      rewrite LX in *.
      assert (EF2 : (Eh [] Z + Z.of_nat c = (- Iv + 3 * Z.of_nat (bres Iv) + 4 + 4 * 4 ^ Z.of_nat q) / 2)%Z).
      { assert (E2 : (- Iv + 3 * Z.of_nat (bres Iv) + 4 + 4 * 4 ^ Z.of_nat q = 2 * (Eh [] Z + Z.of_nat c))%Z) by lia. rewrite E2, Z.mul_comm, Z.div_mul by lia. reflexivity. }
      assert (ES : s1 = (KE, [], q, (- Iv + 3 * Z.of_nat (bres Iv) + 4 + 4 * 4 ^ Z.of_nat q) / 2 - Z.of_nat (6 * Lp p))%Z).
      { subst s1. repeat f_equal. lia. }
      rewrite ES.
      apply (fin_stepC KV [hd] Iv W G KE [] q ((- Iv + 3 * Z.of_nat (bres Iv) + 4 + 4 * 4 ^ Z.of_nat q) / 2)%Z (6 * Lp p) (4 * (mv3 (2 * q) q + 1) + 12 * q) X
               (fun r => fzB p ([S0]^^(Nb + g) *> r)) (fun r => fbehind p g r) _ _ (fun r => fzB_L p (Nb + g) r) (fun r => fbehind_L p g r)).
      * intros l n r. apply R.
      * lia.
      * exists Z, kk, c. split; [intro E0; subst Z; cbn [length] in A3; lia|]. split; [exact A3|]. split; [reflexivity|].
        split; [exact EF2|]. split; [lia|]. exact RL.
Qed.
Inductive witem := WO (o : zobj) | WM (h : N).
Definition itemW (it : witem) (r : side) : side := match it with WO o => objZ o r | WM h => mk6 *> [S0]^^(N.to_nat h) *> r end.
Fixpoint itemsW (its : list witem) (r : side) : side := match its with [] => r | it :: t => itemW it (itemsW t r) end.
Definition ilenW1 (it : witem) : nat := match it with WO o => olenZ1 o | WM h => 6 + N.to_nat h end.
Fixpoint ilenW (its : list witem) : nat := match its with [] => 0 | it :: t => ilenW1 it + ilenW t end.
Definition vobjW (s : sst) (o : zobj) : option sst :=
  match o with
  | ZO (OB p g2) => match vfrzW s p g2 with
                    | Some s1 => match vtrain s1 (dtsN (pW s p)) with Some s2 => vend s2 false (g2 - bnW s p) | None => None end
                    | None => None
                    end
  | _ => vobjZ s o
  end.
Definition vitemW (s : sst) (it : witem) : option sst := match it with WO o => vobjW s o | WM h => vmk s h end.
Fixpoint vsweepW (s : sst) (its : list witem) : option sst :=
  match its with [] => Some s | it :: t => match vitemW s it with Some s1 => vsweepW s1 t | None => None end end.
Theorem vobjWC_ok s o s' : vobjW s o = Some s' -> StepOKC s (objZ o) (olenZ1 o) s'.
Proof.
  intro H. destruct o as [[gs g|p g2|hs g]|hs g]; try exact (vobjZC_ok s _ s' H). cbn [vobjW objZ olenZ1] in *.
  destruct (vfrzW s p g2) as [s1|] eqn:E1; [|discriminate]. destruct (vtrain s1 (dtsN (pW s p))) as [s2|] eqn:E2; [|discriminate].
  pose proof (StepOKC_trans s1 _ _ s2 _ _ s' (vtrainC_ok (dtsN (pW s p)) s1 s2 E2) (vendC_ok s2 false (g2 - bnW s p) s' H)) as B.
  intros W G HR l n r. destruct (vfrzWC_ok s p g2 s1 E1 W G HR l n r) as (W1 & G1 & n1 & HR1 & R1 & Q1).
  destruct (B W1 G1 HR1 l n1 r) as (W2 & G2 & n2 & HR2 & R2 & Q2). exists W2, G2, n2. split; [exact HR2|]. split.
  + eapply evstep_trans; [exact R1|exact R2].
  + rewrite fbL_len in Q1. change (length (endc false)) with 14 in Q2. cbn [olen1]. lia.
Qed.
Theorem sweep_lawCW its : forall s s', vsweepW s its = Some s' -> StepOKC s (itemsW its) (ilenW its) s'.
Proof.
  induction its as [|it t IH]; intros s s' H; cbn [vsweepW] in H.
  - apply Some_inj in H. subst s'. intros W G HR l n r. exists W, G, n. split; [exact HR|]. split; [apply evstep_refl|cbn [ilenW]; lia].
  - destruct (vitemW s it) as [s1|] eqn:E; [|discriminate]. destruct it as [o|h]; cbn [vitemW] in E.
    + exact (StepOKC_trans s _ _ s1 _ _ s' (vobjWC_ok s o s1 E) (IH s1 s' H)).
    + exact (StepOKC_trans s _ _ s1 _ _ s' (StepOKC_mk s h s1 E) (IH s1 s' H)).
Qed.
Lemma vfrzX_K1 Hd q Iv p g2 s1 : vfrzX (K1, Hd, q, Iv) p g2 = Some s1 -> bres Iv = 3.
Proof.
  unfold vfrzX. cbv zeta. destruct (bchk p g2 && Nat.eqb (bres Iv) 3)%bool eqn:C; [|discriminate]. intros _.
  apply andb_true_iff in C as [_ C]. apply Nat.eqb_eq in C. exact C.
Qed.
Lemma vfrzX_KV Hd q Iv p g2 s1 : vfrzX (KV, Hd, q, Iv) p g2 = Some s1 -> bres Iv = 1.
Proof.
  unfold vfrzX. cbv zeta. destruct (bchkV p g2 && Nat.eqb (bres Iv) 1)%bool eqn:C; [|discriminate]. intros _.
  apply andb_true_iff in C as [_ C]. apply Nat.eqb_eq in C. exact C.
Qed.
Lemma vfrzZ_W s p g2 s1 : vfrzZ s p g2 = Some s1 -> vfrzW s p g2 = Some s1 /\ pW s p = pZ s p /\ bnW s p = bnZ s p.
Proof.
  destruct s as [[[k Hd] q] Iv]. intro H. unfold vfrzW, pW, bnW, isW. destruct k; try (split; [exact H|split; reflexivity]).
  - destruct (Nat.eqb (bres Iv) 1) eqn:CO; [|split; [exact H|split; reflexivity]].
    apply Nat.eqb_eq in CO. unfold vfrzZ in H. rewrite CO in H. cbn [Nat.eqb] in H. apply vfrzX_K1 in H. lia.
  - destruct (Nat.eqb (bres Iv) 2 || Nat.eqb (bres Iv) 3)%bool eqn:CO; [|split; [exact H|split; reflexivity]].
    unfold vfrzZ in H. apply vfrzX_KV in H. rewrite H in CO. discriminate CO.
Qed.
Lemma vobjZ_W s o s' : vobjZ s o = Some s' -> vobjW s o = Some s'.
Proof.
  destruct o as [[gs g|p g2|hs g]|hs g]; cbn [vobjZ vobjW]; try (intro H; exact H).
  destruct (vfrzZ s p g2) as [s1|] eqn:E; [|discriminate]. destruct (vfrzZ_W s p g2 s1 E) as (-> & -> & ->). intro H; exact H.
Qed.
Theorem vsweepZ_W os : forall s s', vsweepZ s os = Some s' -> vsweepW s (map WO os) = Some s'.
Proof.
  induction os as [|o t IH]; intros s s' H; [exact H|]. cbn [vsweepZ] in H. cbn [map vsweepW vitemW].
  destruct (vobjZ s o) as [s1|] eqn:E; [|discriminate]. rewrite (vobjZ_W s o s1 E). exact (IH s1 s' H).
Qed.
Lemma ilenW_O os : ilenW (map WO os) = olenZ os.
Proof. induction os as [|o t IH]; [reflexivity|]. cbn [map ilenW ilenW1 olenZ]. rewrite IH. reflexivity. Qed.

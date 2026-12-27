From L3 Require Import c0_to_c0_closure s_collision_to_shed.
From BusyCoq Require BB62 Helper TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3r_rules lin3r_round lin3k_phi lin3b1_jump.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump.
From Coq Require Import List Arith Lia ZArith NArith Bool.
Import ListNotations.
Local Open Scope nat_scope.
Definition r1 (w : list ps) : list ps := fst (fst (rnd w)).
Definition cr (w : list ps) : bool := snd (fst (rnd w)).
Fixpoint iterw (n : nat) (w : list ps) : list ps := match n with O => w | S n' => r1 (iterw n' w) end.
Fixpoint ccount (n : nat) (w : list ps) : nat :=
  match n with O => 0 | S n' => ccount n' w + (if cr (iterw n' w) then 1 else 0) end.
Definition canon (p : nat) (w : list ps) : Prop := exists rho, rho < Lp p /\ w = blk p rho.
Lemma rndc_len cin w : length (fst (fst (rndc cin w))) = length w.
Proof.
  induction w as [|x w IH]; [reflexivity|].
  destruct x; cbn [rndc]; try reflexivity;
    destruct (rndc cin w) as [[w' c] e]; cbn [fst length] in *; rewrite IH; reflexivity.
Qed.
Lemma r1_len w : length (r1 w) = length w.
Proof. apply rndc_len. Qed.
Lemma iterw_len n w : length (iterw n w) = length w.
Proof. induction n; cbn [iterw]; [reflexivity|]. rewrite r1_len. exact IHn. Qed.
Lemma iterw_add a b w : iterw (a + b) w = iterw a (iterw b w).
Proof. induction a; cbn [iterw plus]; [reflexivity|]. rewrite IHa. reflexivity. Qed.
Lemma iterw_S_in n w : iterw (S n) w = iterw n (r1 w).
Proof. replace (S n) with (n + 1) by lia. rewrite iterw_add. reflexivity. Qed.
Lemma ccount_S_in n : forall w, ccount (S n) w = (if cr w then 1 else 0) + ccount n (r1 w).
Proof.
  induction n as [|n IH]; intro w; [cbn; destruct (cr w); reflexivity|].
  change (ccount (S (S n)) w) with (ccount (S n) w + (if cr (iterw (S n) w) then 1 else 0)).
  rewrite IH, iterw_S_in. cbn [ccount]. lia.
Qed.
Lemma ccount_mono n m w : n <= m -> ccount n w <= ccount m w.
Proof. induction 1; [lia|]. cbn [ccount]. lia. Qed.
Definition baseZ (l : Z) (x : ps) : Z :=
  match x with
  | pDp => 1 - l | pD => 1 | pC => l + 1 | pBp => l + 2 | pB => 2 * l + 2 | pA => 3 * l + 2
  end.
Fixpoint Vz (w : list ps) : Z :=
  match w with [] => 0 | x :: w' => (baseZ (Z.of_nat (Lp (length w'))) x + Vz w')%Z end.
Lemma Lp_S_Z p : Z.of_nat (Lp (S p)) = (4 * Z.of_nat (Lp p) + 1)%Z.
Proof. cbn [Lp]. lia. Qed.
Lemma rndc_V cin w : let '(w', c, e) := rndc cin w in
  Vz w' = (Vz w - (if e then (if cin then 1 else 0) else 1) + (if c then Z.of_nat (Lp (length w)) else 0))%Z.
Proof.
  induction w as [|x w IH].
  - cbn. destruct cin; reflexivity.
  - assert (Hgen : x <> pBp -> rndc cin (x :: w) =
                   ((if snd (fst (rndc cin w)) then pinc (pre x) else pre x) :: fst (fst (rndc cin w)),
                    cy x, snd (rndc cin w)))
      by (intro Hx; destruct x; try congruence; cbn [rndc]; destruct (rndc cin w) as [[? ?] ?]; reflexivity).
    destruct (ps_eq_dec x pBp) as [->|Hx].
    + cbn [rndc Vz length baseZ]. lia.
    + rewrite (Hgen Hx). pose proof (rndc_len cin w) as HL.
      destruct (rndc cin w) as [[w' c] e]. cbn [fst snd] in *.
      cbn [Vz length]. rewrite HL, IH, Lp_S_Z. set (l := Z.of_nat (Lp (length w))).
      destruct x; try congruence; destruct c; cbn [pre pinc cy baseZ]; lia.
Qed.
Theorem rnd_V w : Vz (r1 w) = (Vz w - 1 + (if cr w then Z.of_nat (Lp (length w)) else 0))%Z.
Proof.
  unfold r1, cr, rnd. pose proof (rndc_V true w) as H.
  destruct (rndc true w) as [[w' c] e]. cbn [fst snd]. rewrite H. destruct e; lia.
Qed.
Theorem iterw_V n w :
  Vz (iterw n w) = (Vz w - Z.of_nat n + Z.of_nat (ccount n w) * Z.of_nat (Lp (length w)))%Z.
Proof.
  induction n as [|n IH]; [cbn; lia|]. cbn [iterw ccount]. rewrite rnd_V, IH, iterw_len.
  destruct (cr (iterw n w)); lia.
Qed.
Theorem Vz_blk p : forall rho, rho < Lp p -> Vz (blk p rho) = Z.of_nat rho.
Proof.
  induction p as [|p IH]; intros rho Hr.
  - cbn in Hr. assert (rho = 0) by lia. subst. reflexivity.
  - pose proof (Lp_pos p) as Hl. cbn [Lp] in Hr. set (l := Lp p) in *.
    destruct (Nat.eqb_spec rho 0) as [->|H0].
    + rewrite blkS_0. cbn [Vz]. rewrite blk_len, IH by lia. cbn [baseZ]. fold l. lia.
    + destruct (Nat.leb_spec rho l).
      * rewrite blkS_D by lia. cbn [Vz]. rewrite blk_len, IH by lia. cbn [baseZ]. lia.
      * destruct (Nat.leb_spec rho (2 * l)).
        -- rewrite blkS_C by lia. cbn [Vz]. rewrite blk_len, IH by lia. cbn [baseZ]. fold l. lia.
        -- destruct (Nat.eqb_spec rho (2 * l + 1)).
           ++ rewrite blkS_b by lia. cbn [Vz]. rewrite blk_len, IH by lia. cbn [baseZ]. fold l. lia.
           ++ destruct (Nat.leb_spec rho (3 * l + 1)).
              ** rewrite blkS_B by lia. cbn [Vz]. rewrite blk_len, IH by lia. cbn [baseZ]. fold l. lia.
              ** rewrite blkS_A by lia. cbn [Vz]. rewrite blk_len, IH by lia. cbn [baseZ]. fold l. lia.
Qed.
Lemma Vz_lower w : (Vz w + Z.of_nat (Lp (length w)) >= 2 * Z.of_nat (length w) + 1)%Z.
Proof.
  induction w as [|x w IH]; [cbn; lia|].
  cbn [Vz length]. rewrite Lp_S_Z. pose proof (Lp_pos (length w)).
  destruct x; cbn [baseZ]; lia.
Qed.
Lemma canon_r1 p w : canon p w -> canon p (r1 w).
Proof.
  intros (rho & Hr & ->). destruct (rnd_blk p rho Hr) as [e He]. unfold r1. rewrite He. cbn [fst].
  exists (predw p rho). split; [|reflexivity]. unfold predw. destruct (rho =? 0); lia.
Qed.
Lemma canon_iterw p w n : canon p w -> canon p (iterw n w).
Proof. intro H. induction n; cbn [iterw]; [exact H|]. apply canon_r1. exact IHn. Qed.
Lemma canon_cons p s x : canon p s -> x = pB \/ x = pC \/ x = pD -> canon (S p) (x :: s).
Proof.
  intros (rho & Hr & ->) Hx. pose proof (Lp_pos p). cbn [Lp].
  destruct Hx as [->|[->| ->]].
  - exists (2 * Lp p + 2 + rho). split; [cbn [Lp] in *; lia|]. rewrite blkS_B by lia. f_equal. f_equal. lia.
  - exists (Lp p + 1 + rho). split; [cbn [Lp] in *; lia|]. rewrite blkS_C by lia. f_equal. f_equal. lia.
  - exists (1 + rho). split; [cbn [Lp] in *; lia|]. rewrite blkS_D by lia. f_equal. f_equal. lia.
Qed.
Lemma r1_cons x s : x <> pBp -> r1 (x :: s) = (if cr s then pinc (pre x) else pre x) :: r1 s.
Proof.
  intro Hx. unfold r1, cr, rnd. destruct x; try congruence; cbn [rndc];
    destruct (rndc true s) as [[? ?] ?]; reflexivity.
Qed.
Lemma r1_b s : r1 (pBp :: s) = pC :: s.
Proof. reflexivity. Qed.
Theorem R1 p s x : canon p s -> canon (S p) (r1 (x :: s)).
Proof.
  intros Hs. destruct (ps_eq_dec x pBp) as [->|Hx].
  - rewrite r1_b. apply canon_cons; [exact Hs | tauto].
  - rewrite (r1_cons x s Hx). destruct Hs as (sg & Hsg & ->).
    destruct (rnd_blk p sg Hsg) as [e He]. unfold cr, r1. rewrite He. cbn [fst snd]. unfold predw.
    pose proof (Lp_pos p) as Hl. cbn [Lp]. set (l := Lp p) in *.
    destruct (Nat.eqb_spec sg 0) as [->|H0]; destruct x; try congruence; cbn [pre pinc].
    + exists (3 * l + 1). split; [cbn [Lp] in *; lia|]. rewrite blkS_B by lia. fold l. do 2 f_equal; lia.
    + exists (2 * l + 1). split; [cbn [Lp] in *; lia|]. rewrite blkS_b by lia. fold l. reflexivity.
    + exists l. split; [cbn [Lp] in *; lia|]. rewrite blkS_D by lia. fold l. do 2 f_equal; lia.
    + exists 0. split; [cbn [Lp] in *; lia|]. rewrite blkS_0. fold l. reflexivity.
    + exists (3 * l + 1). split; [cbn [Lp] in *; lia|]. rewrite blkS_B by lia. fold l. do 2 f_equal; lia.
    + exists (3 * l + 1 + sg). split; [cbn [Lp] in *; lia|]. rewrite blkS_A by lia. fold l. do 2 f_equal; lia.
    + exists (2 * l + 1 + sg). split; [cbn [Lp] in *; lia|]. rewrite blkS_B by lia. fold l. do 2 f_equal; lia.
    + exists (l + sg). split; [cbn [Lp] in *; lia|]. rewrite blkS_C by lia. fold l. do 2 f_equal; lia.
    + exists sg. split; [cbn [Lp] in *; lia|]. rewrite blkS_D by lia. fold l. do 2 f_equal; lia.
    + exists (3 * l + 1 + sg). split; [cbn [Lp] in *; lia|]. rewrite blkS_A by lia. fold l. do 2 f_equal; lia.
Qed.
Lemma carries_from_canon w n : 1 <= length w -> length w <= n <= length w + 2 ->
  canon (length w) (iterw n w) -> ccount n w <= 1.
Proof.
  intros H1 Hn (rho & Hr & HE).
  pose proof (iterw_V n w) as HV. rewrite HE, Vz_blk in HV by exact Hr.
  pose proof (Vz_lower w) as HL.
  set (L := Z.of_nat (Lp (length w))) in *. set (c := Z.of_nat (ccount n w)) in *.
  assert (Hc : (c * L < 2 * L)%Z) by lia.
  assert (HLp : (0 < L)%Z) by (unfold L; pose proof (Lp_pos (length w)); lia).
  apply Z.mul_lt_mono_pos_r in Hc; [|exact HLp]. unfold c in Hc. lia.
Qed.
Fixpoint trj (x : ps) (s : list ps) (k : nat) : ps * nat * nat :=
  match k with
  | O => (x, 0, 0)
  | S k' => let '(y, j, f) := trj x s k' in
            match y with
            | pBp => (pC, j, S f)
            | _ => ((if cr (iterw j s) then pinc (pre y) else pre y), S j, f)
            end
  end.
Lemma trj_ok x s k : let '(y, j, f) := trj x s k in iterw k (x :: s) = y :: iterw j s /\ j + f = k.
Proof.
  induction k as [|k IH]; [split; reflexivity|]. cbn [trj iterw].
  destruct (trj x s k) as [[y j] f]. destruct IH as [IH1 IH2]. rewrite IH1.
  destruct (ps_eq_dec y pBp) as [->|Hy].
  - rewrite r1_b. split; [reflexivity | lia].
  - rewrite (r1_cons y _ Hy). destruct y; try congruence; (split; [reflexivity | lia]).
Qed.
Lemma trj_inv x s p : ccount p s <= 1 -> forall k, k <= p ->
  let '(y, j, f) := trj x s k in f = 0 \/ (f = 1 /\ (y = pC \/ (y = pD /\ ccount j s = 1))).
Proof.
  intros Hc. induction k as [|k IH]; intro Hk; [left; reflexivity|].
  pose proof (trj_ok x s k) as Hok. cbn [trj].
  destruct (trj x s k) as [[y j] f]. destruct Hok as [_ Hjf].
  specialize (IH ltac:(lia)).
  assert (Hcj : ccount (S j) s <= 1) by (pose proof (ccount_mono (S j) p s ltac:(lia)); lia).
  cbn [ccount] in Hcj.
  destruct IH as [-> | (-> & [-> | (-> & Hcc)])].
  - destruct y; try (left; reflexivity). right. split; [reflexivity | left; reflexivity].
  - cbn [pre pinc]. right. split; [reflexivity|].
    destruct (cr (iterw j s)) eqn:E; [right; split; [reflexivity|] | left; reflexivity].
    cbn [ccount]. rewrite E. lia.
  - cbn [pre pinc]. right. split; [reflexivity|].
    destruct (cr (iterw j s)) eqn:E; [lia|]. right. split; [reflexivity|].
    cbn [ccount]. rewrite E. lia.
Qed.
Theorem entry w : canon (length w) (iterw (length w) w).
Proof.
  induction w as [|x s IH].
  - exists 0. split; [cbn; lia | reflexivity].
  - cbn [length]. remember (length s) as p eqn:Ep.
    assert (Hcan : forall n, p <= n -> canon p (iterw n s)).
    { intros n Hn. replace n with ((n - p) + p) by lia. rewrite iterw_add. apply canon_iterw. exact IH. }
    assert (Hc : ccount p s <= 1).
    { destruct (Nat.eq_dec p 0) as [E0|E0]; [rewrite E0; cbn; lia|].
      assert (H : ccount (p + 2) s <= 1).
      { apply carries_from_canon; [lia | lia | rewrite <- Ep; apply Hcan; lia]. }
      pose proof (ccount_mono p (p + 2) s ltac:(lia)). lia. }
    pose proof (trj_inv x s p Hc p (le_n _)) as Hinv. pose proof (trj_ok x s p) as Hok.
    cbn [iterw]. destruct (trj x s p) as [[y j] f]. destruct Hok as [Hit Hjf]. rewrite Hit.
    destruct Hinv as [-> | (-> & Hy)].
    + replace j with p by lia. apply R1. apply Hcan. lia.
    + assert (Hj : S j = p) by lia.
      assert (Hcp : ccount (S j) s <= 1) by (rewrite Hj; exact Hc). cbn [ccount] in Hcp.
      destruct Hy as [-> | (-> & Hcc)].
      * rewrite r1_cons by discriminate. cbn [pre pinc].
        change (r1 (iterw j s)) with (iterw (S j) s). rewrite Hj.
        apply canon_cons; [apply Hcan; lia|]. destruct (cr (iterw j s)); tauto.
      * rewrite r1_cons by discriminate. cbn [pre pinc].
        destruct (cr (iterw j s)) eqn:E; [lia|].
        change (r1 (iterw j s)) with (iterw (S j) s). rewrite Hj.
        apply canon_cons; [apply Hcan; lia | tauto].
Qed.
Corollary entry_after w n : length w <= n -> canon (length w) (iterw n w).
Proof.
  intro Hn. replace n with ((n - length w) + length w) by lia. rewrite iterw_add.
  apply canon_iterw. apply entry.
Qed.
Corollary carries_le1 w : 1 <= length w -> ccount (length w + 2) w <= 1.
Proof. intro H. apply carries_from_canon; [exact H | lia | apply entry_after; lia]. Qed.
Theorem entry_exact w n : length w <= n ->
  exists rho, rho < Lp (length w) /\ iterw n w = blk (length w) rho /\
  Z.of_nat rho = (Vz w - Z.of_nat n + Z.of_nat (ccount n w) * Z.of_nat (Lp (length w)))%Z.
Proof.
  intro Hn. destruct (entry_after w n Hn) as (rho & Hr & HE). exists rho. split; [exact Hr|]. split; [exact HE|].
  rewrite <- (Vz_blk _ _ Hr), <- HE. apply iterw_V.
Qed.
Lemma no_carry_iff w : (Z.of_nat (length w) <= Vz w)%Z -> ccount (length w) w = 0.
Proof.
  intro HV. destruct (entry_exact w (length w) (le_n _)) as (rho & Hr & _ & HZ).
  destruct (ccount (length w) w) as [|c] eqn:Ec; [reflexivity|].
  exfalso. rewrite Nat2Z.inj_succ in HZ. nia.
Qed.
Lemma round_plain H w T : Forall (fun x => x <= 1) H -> T = tE \/ T = t1 ->
  exists c, roundT (enc (2 :: H ++ dg w ++ [0])) T = Some (enc (addLast (cr w) (2 :: H) ++ dg (r1 w) ++ [0]), T, c).
Proof.
  intros HH HT. rewrite (bridge H w T HH HT). unfold cr, r1. destruct (rnd w) as [[w' c] e]. eexists. reflexivity.
Qed.
Lemma addLast_1 c h : addLast c [2; h] = [2; (if c then 1 else 0) + h].
Proof. destruct c; reflexivity. Qed.
Lemma iterC_S k X T : iterC (S k) X T =
  match roundT X T with
  | Some (Y, T', c) => match iterC k Y T' with Some (Z, T'', u) => Some (Z, T'', c + u) | None => None end
  | None => None end.
Proof. reflexivity. Qed.
Theorem iter_odd T : T = tE \/ T = t1 -> forall k w h, h + ccount k w <= 1 ->
  exists u, iterC k (enc (2 :: h :: dg w ++ [0])) T = Some (enc (2 :: (h + ccount k w) :: dg (iterw k w) ++ [0]), T, u).
Proof.
  intro HT. induction k as [|k IH]; intros w h Hh.
  - exists 0. cbn. rewrite Nat.add_0_r. reflexivity.
  - rewrite ccount_S_in in Hh |- *. rewrite iterw_S_in.
    assert (Hh1 : h <= 1) by (destruct (cr w); lia).
    destruct (round_plain [h] w T (Forall_cons _ Hh1 (Forall_nil _)) HT) as [c Hc].
    cbn [iterC]. change (2 :: [h] ++ dg w ++ [0]) with (2 :: h :: dg w ++ [0]) in Hc. rewrite Hc.
    rewrite addLast_1. cbn [app].
    destruct (IH (r1 w) ((if cr w then 1 else 0) + h) ltac:(destruct (cr w); lia)) as [u Hu]. rewrite Hu.
    exists (c + u).
    replace (h + ((if cr w then 1 else 0) + ccount k (r1 w))) with ((if cr w then 1 else 0) + h + ccount k (r1 w))
      by (destruct (cr w); lia). reflexivity.
Qed.
Theorem iter_odd_ovf T : T = tE \/ T = t1 -> forall k w, ccount k w = 0 -> cr (iterw k w) = true ->
  exists u, iterC (S k) (enc (2 :: 1 :: dg w ++ [0])) T = Some (enc (2 :: 2 :: dg (iterw (S k) w) ++ [0]), T, u).
Proof.
  intros HT k w Hc0 Hcr.
  destruct (iter_odd T HT k w 1 ltac:(lia)) as [u Hu]. rewrite Hc0, Nat.add_0_r in Hu.
  destruct (round_plain [1] (iterw k w) T ltac:(repeat constructor) HT) as [c Hc].
  change (2 :: [1] ++ dg (iterw k w) ++ [0]) with (2 :: 1 :: dg (iterw k w) ++ [0]) in Hc.
  rewrite Hcr, addLast_1 in Hc. cbn [app] in Hc.
  assert (Hsplit : forall k X T Z T' u Y T'' c, iterC k X T = Some (Z, T', u) -> roundT Z T' = Some (Y, T'', c) ->
            iterC (S k) X T = Some (Y, T'', u + c)).
  { clear. induction k as [|k IH]; intros X T Z T' u Y T'' c H1 H2.
    - cbn in H1. inversion H1; subst. cbn [iterC]. rewrite H2. rewrite Nat.add_0_r. reflexivity.
    - rewrite iterC_S in H1. rewrite (iterC_S (S k)). destruct (roundT X T) as [[[X1 T1'] c1]|]; [|discriminate].
      destruct (iterC k X1 T1') as [[[Z1 T2] u1]|] eqn:E1; [|discriminate]. inversion H1; subst.
      rewrite (IH _ _ _ _ _ _ _ _ E1 H2). f_equal. f_equal. lia. }
  exists (u + c). apply (Hsplit _ _ _ _ _ _ _ _ _ Hu Hc).
Qed.
Lemma phiO_hw P s : phiO P s = 2 :: fst (phiVO_hw P s) ++ dg (snd (phiVO_hw P s)) ++ [0].
Proof. unfold phiO, phiVO_hw. destruct (s =? 0); [|destruct (s <=? Lp P)]; reflexivity. Qed.
Theorem odd_target w h : h <= 1 -> (h = 0 \/ (Z.of_nat (length w) <= Vz w)%Z) ->
  h + ccount (length w) w <= 1 /\
  exists s, 1 <= s <= 2 * Lp (length w) /\
    Z.of_nat s = (Vz w + 1 - Z.of_nat (length w) + (1 - Z.of_nat h) * Z.of_nat (Lp (length w)))%Z /\
    phiVO_hw (length w) s = ([h + ccount (length w) w], iterw (length w) w).
Proof.
  intros Hh Hc. set (P := length w).
  assert (Hcc : h + ccount P w <= 1).
  { destruct Hc as [-> | HV].
    - destruct (Nat.eq_dec P 0) as [E|E]; [rewrite E; cbn; lia|].
      pose proof (carries_le1 w ltac:(unfold P in *; lia)) as H1. fold P in H1.
      pose proof (ccount_mono P (P + 2) w ltac:(lia)). lia.
    - pose proof (no_carry_iff w HV) as H1. fold P in H1. lia. }
  split; [exact Hcc|].
  destruct (entry_exact w P (le_n _)) as (rho & Hr & HE & HZ). fold P in Hr, HE, HZ.
  pose proof (Lp_pos P) as HL.
  destruct (Nat.eq_dec (h + ccount P w) 1) as [E1|E1].
  - exists (S rho). split; [lia|]. split.
    + rewrite Nat2Z.inj_succ, HZ. assert (Z.of_nat (ccount P w) = 1 - Z.of_nat h)%Z by lia. nia.
    + unfold phiVO_hw. replace (S rho =? 0) with false by reflexivity.
      replace (S rho <=? Lp P) with true by (symmetry; apply Nat.leb_le; lia). cbn [fst snd].
      rewrite E1, HE. do 3 f_equal. lia.
  - exists (S rho + Lp P). split; [lia|]. split.
    + assert (h = 0 /\ ccount P w = 0) as [-> Ec0] by lia. rewrite Ec0 in HZ. lia.
    + unfold phiVO_hw. replace (S rho + Lp P =? 0) with false by reflexivity.
      replace (S rho + Lp P <=? Lp P) with false by (symmetry; apply Nat.leb_gt; lia). cbn [fst snd].
      replace (h + ccount P w) with 0 by lia. rewrite HE. do 3 f_equal. lia.
Qed.
Lemma after_gadget l W T Y T' c r : roundT (Tp :: T1 :: W) T = Some (Y, T', c) ->
  CBr l [3] W (tc T *> [S0]^^c *> r) -[tm]->* CHr l [] Y (tc T' *> r).
Proof.
  intro H. cbn [roundT] in H.
  destruct (sweepE [3] W) as [K W' | K |] eqn:Hs; [| |discriminate].
  - destruct (walk K W') as [Y'|] eqn:Hw; [|discriminate]. inversion H; subst.
    destruct (sweepE_turn W [3] K W' l (tc T' *> [S0]^^0 *> r) Hs) as [H1 H2].
    eapply evstep_trans; [exact H1|]. apply (walk_soundr _ _ _ _ _ Hw H2).
  - destruct (endT K T) as [[[[K' W'] T''] c']|] eqn:He; [|discriminate].
    destruct (walk K' W') as [Y'|] eqn:Hw; [|discriminate]. inversion H; subst.
    eapply evstep_trans; [apply (sweepE_end W [3] K _ _ Hs)|].
    destruct (endT_sound _ _ _ _ _ _ l r He) as [H1 H2].
    eapply evstep_trans; [exact H1|]. apply (walk_soundr _ _ _ _ _ Hw H2).
Qed.
Theorem shedT_sound l0 n Y Y' T T' c r : roundT (Tp :: T1 :: Y) T = Some (Y', T', c) ->
  cfgR l0 n (T1 :: T0 :: T1 :: Y) (tc T *> [S0]^^c *> r) -[tm]->+
  cfgR (lin3s_shed.shed_base l0 n) 2 Y' (tc T' *> r).
Proof.
  intro H. eapply progress_evstep_trans.
  - exact (lin3s_shed.shed_mid l0 n Y (tc T *> [S0]^^c *> r)).
  - exact (after_gadget _ _ _ _ _ _ _ H).
Qed.
Lemma Lp_ge5 p : 1 <= p -> 5 <= Lp p.
Proof. intro H. destruct p as [|p]; [lia|]. cbn [Lp]. pose proof (Lp_pos p). lia. Qed.
Lemma shed_out_split p : exists Y,
  enc (1 :: 0 :: dg (blk (S p) (Lp (S p) - 1)) ++ [0]) = T1 :: T0 :: T1 :: Y /\ Tp :: T1 :: Y = enc (phiO p (2 * Lp p - 1)).
Proof.
  destruct (Nat.eq_dec p 0) as [->|Hp].
  - exists [T1; T0]. split; reflexivity.
  - pose proof (Lp_ge5 p ltac:(lia)) as H5. cbn [Lp].
    replace (4 * Lp p + 1 - 1) with (4 * Lp p) by lia.
    rewrite (blkS_A p) by lia. replace (4 * Lp p - 3 * Lp p - 2) with (Lp p - 2) by lia.
    exists (T0 :: enc (dg (blk p (Lp p - 2)) ++ [0])). split; [reflexivity|].
    unfold phiO. replace (2 * Lp p - 1 =? 0) with false by (symmetry; apply Nat.eqb_neq; lia).
    replace (2 * Lp p - 1 <=? Lp p) with false by (symmetry; apply Nat.leb_gt; lia).
    replace (2 * Lp p - 1 - Lp p - 1) with (Lp p - 2) by lia. reflexivity.
Qed.

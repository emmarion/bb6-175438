From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3k_phi lin3b1_jump lin3e17_law lin3e17_any.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3d18_frame lin3e9_unit lin3e15_psi lin3s7_blk lin3r20_round lin3r20_jumpc lin3e101_hand lin3e101_land lin3e16_child.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition pz (d : Z) : ps := if d =? 0 then pD else if d =? 1 then pC else if d =? 2 then pB else pA.
Definition cd (d : Z) : Z := if d =? 0 then 1 else if d =? 1 then 0 else if d =? 2 then 2 else 1.
Definition dgt (N : Z) (j : nat) : Z := (N / 4 ^ Z.of_nat j) mod 4.
Fixpoint wz (h : nat) (N : Z) : list ps := match h with O => [] | S h' => pz (dgt N h') :: wz h' N end.
Fixpoint cds (h : nat) (N : Z) : Z := match h with O => 0 | S h' => cd (dgt N h') + cds h' N end.
Definition DigOK (P : nat) (N : Z) : Prop :=
  forall j, (j < P)%nat -> dgt N j = 3 ->
    4 * (N mod 4 ^ Z.of_nat j) + cds j N + 2 * Z.of_nat j + 7 <= 4 ^ Z.of_nat (S j).
Lemma dgt_range N j : 0 <= dgt N j < 4.
Proof. unfold dgt. apply Z.mod_pos_bound. lia. Qed.
Lemma q4pos (k : nat) : 0 < 4 ^ Z.of_nat k.
Proof. apply Z.pow_pos_nonneg; lia. Qed.
Lemma q4S (k : nat) : 4 ^ Z.of_nat (S k) = 4 * 4 ^ Z.of_nat k.
Proof. rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia. reflexivity. Qed.
Lemma mod_step N h : N mod 4 ^ Z.of_nat (S h) = dgt N h * 4 ^ Z.of_nat h + N mod 4 ^ Z.of_nat h.
Proof.
  rewrite q4S, (Z.mul_comm 4). pose proof (q4pos h). rewrite Z.rem_mul_r by lia. unfold dgt. ring.
Qed.
Lemma wz_len h N : length (wz h N) = h.
Proof. induction h as [|h IH]; cbn [wz length]; [reflexivity|]. rewrite IH. reflexivity. Qed.
Lemma wz_NF h N : NF (wz h N).
Proof.
  induction h as [|h IH]; [constructor|]. cbn [wz]. constructor; [|exact IH].
  unfold pz. repeat match goal with |- context [Z.eqb ?a ?b] => destruct (Z.eqb a b) end; reflexivity.
Qed.
Lemma edg_pz d : 0 <= d < 4 -> edg (pz d) = d.
Proof.
  intro H. unfold pz. destruct (Z.eqb_spec d 0); [subst; reflexivity|]. destruct (Z.eqb_spec d 1); [subst; reflexivity|].
  destruct (Z.eqb_spec d 2); [subst; reflexivity|]. cbn [edg]. lia.
Qed.
Lemma ccl_pz d : Z.of_N (ccl (pz d)) = cd d.
Proof. unfold pz, cd. repeat match goal with |- context [Z.eqb ?a ?b] => destruct (Z.eqb a b) end; reflexivity. Qed.
Lemma cd_range d : 0 <= cd d <= 2.
Proof. unfold cd. repeat match goal with |- context [Z.eqb ?a ?b] => destruct (Z.eqb a b) end; lia. Qed.
Lemma wz_Ew h N : Ew (wz h N) = 4 * (N mod 4 ^ Z.of_nat h).
Proof.
  induction h as [|h IH]; [cbn [wz Ew]; change (4 ^ Z.of_nat 0) with 1; rewrite Z.mod_1_r; reflexivity|].
  cbn [wz Ew]. rewrite wz_len, IH, (edg_pz _ (dgt_range N h)), mod_step, q4S. ring.
Qed.
Lemma wz_cells h N : Z.of_N (cellsW (wz h N)) = cds h N.
Proof. induction h as [|h IH]; [reflexivity|]. cbn [wz cellsW cds]. rewrite N2Z.inj_add, IH, ccl_pz. reflexivity. Qed.
Lemma cds_range h N : 0 <= cds h N <= 2 * Z.of_nat h.
Proof. induction h as [|h IH]; [cbn; lia|]. cbn [cds]. pose proof (cd_range (dgt N h)). lia. Qed.
Lemma Ew_NF w : NF w -> exists k, Ew w = 4 * k /\ 0 <= k < 4 ^ Z.of_nat (length w).
Proof.
  induction 1 as [|x v Hx _ IH]; [exists 0; cbn; lia|]. destruct IH as (k & E & Hk).
  cbn [Ew length]. rewrite E, !q4S. pose proof (q4pos (length v)).
  exists (edg x * 4 ^ Z.of_nat (length v) + k). split; [ring|].
  destruct x; cbn [nfz] in Hx; try discriminate; cbn [edg]; lia.
Qed.
Lemma NF_uniq w1 : forall w2, NF w1 -> NF w2 -> length w1 = length w2 -> Ew w1 = Ew w2 -> w1 = w2.
Proof.
  induction w1 as [|x v IH]; intros [|y w] H1 H2 L E; try discriminate; [reflexivity|].
  inversion H1 as [|? ? Hx Hv]; subst. inversion H2 as [|? ? Hy Hw]; subst. cbn [length] in L. injection L as L.
  destruct (Ew_NF v Hv) as (k1 & E1 & K1). destruct (Ew_NF w Hw) as (k2 & E2 & K2).
  cbn [Ew] in E. rewrite L, E1, E2, q4S in E. rewrite L in K1. pose proof (q4pos (length w)).
  assert (Ed : edg x = edg y) by nia.
  assert (Ek : Ew v = Ew w) by (rewrite Ed in E; lia).
  f_equal; [|exact (IH w Hv Hw L Ek)].
  destruct x, y; cbn [nfz] in Hx, Hy; try discriminate; cbn [edg] in Ed; try reflexivity; lia.
Qed.
Lemma NF_wz X T : NF X -> Ew X = T -> X = wz (length X) (T / 4).
Proof.
  intros HN E. destruct (Ew_NF X HN) as (k & Ek & Hk).
  apply NF_uniq; [exact HN|apply wz_NF|rewrite wz_len; reflexivity|].
  rewrite wz_Ew, <- E, Ek. replace (4 * k / 4) with k by (rewrite Z.mul_comm, Z.div_mul; lia).
  rewrite Z.mod_small by lia. reflexivity.
Qed.
Lemma okW_wz_S h N : okW (wz (S h) N) <->
  okW (wz h N) /\ (dgt N h = 3 -> 4 * (N mod 4 ^ Z.of_nat h) + cds h N + 2 * Z.of_nat h + 7 <= 4 ^ Z.of_nat (S h)).
Proof.
  cbn [wz okW]. pose proof (dgt_range N h) as Hd. set (d := dgt N h) in *. set (v := wz h N).
  assert (EI : (valW v + 2 <= LpN (length v))%N <->
               4 * (N mod 4 ^ Z.of_nat h) + cds h N + 2 * Z.of_nat h + 7 <= 4 ^ Z.of_nat (S h)).
  { pose proof (wz_NF h N) as HN. fold v in HN. pose proof (fex_NF v HN) as Ef.
    pose proof (idx3 v ltac:(lia)) as E3. unfold idx in E3. rewrite Ef, N.sub_0_r in E3.
    rewrite Ew_Ev in E3. unfold v in E3 at 2 3 4. rewrite wz_Ew, wz_cells, wz_len in E3.
    unfold v at 2. rewrite wz_len. pose proof (lin3e17_law.LpN_Z h) as EL. lia. }
  unfold pz. destruct (Z.eqb_spec d 0); [split; [intros [A _]; split; [exact A|lia]|intros [A _]; split; [exact A|exact I]]|].
  destruct (Z.eqb_spec d 1); [split; [intros [A _]; split; [exact A|lia]|intros [A _]; split; [exact A|exact I]]|].
  destruct (Z.eqb_spec d 2); [split; [intros [A _]; split; [exact A|lia]|intros [A _]; split; [exact A|exact I]]|].
  split.
  - intros [A B]. split; [exact A|]. intros _. apply EI. exact B.
  - intros [A B]. split; [exact A|]. apply EI. apply B. lia.
Qed.
Theorem okW_wz P N : okW (wz P N) <-> DigOK P N.
Proof.
  induction P as [|P IH]; [split; [intros _ j Hj; lia|intros _; exact I]|].
  rewrite okW_wz_S, IH. split.
  - intros [A B] j Hj Hd. destruct (Nat.eq_dec j P) as [->|Hne]; [exact (B Hd)|apply A; [lia|exact Hd]].
  - intro A. split; [intros j Hj Hd; apply A; [lia|exact Hd]|intro Hd; apply A; [lia|exact Hd]].
Qed.
Theorem can_dig P T :
  (exists X, okG X /\ NF X /\ length X = P /\ Ew X = T) <->
  (0 <= T < 4 ^ Z.of_nat (S P) /\ T mod 4 = 0 /\ DigOK P (T / 4)).
Proof.
  split.
  - intros (X & HG & HN & HL & E). destruct (Ew_NF X HN) as (k & Ek & Hk). rewrite HL in Hk. rewrite E in Ek.
    assert (Eq : T / 4 = k) by (rewrite Ek, Z.mul_comm, Z.div_mul; lia).
    split; [rewrite q4S; lia|]. split; [rewrite Ek, Z.mul_comm, Z.mod_mul; lia|].
    apply okW_wz. rewrite <- HL, <- (NF_wz X T HN E). exact (okG_NF_okW X HG HN).
  - intros (HT & HM & HD). exists (wz P (T / 4)).
    split; [apply okW_okG, okW_wz; exact HD|]. split; [apply wz_NF|]. split; [apply wz_len|].
    rewrite wz_Ew. rewrite q4S in HT. pose proof (Z.div_mod T 4 ltac:(lia)) as DM.
    rewrite Z.mod_small by lia. lia.
Qed.
Theorem DigOK_suff P N :
  (forall j r, (j < P)%nat -> 1 <= r <= Z.of_nat j + 1 -> (N + r) mod 4 ^ Z.of_nat (S j) <> 0) -> DigOK P N.
Proof.
  intros H j Hj Hd. destruct (Z.le_gt_cases (4 * (N mod 4 ^ Z.of_nat j) + cds j N + 2 * Z.of_nat j + 7) (4 ^ Z.of_nat (S j))) as [A|A]; [exact A|].
  exfalso. pose proof (cds_range j N) as HC. pose proof (q4pos j) as Hp.
  pose proof (Z.mod_pos_bound N (4 ^ Z.of_nat j) Hp) as HM. rewrite q4S in A.
  set (n := N mod 4 ^ Z.of_nat j) in *.
  apply (H j (4 ^ Z.of_nat j - n) Hj ltac:(lia)).
  pose proof (mod_step N j) as MS. rewrite Hd in MS. fold n in MS.
  pose proof (Z.div_mod N (4 ^ Z.of_nat (S j)) ltac:(pose proof (q4pos (S j)); lia)) as DM.
  replace (N + (4 ^ Z.of_nat j - n)) with ((N / 4 ^ Z.of_nat (S j) + 1) * 4 ^ Z.of_nat (S j)) by (rewrite q4S in *; lia).
  apply Z.mod_mul. pose proof (q4pos (S j)). lia.
Qed.
Lemma mod_pow_le (x : Z) (a b : nat) : (a <= b)%nat -> x mod 4 ^ Z.of_nat b = 0 -> x mod 4 ^ Z.of_nat a = 0.
Proof.
  intros H E. apply Z.mod_divide in E; [|pose proof (q4pos b); lia]. apply Z.mod_divide; [pose proof (q4pos a); lia|].
  apply Z.divide_trans with (4 ^ Z.of_nat b); [|exact E].
  exists (4 ^ Z.of_nat (b - a)). rewrite <- Z.pow_add_r by lia. f_equal. lia.
Qed.
Theorem DigOK_cut P K N :
  (forall j r, (j < P)%nat -> (j < K)%nat -> 1 <= r <= Z.of_nat j + 1 -> (N + r) mod 4 ^ Z.of_nat (S j) <> 0) ->
  (forall r, 1 <= r <= Z.of_nat P -> (N + r) mod 4 ^ Z.of_nat K <> 0) -> DigOK P N.
Proof.
  intros H1 H2. apply DigOK_suff. intros j r Hj Hr. destruct (Nat.lt_ge_cases j K) as [Hk|Hk]; [exact (H1 j r Hj Hk Hr)|].
  intro E. apply (H2 r ltac:(lia)). exact (mod_pow_le _ K (S j) ltac:(lia) E).
Qed.
Lemma Kc_hb P hb : Kc (FO P t1) (regN hb) = (if hb then 4 ^ Z.of_nat (S P) else 0) - 4 * Z.of_nat P - 10.
Proof.
  unfold Kc, offR, baseF. cbn [isOdd levF]. pose proof (lin3e17_law.LpN_Z P) as EL.
  destruct hb; cbn [regN N.eqb Pos.eqb tlen tc length]; lia.
Qed.
Lemma rnd_NF X : forall c, NF X -> snd (rndc c X) = true.
Proof.
  induction X as [|x v IH]; intros c H; [reflexivity|]. inversion H as [|? ? Hx Hv]; subst.
  specialize (IH c Hv). cbn [rndc]. destruct (rndc c v) as [[w'' c'] e]. cbn [snd] in IH. subst e.
  destruct x; cbn [nfz] in Hx; try discriminate; reflexivity.
Qed.
Definition TL (P : nat) (hb : bool) (Lam : Z) : Z := Lam - Kc (FO P t1) (regN hb) - 1 - cO P 0.
Definition LandDig (P : nat) (hb : bool) (Lam : Z) : Prop :=
  0 <= TL P hb Lam < 4 ^ Z.of_nat (S P) /\ TL P hb Lam mod 4 = 0 /\ DigOK P (TL P hb Lam / 4).
Theorem LandOK_dig P Lam hb : (1 <= P)%nat -> LandDig P hb Lam ->
  LandOK P Lam /\
  forall s', (1 <= s' <= 2 * Lp P)%nat -> UO P t1 s' = Lam -> UO P t1 (s' - 1) = Lam - 4 ->
    blkS P s' = wz P (TL P hb Lam / 4) /\ hbS P s' = hb /\ NF (blkS P s').
Proof.
  intros HP HD. pose proof (proj2 (can_dig P (TL P hb Lam)) HD) as (X & HG & HN & HL & E).
  assert (Hne : X <> []) by (intro E0; rewrite E0 in HL; cbn in HL; lia).
  assert (H1 : (1 <= idx X)%N).
  { unfold idx. rewrite (fex_NF X HN). pose proof (valW_NF_pos X HN Hne). lia. }
  destruct (LandOK_word P hb X Lam HP HG H1 HN HL (rnd_NF X true HN)) as [A B].
  { rewrite Ew_Ev, E. unfold TL. lia. }
  split; [exact A|]. intros s' Hs' U1 U2. destruct (B s' Hs' U1 U2) as (_ & EB & EH).
  split; [|split; [exact EH|rewrite EB; exact HN]].
  rewrite EB. pose proof (NF_wz X _ HN E) as EW. rewrite HL in EW. exact EW.
Qed.

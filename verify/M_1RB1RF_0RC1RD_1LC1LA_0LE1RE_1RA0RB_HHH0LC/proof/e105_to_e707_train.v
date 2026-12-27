(* 11 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory Zpow_facts.
From L3 Require Import e105_to_e107_skel e111_to_e612_bound e12_to_e17_bval e26_to_e485_digits e27_to_xv8_fall e33_to_e115_p10 e83_to_e89_tokj
 e89_to_e701_range e92_to_e509_factor e94_to_e134_era.
From L3 Require lin3e108_l1s lin3e134_pat.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.

Module lin3e105_model.
Import lin3e83_law.
Lemma pow16 k : 0 <= k -> exists s, 16 ^ k = 1 + 15 * s.
Proof.
  revert k. apply natlike_ind; [exists 0; reflexivity|]. intros k Hk [s E]. exists (16 * s + 1).
  rewrite Z.pow_succ_r by exact Hk. lia.
Qed.
Lemma pow1021 k : 0 <= k -> exists z, 1021 ^ k = 1 + 60 * z.
Proof.
  revert k. apply natlike_ind; [exists 0; reflexivity|]. intros k Hk [z E]. exists (1021 * z + 17).
  rewrite Z.pow_succ_r by exact Hk. lia.
Qed.
Lemma pow4_3 k : 0 <= k -> exists v, 4 ^ k = 1 + 3 * v.
Proof.
  revert k. apply natlike_ind; [exists 0; reflexivity|]. intros k Hk [v E]. exists (4 * v + 1).
  rewrite Z.pow_succ_r by exact Hk. lia.
Qed.
Lemma pow16_12 k : 1 <= k -> exists s, 16 ^ k = 4 + 12 * s.
Proof.
  intro H. destruct (pow16 (k - 1) ltac:(lia)) as [s E]. exists (1 + 20 * s).
  replace k with (Z.succ (k - 1)) by lia. rewrite Z.pow_succ_r by lia. lia.
Qed.
Theorem tokJ_m12 ka i j : (2 <= j)%nat -> 8 * Z.of_nat (j - 2) <= 4 * Z.of_nat i - 6 -> tokJ ka i j mod 12 = 11.
Proof.
  intros Hj He. unfold tokJ, Yq, cqK, uK. rewrite !p2_pow.
  assert (Hp : 0 <= pK ka) by (unfold pK; lia). set (p := pK ka) in *.
  set (m := Z.of_nat i - 2 - 2 * Z.of_nat (j - 2)). assert (Hm : 0 <= m) by (unfold m; lia).
  replace (4 * Z.of_nat i - 6 - 8 * Z.of_nat (j - 2)) with (2 + 4 * m) by (unfold m; lia).
  replace (4 * p + 9) with (1 + 4 * (p + 2)) by lia.
  rewrite !Z.pow_add_r, !Z.pow_mul_r by lia. change (2 ^ 4) with 16. change (2 ^ 2) with 4. change (2 ^ 1) with 2. change (2 ^ 3) with 8.
  destruct (pow16 m Hm) as [s Es], (pow16_12 (p + 2) ltac:(lia)) as [s1 Es1], (pow1021 (Z.of_nat (j - 2)) ltac:(lia)) as [z Ez],
           (pow4_3 (Z.of_nat ka) ltac:(lia)) as [v Ev].
  rewrite Es, Es1, Ez, Ev. generalize (Bq ka). intro Bb. assert (H2 : 0 <= 2 ^ p) by (apply Z.pow_nonneg; lia). revert H2. generalize (2 ^ p). intros w Hw.
  replace (1479 * (87 + 30 * (1 + 3 * v)) * (1 + 60 * z) * (4 * (1 + 15 * s)))
    with (692172 + 60 * (8874 * v + 692172 * z + 173043 * s + 532440 * v * z + 133110 * v * s + 10382580 * z * s + 7986600 * v * z * s)) by ring.
  generalize (8874 * v + 692172 * z + 173043 * s + 532440 * v * z + 133110 * v * s + 10382580 * z * s + 7986600 * v * z * s). intro y.
  replace ((692172 + 60 * y) * Bb) with (12 * ((57681 + 5 * y) * Bb)) by ring. generalize ((57681 + 5 * y) * Bb). intro yb.
  lia.
Qed.
End lin3e105_model.

Module lin3e134_end.
Import lin3e35_kap lin3e9_unit lin3e83_law lin3e35_wok lin3e92_crossz Znumtheory Zpow_facts lin3e17_law lin3e37_lean lin3e92_inv lin3e108_l1s
 lin3e108_l1b lin3e134_tok lin3e134_era lin3e134_pat.
Local Open Scope Z_scope.
Definition oeq (o o' : option nat) : bool :=
  match o, o' with None, None => true | Some a, Some b => Nat.eqb a b | _, _ => false end.
Lemma oeq_ok o o' : oeq o o' = true -> o = o'.
Proof. destruct o, o'; cbn; intro H; try discriminate; [apply Nat.eqb_eq in H; subst|]; reflexivity. Qed.
Fixpoint chkS (c PKz x : Z) (n : nat) (ms : list (nat * option nat)) : bool :=
  match ms with
  | [] => true
  | (m, o) :: tl =>
      let x' := x - 8 in
      (1 <=? m)%nat && (m <? n)%nat && cB c (x' + 8 * Z.of_nat m) m && negb (cB c (x' + 8 * Z.of_nat (m + 1)) (m + 1)) &&
      oeq o (vS c PKz (x' + 8 * Z.of_nat (m + 1)) (m + 1)) &&
      ((S m <? n)%nat || match o with None => true | Some K => Z.of_nat K + 2 <=? PKz end) &&
      chkS c PKz x' (m + 1) tl
  end.
Section H.
Variable ka : nat.
Hypothesis Hk : (3 <= ka)%nat.
Notation A := (2 ^ pK ka).
Notation Y := (Yq ka).
Notation p := (pK ka).
Lemma head_ok i n Gx m tl : (1 <= m < n)%nat -> expOK i (n + 1) ->
  5 * Y (i + 2) (m + 2) < A -> A <= 5 * Y (i + 2) (m + 3) ->
  ((S m < n)%nat \/ vdT ka (i + 2) (m + 3) = None \/
   exists K, vdT ka (i + 2) (m + 3) = Some K /\ Z.of_nat K + 2 <= 2 * p + 2 /\ (L6K ka <= Gx)%N) ->
  trlOK ka (i + 2) (m + 1) (L6K ka) tl -> trlOK ka i n Gx ((m, vdT ka (i + 2) (m + 3)) :: tl).
Proof.
  intros B1 He B2 B3 HR Htl.
  pose proof He as He'. unfold expOK in He'.
  assert (X2 : 0 <= expZ (i + 2) (m + 2)) by (unfold expZ; lia).
  assert (X3 : 0 <= expZ (i + 2) (m + 3)) by (unfold expZ; lia).
  pose proof (proj2 (cross_Y ka Hk (i + 2) (m + 2) ltac:(lia) X2) B2) as Hcap.
  unfold vdT, fullB in *. destruct (Z.leb_spec (4 * A) (15 * Y (i + 2) (m + 3))) as [F|NF].
  - cbn [trlOK]. split; [lia|]. split; [exact Hcap|]. split; [|exact Htl].
    apply (full_Y ka Hk (i + 2) (m + 3) ltac:(lia) X3). exact F.
  - destruct (lean_Y ka Hk (i + 2) (m + 3) ltac:(lia) X3 B3 NF) as (W1 & W2 & K1 & K2).
    set (K := Klean ka (i + 2) (m + 3)) in *. cbn [trlOK].
    pose proof (p_big ka Hk) as Hp. pose proof (pK_big ka ltac:(lia)) as Hpk.
    assert (HK1 : (1 <= K)%nat) by lia.
    pose proof (UKg_lo K HK1) as HU.
    split; [lia|]. split; [lia|]. split; [unfold hK; destruct (Nat.odd ka); lia|]. split; [unfold PK, pK in *; lia|].
    split; [exact Hcap|]. split; [exact W1|]. split; [unfold RloN; clear - W2 HU; lia|]. split; [|exact Htl].
    assert (H40 : 0 <= 4 ^ Z.of_nat (S K)) by (apply Z.pow_nonneg; lia).
    assert (Hd0 : 0 <= (tokJ ka (i + 2) (m + 3) - 14) / 3) by (apply Z.div_pos; lia).
    destruct (Nat.ltb_spec (S m) n) as [Hlt|Hge].
    + destruct (lean_tok ka Hk i n m Gx ltac:(lia) Hlt He) as [E1 E2]. rewrite E1.
      assert (X4 : 0 <= expZ (i + 2) (m + 4)) by (unfold expZ; (clear - B1 HK1 He' Hlt Hp K; lia)).
      pose proof (Yq_j1 ka Hk (i + 2) (m + 3) ltac:(clear - B1;lia) ltac:(unfold expZ in *; (clear - B1 HK1 Hlt Hp K X4;lia))) as EJ. replace (S (m + 3)) with (m + 4)%nat in EJ by (clear;lia).
      assert (F4 : tokJ ka (i + 2) (m + 4) <= 14) by (apply (full_Y ka Hk (i + 2) (m + 4) ltac:(clear - B1;lia) X4); (clear - B1 B3 EJ HK1 Hlt Hp K;lia)).
      assert (0 <= (14 - tokJ ka (i + 2) (m + 4)) / 3) by (apply Z.div_pos; (clear - F4;lia)).
      rewrite Z2N.id by lia. lia.
    + destruct HR as [HR|[HR|(K' & HR & HK2 & HG)]]; [lia|discriminate|].
      injection HR as HR. rewrite <- HR in HK2. clear HR K'.
      assert (En : S m = n) by (clear - B1 Hge; lia). rewrite En, lean_last by exact Hk.
      pose proof (lin3e17_law.LpN_Z K) as EL. pose proof (lin3e17_law.LpN_Z (PK ka)) as ELP.
      rewrite lin3e0_fastphi.LpF_eq in HG.
      assert (EPK : Z.of_nat (S (PK ka)) = Z.of_nat (S K) + (2 * p + 2 - Z.of_nat K)) by (unfold PK, pK; lia).
      rewrite EPK, Z.pow_add_r in ELP by (first [clear - HK1 HK2 K; lia | clear - HK1 K; lia | clear - HK2 K; lia | lia]).
      assert (M : 16 <= 4 ^ (2 * p + 2 - Z.of_nat K)) by (change 16 with (4 ^ 2); apply Z.pow_le_mono_r; lia).
      set (w := 4 ^ Z.of_nat (S K)) in *. set (W := 4 ^ (2 * p + 2 - Z.of_nat K)) in *.
      assert (Hw : 1 <= w) by (unfold w; pose proof (Z.pow_pos_nonneg 4 (Z.of_nat (S K)) ltac:(clear;lia) ltac:(clear - HK1 K;lia)); (clear - H K;lia)).
      assert (MW : 16 * w <= w * W) by (clear - B1 EL ELP En HG HK1 HK2 Hd0 Hp Hpk Hw K K1 K2 M W W1 W2 w; nia).
      pose proof (Z.mul_div_le (tokJ ka (i + 2) (m + 3) - 14) 3 ltac:(lia)) as Dv.
      set (qq := (tokJ ka (i + 2) (m + 3) - 14) / 3) in *. lia.
Qed.
Theorem chkS_ok : forall ms i n Gx, chkS (cqK ka) (2 * p + 2) (p + 6 - 4 * Z.of_nat i) n ms = true ->
  expOK i (n + 1) -> (L6K ka <= Gx)%N -> trlOK ka i n Gx ms.
Proof.
  induction ms as [|[m o] ms IH]; intros i n Gx H He HG; [exact I|].
  cbn [chkS] in H. cbv zeta in H.
  apply andb_prop in H as [H H7]. apply andb_prop in H as [H H6]. apply andb_prop in H as [H H5]. apply andb_prop in H as [H H4].
  apply andb_prop in H as [H H3]. apply andb_prop in H as [H1 H2].
  apply Nat.leb_le in H1. apply Nat.ltb_lt in H2. apply oeq_ok in H5. apply negb_true_iff in H4.
  pose proof He as He'. unfold expOK in He'.
  assert (X2 : 0 <= expZ (i + 2) (m + 2)) by (unfold expZ; lia).
  assert (X3 : 0 <= expZ (i + 2) (m + 3)) by (unfold expZ; lia).
  assert (Ex : p + 6 - 4 * Z.of_nat i - 8 = p + 6 - 4 * Z.of_nat (i + 2)) by lia. rewrite Ex in *.
  assert (B2 : 5 * Y (i + 2) (m + 2) < A).
  { pose proof (crossB_s ka Hk (i + 2) (m + 2) X2) as E. unfold crossB in E.
    replace (xiZ ka (i + 2) (m + 2)) with (p + 6 - 4 * Z.of_nat (i + 2) + 8 * Z.of_nat m) in E by (unfold xiZ; lia).
    replace (m + 2 - 2)%nat with m in E by lia. rewrite H3 in E. apply Z.ltb_lt in E. exact E. }
  assert (B3 : A <= 5 * Y (i + 2) (m + 3)).
  { pose proof (crossB_s ka Hk (i + 2) (m + 3) X3) as E. unfold crossB in E.
    replace (xiZ ka (i + 2) (m + 3)) with (p + 6 - 4 * Z.of_nat (i + 2) + 8 * Z.of_nat (m + 1)) in E by (unfold xiZ; lia).
    replace (m + 3 - 2)%nat with (m + 1)%nat in E by lia. rewrite H4 in E. apply Z.ltb_ge in E. exact E. }
  assert (EV : o = vdT ka (i + 2) (m + 3)).
  { rewrite (vdT_s ka Hk (i + 2) (m + 3) X3). rewrite H5. f_equal; [unfold xiZ; lia|lia]. }
  rewrite EV. apply head_ok; [lia|exact He|exact B2|exact B3| |].
  - apply orb_prop in H6 as [H6|H6]; [left; apply Nat.ltb_lt in H6; exact H6|right].
    rewrite <- EV. destruct o as [K|]; [right|left; reflexivity]. exists K. split; [reflexivity|]. split; [apply Z.leb_le in H6; exact H6|exact HG].
  - apply (IH (i + 2)%nat (m + 1)%nat (L6K ka)); [exact H7|unfold expOK; lia|lia].
Qed.
End H.
End lin3e134_end.

Module lin3e134_fast.
Import lin3e83_law Znumtheory Zpow_facts lin3e134_tok lin3e134_pat lin3e134_end.
Local Open Scope Z_scope.
Definition vSW (c PKz x W' : Z) : option nat :=
  if p2 (x + 2) <=? 22185 * c * W' then None
  else Some (Z.to_nat (PKz - (x - Elean (p2 (x + 2) - 22185 * c * W') + 1) / 2)).
Definition entB (c PKz x' : Z) (m : nat) (o : option nat) (W : Z) : bool :=
  (7395 * c * W <? p2 (x' + 8 * Z.of_nat m)) && negb (7395 * c * (1021 * W) <? p2 (x' + 8 * Z.of_nat (m + 1))) &&
  oeq o (vSW c PKz (x' + 8 * Z.of_nat (m + 1)) (1021 * W)).
Definition roomb (PKz : Z) (n m : nat) (o : option nat) : bool :=
  (S m <? n)%nat || match o with None => true | Some K => Z.of_nat K + 2 <=? PKz end.
Fixpoint chkW (c PKz x : Z) (n : nat) (l : list (nat * option nat * Z)) : bool :=
  match l with
  | [] => true
  | (m, o, W) :: tl =>
      (1 <=? m)%nat && (m <? n)%nat && entB c PKz (x - 8) m o W && roomb PKz n m o &&
      match tl with
      | [] => W =? 1021 ^ Z.of_nat m
      | (m2, _, W2) :: _ => (m2 <=? m)%nat && (W =? W2 * 1021 ^ Z.of_nat (m - m2))
      end && chkW c PKz (x - 8) (m + 1) tl
  end.
Lemma entB_eq c PKz x' m o W : W = 1021 ^ Z.of_nat m ->
  entB c PKz x' m o W = cB c (x' + 8 * Z.of_nat m) m && negb (cB c (x' + 8 * Z.of_nat (m + 1)) (m + 1)) &&
                        oeq o (vS c PKz (x' + 8 * Z.of_nat (m + 1)) (m + 1)).
Proof.
  intro EW. assert (EW' : 1021 * W = 1021 ^ Z.of_nat (m + 1)).
  { rewrite EW. replace (Z.of_nat (m + 1)) with (Z.of_nat m + 1) by lia. rewrite Z.pow_add_r by lia. ring. }
  unfold entB, vSW, cB, vS, fB, dep. rewrite !p2_pow, EW'. rewrite EW. reflexivity.
Qed.
Theorem chkW_ok c PKz : forall l x n, chkW c PKz x n l = true ->
  chkS c PKz x n (map fst l) = true /\ match l with (m, _, W) :: _ => W = 1021 ^ Z.of_nat m | [] => True end.
Proof.
  induction l as [|[[m o] W] tl IH]; intros x n H; [split; [reflexivity|exact I]|].
  cbn [chkW] in H.
  apply andb_prop in H as [H H6]. apply andb_prop in H as [H H5]. apply andb_prop in H as [H H4]. apply andb_prop in H as [H H3].
  apply andb_prop in H as [H1 H2].
  destruct (IH _ _ H6) as [IH1 IH2].
  assert (EW : W = 1021 ^ Z.of_nat m).
  { destruct tl as [|[[m2 o2] W2] tl']; [apply Z.eqb_eq in H5; exact H5|].
    apply andb_prop in H5 as [H5a H5b]. apply Nat.leb_le in H5a. apply Z.eqb_eq in H5b. rewrite H5b, IH2, <- Z.pow_add_r by lia.
    f_equal. lia. }
  split; [|exact EW].
  rewrite (entB_eq c PKz (x - 8) m o W EW) in H3.
  apply andb_prop in H3 as [H3 H3c]. apply andb_prop in H3 as [H3a H3b].
  cbn [map fst chkS]. cbv zeta. rewrite H1, H2, H3a, H3b, H3c. cbn [andb]. unfold roomb in H4. rewrite H4. cbn [andb]. exact IH1.
Qed.
Fixpoint upF (c x' : Z) (fuel a : nat) (W : Z) : nat * Z :=
  match fuel with
  | O => (a, W)
  | S f => if 7395 * c * (1021 * W) <? p2 (x' + 8 * Z.of_nat (S a)) then upF c x' f (S a) (1021 * W) else (a, W)
  end.
Fixpoint genR (c PKz x' : Z) (k a : nat) (W : Z) (acc : list (nat * option nat * Z)) : list (nat * option nat * Z) :=
  match k with
  | O => acc
  | S k' => let mW := upF c x' 8 a W in
            genR c PKz (x' + 8) k' (fst mW) (snd mW)
                 ((fst mW, vSW c PKz (x' + 8 * Z.of_nat (fst mW + 1)) (1021 * snd mW), snd mW) :: acc)
  end.
Definition endW (ka : nat) (ylast : Z) (k : nat) : list (nat * option nat * Z) :=
  genR (cqK ka) (2 * pK ka + 2) (2 * Z.of_nat ka + ylast) k 0 1 [].
End lin3e134_fast.

Module lin3e134_inst.
Import lin3e83_law Znumtheory Zpow_facts lin3e37_lean lin3e92_inv lin3e108_l1s lin3e134_tok lin3e134_end lin3e134_fast.
Local Open Scope Z_scope.
Lemma chkS_mono c PKz x n n' ms : (n <= n')%nat -> chkS c PKz x n ms = true -> chkS c PKz x n' ms = true.
Proof.
  intros Hn H. destruct ms as [|[m o] tl]; [reflexivity|]. cbn [chkS] in *. cbv zeta in *.
  apply andb_prop in H as [H H7]. apply andb_prop in H as [H H6]. apply andb_prop in H as [H H5]. apply andb_prop in H as [H H4].
  apply andb_prop in H as [H H3]. apply andb_prop in H as [H1 H2].
  rewrite H1, H3, H4, H5, H7. apply Nat.ltb_lt in H2.
  assert (E2 : (m <? n')%nat = true) by (apply Nat.ltb_lt; lia). rewrite E2. cbn [andb].
  apply orb_prop in H6 as [H6|H6].
  - apply Nat.ltb_lt in H6. assert (E6 : (S m <? n')%nat = true) by (apply Nat.ltb_lt; lia). rewrite E6. reflexivity.
  - rewrite H6, orb_true_r. reflexivity.
Qed.
Lemma trl_of_chkW ka : (3 <= ka)%nat -> forall l X i n n' Gx,
  chkW (cqK ka) (2 * pK ka + 2) X n l = true -> X = pK ka + 6 - 4 * Z.of_nat i -> (n <= n')%nat ->
  expOK i (n' + 1) -> (L6K ka <= Gx)%N -> trlOK ka i n' Gx (map fst l).
Proof.
  intros Hk l X i n n' Gx Hc EX Hn He HG. subst X.
  apply (chkS_ok ka Hk); [|exact He|exact HG].
  apply (chkS_mono _ _ _ n n' _ Hn). exact (proj1 (chkW_ok _ _ _ _ _ Hc)).
Qed.
Lemma l5_chkW : chkW (cqK 5) (2 * pK 5 + 2) (2 * Z.of_nat 5 + 23 + 8 * Z.of_nat 108) 433 (endW 5 23 108) = true.
Proof. (lazymatch goal with |- @eq ?A _ ?b => vm_cast_no_check (@eq_refl A b) end). Qed.
Lemma l5_x : 2 * Z.of_nat 5 + 23 + 8 * Z.of_nat 108 = pK 5 + 6 - 4 * Z.of_nat 1739.
Proof. (lazymatch goal with |- @eq ?A _ ?b => vm_cast_no_check (@eq_refl A b) end). Qed.
Theorem l5_trl n Gx : (433 <= n)%nat -> expOK 1739 (n + 1) -> (L6K 5 <= Gx)%N -> trlOK 5 1739 n Gx (map fst (endW 5 23 108)).
Proof. intros Hn He HG. exact (trl_of_chkW 5 ltac:(lia) (endW 5 23 108) _ 1739%nat 433%nat n Gx l5_chkW l5_x Hn He HG). Qed.
Theorem gap_m4a ka i j : (2 <= j)%nat -> 0 <= expZ i j -> (tokJ ka i j - 2) mod 4 = 1.
Proof.
  intros Hj He. pose proof (lin3e105_model.tokJ_m12 ka i j Hj ltac:(unfold expZ in He; lia)) as H.
  pose proof (Z.div_mod (tokJ ka i j) 12 ltac:(lia)) as D. rewrite H in D.
  replace (tokJ ka i j - 2) with (1 + (3 * (tokJ ka i j / 12) + 2) * 4) by lia. rewrite Z.mod_add by lia. reflexivity.
Qed.
Lemma shift_m4 X d : (X - 4 * d - 12) mod 4 = X mod 4.
Proof. replace (X - 4 * d - 12) with (X + (- d - 3) * 4) by ring. apply Z.mod_add. lia. Qed.
Theorem gap_m4b ka i j : (2 <= j)%nat -> 0 <= expZ i j -> ((14 - tokJ ka i j) / 3) mod 4 = 1.
Proof.
  intros Hj He. pose proof (lin3e105_model.tokJ_m12 ka i j Hj ltac:(unfold expZ in He; lia)) as H.
  pose proof (Z.div_mod (tokJ ka i j) 12 ltac:(lia)) as D. rewrite H in D.
  replace (14 - tokJ ka i j) with ((1 + (- (tokJ ka i j / 12)) * 4) * 3) by lia. rewrite Z.div_mul by lia.
  rewrite Z.mod_add by lia. reflexivity.
Qed.
End lin3e134_inst.

Module lin3e478_ratio.
Import lin3e83_law lin3e134_fast.
Definition price c a := 7395*c*1021^Z.of_nat a.
Definition limit x a := 2^(x+8*Z.of_nat a).
Definition bracket c x a :=
 0<=x /\ price c a<limit x a /\ 256*limit x a<=1021*price c a.
Lemma lift_price c a i : price c (a+i)=1021^Z.of_nat i*price c a.
Proof.
 unfold price. rewrite Nat2Z.inj_add,Z.pow_add_r by lia. ring.
Qed.
Lemma lift_limit x a i : 0<=x ->
 limit x (a+i)=256^Z.of_nat i*limit x a.
Proof.
 intro H. unfold limit. rewrite Nat2Z.inj_add.
 replace (x+8*(Z.of_nat a+Z.of_nat i)) with (x+8*Z.of_nat a+8*Z.of_nat i) by ring.
 rewrite Z.pow_add_r,Z.pow_mul_r by lia. rewrite Z.mul_comm. reflexivity.
Qed.
Lemma tick_limit x a : 0<=x -> limit (x+8) a=256*limit x a.
Proof.
 intro H. unfold limit.
 replace (x+8+8*Z.of_nat a) with (8+(x+8*Z.of_nat a)) by ring.
 rewrite Z.pow_add_r by lia. reflexivity.
Qed.
Definition stride c x a :=
 if 1021^5*price c a <? 256^6*limit x a then 5%nat else 4%nat.
Theorem next_bracket c x a :
 bracket c x a -> bracket c (x+8) (a+stride c x a).
Proof.
 intros (X & A & B).
 assert (L:0<limit x a) by (unfold limit;apply Z.pow_pos_nonneg;lia).
 unfold bracket. rewrite tick_limit,lift_limit,lift_price by lia.
 unfold stride. destruct (1021^5*price c a <? 256^6*limit x a) eqn:E.
 - apply Z.ltb_lt in E.
   change (1021^Z.of_nat 5) with (1021^5). change (256^Z.of_nat 5) with (256^5). lia.
 - apply Z.ltb_ge in E.
   change (1021^Z.of_nat 4) with (1021^4). change (256^Z.of_nat 4) with (256^4). lia.
Qed.
Lemma prior_price c x a : 0<=x ->
 price c (S a)<limit x (S a) -> price c a<limit x a.
Proof.
 intro X. replace (S a) with (a+1)%nat by lia.
 rewrite lift_limit,lift_price by lia.
 change (1021^Z.of_nat 1) with 1021. change (256^Z.of_nat 1) with 256.
 assert (L:0<limit x a) by (unfold limit;apply Z.pow_pos_nonneg;lia). lia.
Qed.
Lemma below_price c x a j : 0<=x -> (a<=j)%nat ->
 price c j<limit x j -> price c a<limit x a.
Proof.
 intros X H. induction H;intro B;[exact B|exact (IHle (prior_price _ _ _ X B))].
Qed.
Lemma up_test c x a : 0<=x ->
 (7395*c*(1021*1021^Z.of_nat a) <? p2 (x+8*Z.of_nat (S a))) =
 (price c (S a) <? limit x (S a)).
Proof.
 intro H. rewrite p2_pow. unfold limit,price. rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia.
 reflexivity.
Qed.
Theorem choose c x j : bracket c x j ->
 forall f a, (a<=j<a+f)%nat ->
 upF c x f a (1021^Z.of_nat a)=(j,1021^Z.of_nat j).
Proof.
 intros (X & H & B) f. induction f as [|f IH];intros a A;[lia|].
 cbn [upF]. rewrite up_test by lia.
 destruct (Nat.eq_dec a j) as [->|D].
 - assert (E:(price c (S j) <? limit x (S j))=false) by (apply Z.ltb_ge;replace (S j) with (j+1)%nat by lia;
     rewrite lift_price,lift_limit by lia;
     change (1021^Z.of_nat 1) with 1021;change (256^Z.of_nat 1) with 256;lia).
   rewrite E. reflexivity.
 - assert (E:(price c (S a) <? limit x (S a))=true) by
    (apply Z.ltb_lt;exact (below_price c x (S a) j X ltac:(lia) H)).
   rewrite E. rewrite <-Z.pow_succ_r,<-Nat2Z.inj_succ by lia. apply IH. lia.
Qed.
End lin3e478_ratio.

Module lin3e478_gen.
Import lin3e83_law lin3e134_fast lin3e478_ratio.
Definition tag c p x a :=
 vSW c p (x+8*Z.of_nat (a+1)) (1021*1021^Z.of_nat a).
Lemma bracket_ent c p x a : bracket c x a ->
 entB c p x a (tag c p x a) (1021^Z.of_nat a)=true.
Proof.
 intros (X & A & B). unfold entB,tag.
 apply andb_true_iff. split.
 - apply andb_true_iff. split.
   + rewrite p2_pow. apply Z.ltb_lt. exact A.
   + apply negb_true_iff. apply Z.ltb_ge. rewrite p2_pow.
     change (limit x (a+1)<=7395*c*(1021*1021^Z.of_nat a)).
     rewrite lift_limit by lia. change (256^Z.of_nat 1) with 256.
     unfold price in B. lia.
 - destruct (vSW _ _ _ _);[apply Nat.eqb_refl|reflexivity].
Qed.
Definition entry c p x a := (a,tag c p x a,1021^Z.of_nat a).
Definition known c p x a l :=
 (1<=a)%nat /\ bracket c x a /\
 (exists tl,l=entry c p x a::tl) /\
 forall n, (a+2<=n)%nat -> chkW c p (x+8) n l=true.
Lemma add_entry c p x a l :
 known c p x a l ->
 let j:=(a+stride c x a)%nat in
 known c p (x+8) j (entry c p (x+8) j::l).
Proof.
 intros (A & B & (tl & ->) & H) j.
 pose proof (next_bracket _ _ _ B) as J. fold j in J.
 assert (Q:(a+4<=j<=a+5)%nat) by
   (unfold j,stride;destruct (_ <? _);lia).
 split;[lia|]. split;[exact J|]. split;[eexists;reflexivity|].
 intros n N. change (chkW c p (x+8+8) n (entry c p (x+8) j::entry c p x a::tl)=true).
 specialize (H (j+1)%nat ltac:(lia)).
 unfold entry in *. cbn [chkW] in H |- *.
 replace (x+8+8-8) with (x+8) by lia.
 rewrite H,bracket_ent by exact J. unfold roomb.
 repeat rewrite andb_true_iff. repeat split;try (apply Nat.leb_le;lia);try (apply Nat.ltb_lt;lia).
 - apply orb_true_iff. left. apply Nat.ltb_lt. lia.
 - apply Z.eqb_eq. rewrite <-Z.pow_add_r by lia. f_equal. lia.
Qed.
Fixpoint final_count c x a k :=
 match k with
 | O => a
 | S t => final_count c (x+8) (a+stride c x a)%nat t
 end.
Theorem generate c p k : forall x a l, known c p x a l ->
 let out:=genR c p (x+8) k a (1021^Z.of_nat a) l in
 known c p (x+8*Z.of_nat k) (final_count c x a k) out.
Proof.
 induction k as [|k IH];intros x a l H out.
 - replace (x+8*Z.of_nat 0) with x by lia. exact H.
 - pose proof (add_entry _ _ _ _ _ H) as B.
   pose proof (next_bracket _ _ _ (proj1 (proj2 H))) as J.
   set (j:=(a+stride c x a)%nat) in *.
   assert (Q:(a<=j<a+8)%nat) by (unfold j,stride;destruct (_ <? _);lia).
   unfold out. cbn [genR final_count]. rewrite (choose _ _ _ J _ _ Q).
   replace (x+8*Z.of_nat (S k)) with (x+8+8*Z.of_nat k) by lia.
   exact (IH _ _ _ B).
Qed.
End lin3e478_gen.

Module lin3e707_guard.
Import lin3e105_skel lin3e111_marg lin3e123_tg lin3e93_sweep.
Definition cushion k : Z := if isV k then 2048 else 256.
Definition safeFold X k h q b s :=
 fits s (k,h,q,b) /\ exists m, Mg s m /\ zl s + cushion k*X <= 8*m.
Lemma safe_start X q b s :
 fitsT s ((K1,0%nat,q,b),1000000000) -> p4 q=256*X -> 0<=X ->
 safeFold X K1 0 q b s.
Proof.
 intros (F & m & H & D) E P. split;[exact F|]. exists m. split;[exact H|].
 rewrite (zl_fits _ _ F) in D |- *. unfold UU in D. change (2^32) with 4294967296 in D.
 change (1000000000*(2*p4 q)<=4294967296*m) in D.
 change (2*p4 q+256*X<=8*m). lia.
Qed.
Lemma safe_bound X k h q b s :
 64<=X -> (64<=q)%nat -> safeFold X k h q b s ->
 exists m,Mg s m /\ BQ q<=m /\ zl s + cushion k*X <= 8*m.
Proof.
 intros A Q (F & m & M & B). exists m. split;[exact M|]. split;[|exact B].
 rewrite (zl_fits _ _ F) in B.
 pose proof (zlK_ge (k,h,q,b)) as R. cbn [qK] in R.
 pose proof (BQ_UU q Q) as V. unfold UU in V. change (2^32) with 4294967296 in V.
 pose proof (BQ_nn q). unfold cushion in B. destruct (isV k);lia.
Qed.
Theorem safe_marker X k h q b s g :
 64<=X -> (64<=q)%nat -> k<>KV -> safeFold X k h q b s ->
 mkGc k b q<=Z.of_N g -> Z.of_N g<=64*X ->
 exists d,vmk s g=Some d /\ safeFold X k h (S q) (rN g) d.
Proof.
 intros A Q K F L U.
 destruct (safe_bound _ _ _ _ _ _ A Q F) as (m & M & B & C).
 destruct F as (F & _). destruct s as [[[j Hd] p] I].
 pose proof F as (-> & _ & -> & R).
 destruct (vmk_mgR k Hd q I g m ltac:(lia) M B
    (Z.le_trans _ _ _ (mkGc_ok k b _ q R) L)) as (d & E & H & D).
 exists d. split;[exact E|]. split.
 - eapply vmk_sk;[exact E|exact F|]. destruct k;[reflexivity|reflexivity|contradiction].
 - eexists. split;[exact H|].
   unfold mkR,mkM,cushion in *. destruct k;[| |contradiction];cbn [isV] in *;lia.
Qed.
End lin3e707_guard.

Module lin3xs6_rel.
(* The reserve without a constant bound. The tape laws carry a reserve r in `margin r X k h q b s` (zl s <= r (m - keep k X)); r grows by one or two per
   row, so a fixed bound on r would bound the level. Here the reserve is the fraction nu r / dn r: r itself up to K = 2^29, and K + 1 - 2^-(r-K) above.
   It never passes 2^30, whatever r is (marginF_cap), so every law that only uses a margin holds for every r; and one change of row (r -> r+1) costs
   Z.to_nat (r-K) more cells of room (liftF_any), nothing at all while r <= K. *)
(* the margin with a plain reserve, r <= 2^30: used only through marginF_low and marginF_cap *)
Import lin3e105_skel lin3e111_marg lin3e123_tg lin3e93_sweep lin3e35_kap lin3e707_guard.
Definition keep k X := if isV k then 256*X else 32*X.
Definition margin r X k h q b s :=
 fits s (k,h,q,b) /\ exists m, Mg s m /\ zl s<=r*(m-keep k X).
Theorem margin_start X k h q b s :
 safeFold X k h q b s -> margin 8 X k h q b s.
Proof.
 intros (F & m & H & A). split;[exact F|]. exists m. split;[exact H|].
 unfold cushion,keep in *. destruct (isV k);lia.
Qed.
Lemma bounds r X k h q b s :
 1<=r -> 64<=X -> BQ q<=X -> margin r X k h q b s ->
 exists m,Mg s m /\ BQ q<=m /\ zl s<=r*(m-keep k X).
Proof.
 intros R A Q (F & m & M & B). exists m. split;[exact M|]. split;[|exact B].
 rewrite (zl_fits _ _ F) in B.
 pose proof (zlK_ge (k,h,q,b)) as D. cbn [qK] in D. assert (0<p4 q) by (rewrite p4_eq;apply Z.pow_pos_nonneg;lia).
 assert (0<=m-keep k X) by nia. unfold keep in *. destruct (isV k);lia.
Qed.
Lemma lift_reserve r X Y k h q b s :
 1<=r -> 0<=X -> 0<=Y ->
 r*(r+1)*(256*Y)<=2*p4 q ->
 margin r X k h q b s -> margin (r+1) Y k h q b s.
Proof.
 intros R A B D (F & m & M & H). split;[exact F|]. exists m. split;[exact M|].
 pose proof (zlK_ge (k,h,q,b)) as L. cbn [qK] in L. rewrite <-(zl_fits _ _ F) in L.
 assert (U:0<=keep k X) by (unfold keep;destruct (isV k);lia).
 assert (V:keep k Y<=256*Y) by (unfold keep;destruct (isV k);lia).
 assert (m-keep k X>=(r+1)*(256*Y)) by nia.
 assert ((r+1)*(m-keep k Y)>=r*(m-keep k X)) by nia. lia.
Qed.
Definition rOK r := 1<=r<=1073741824.
Definition dn (r:Z) : Z := 2^(Z.max 0 (r-536870912)).
Definition nu (r:Z) : Z := if r<=?536870912 then r else 536870913*dn r-1.
Definition marginF r X k h q b s := fits s (k,h,q,b) /\ exists m,Mg s m /\ dn r*zl s<=nu r*(m-keep k X).
Lemma dn_low r : r<=536870912 -> dn r=1.
Proof. intro H. unfold dn. rewrite Z.max_l by lia. reflexivity. Qed.
Lemma nu_low r : r<=536870912 -> nu r=r.
Proof. intro H. unfold nu. rewrite (proj2 (Z.leb_le _ _) H). reflexivity. Qed.
Lemma dn_pos r : 1<=dn r.
Proof. unfold dn. apply (Z.pow_le_mono_r 2 0);lia. Qed.
Lemma dn_next r : 536870912<=r -> dn (r+1)=2*dn r.
Proof. intro H. unfold dn. rewrite !Z.max_r by lia. replace (r+1-536870912) with (Z.succ (r-536870912)) by lia. apply Z.pow_succ_r. lia. Qed.
Lemma nu_high r : 536870912<=r -> nu r=536870913*dn r-1.
Proof. intro H. unfold nu. destruct (Z.leb_spec r 536870912) as [L|L];[|reflexivity]. replace r with 536870912 by lia. reflexivity. Qed.
Lemma nu_next r : 536870912<=r -> nu (r+1)=2*nu r+1.
Proof. intro H. rewrite !nu_high,dn_next by lia. lia. Qed.
Lemma nu_range r : 1<=r -> dn r<=nu r<=1073741824*dn r.
Proof.
 intro R. destruct (Z.le_gt_cases r 536870912) as [H|H];[rewrite nu_low,dn_low by exact H;lia|]. rewrite nu_high by lia. pose proof (dn_pos r). lia.
Qed.
Lemma marginF_low r X k h q b s : r<=536870912 -> marginF r X k h q b s <-> margin r X k h q b s.
Proof.
 intro H. unfold marginF,margin. rewrite dn_low,nu_low by exact H. split;intros (F & m & M & B);(split;[exact F|]);exists m;(split;[exact M|lia]).
Qed.
(* at a fixed reserve below K *)

Lemma keep_nn k X : 0<=X -> 0<=keep k X.
Proof. intro H. unfold keep. destruct (isV k);lia. Qed.
Lemma zl_pos s K : fits s K -> 2*p4 (qK K)<=zl s /\ 0<p4 (qK K).
Proof. intro F. rewrite (zl_fits _ _ F). split;[exact (zlK_ge K)|]. rewrite p4_eq. apply Z.pow_pos_nonneg;lia. Qed.
Lemma cut_pos r z M : 1<=r -> 0<z -> dn r*z<=nu r*M -> 0<M.
Proof.
 intros R Z0 B. pose proof (dn_pos r) as D. pose proof (nu_range r R) as N. destruct (Z.le_gt_cases M 0) as [L|L];[exfalso|exact L].
 assert (A1:0<dn r*z) by (apply Z.mul_pos_pos;lia). assert (A2:nu r*M<=0) by (apply Z.mul_nonneg_nonpos;lia). lia.
Qed.
Lemma cut_cap r z M : 1<=r -> 0<z -> dn r*z<=nu r*M -> z<=1073741824*M.
Proof.
 intros R Z0 B. pose proof (cut_pos r z M R Z0 B) as P. pose proof (dn_pos r) as D. pose proof (nu_range r R) as N.
 apply (Z.mul_le_mono_pos_l _ _ (dn r));[lia|]. refine (Z.le_trans _ _ _ B _). replace (dn r*(1073741824*M)) with (1073741824*dn r*M) by ring. apply Z.mul_le_mono_nonneg_r;lia.
Qed.
(* whatever the reserve, the margin is one with the old constant *)
Theorem marginF_cap r X k h q b s : 1<=r -> marginF r X k h q b s -> margin 1073741824 X k h q b s.
Proof.
 intros R (F & m & M & B). split;[exact F|]. exists m. split;[exact M|]. destruct (zl_pos _ _ F) as (Z1 & Z2). assert (Z3:0<zl s) by lia. exact (cut_cap r _ _ R Z3 B).
Qed.
(* one step at the same reserve: the form every law `margin r .. s -> exists d, .. /\ margin r .. d` ends with *)
Lemma lin a b r z z' M M' : 1<=r -> 0<a -> 0<=b -> a*z'=b*z -> b*M<=a*M' -> dn r*z<=nu r*M -> dn r*z'<=nu r*M'.
Proof.
 intros R A B E L H. pose proof (nu_range r R) as N. pose proof (dn_pos r) as D. apply (Z.mul_le_mono_pos_l _ _ a A).
 replace (a*(dn r*z')) with (b*(dn r*z)) by (replace (a*(dn r*z')) with (dn r*(a*z')) by ring;rewrite E;ring).
 refine (Z.le_trans _ (b*(nu r*M)) _ _ _);[apply Z.mul_le_mono_nonneg_l;lia|].
 replace (b*(nu r*M)) with (nu r*(b*M)) by ring. replace (a*(nu r*M')) with (nu r*(a*M')) by ring. apply Z.mul_le_mono_nonneg_l;lia.
Qed.
Lemma nu_mono r r' : 1<=r<=r' -> nu r*dn r'<=nu r'*dn r.
Proof.
 intros (R & L). destruct (Z.le_gt_cases r' 536870912) as [H|H];[rewrite !nu_low,!dn_low by lia;lia|].
 pose proof (dn_pos r') as D'. pose proof (dn_pos r) as D. rewrite (nu_high r') by lia. destruct (Z.le_gt_cases r 536870912) as [G|G].
 - rewrite nu_low,(dn_low r) by lia. nia.
 - rewrite (nu_high r) by lia. assert (dn r<=dn r') by (unfold dn;apply Z.pow_le_mono_r;lia). lia.
Qed.
Lemma marginF_mono r r' X k h q b s : 1<=r<=r' -> marginF r X k h q b s -> marginF r' X k h q b s.
Proof.
 intros R (F & m & M & B). split;[exact F|]. exists m. split;[exact M|]. destruct (zl_pos _ _ F) as (Z1 & Z2). assert (Z3:0<zl s) by lia. pose proof (cut_pos r _ _ (proj1 R) Z3 B) as P.
 pose proof (dn_pos r) as D. pose proof (dn_pos r') as D'. apply (Z.mul_le_mono_pos_l _ _ (dn r));[lia|].
 replace (dn r*(dn r'*zl s)) with (dn r'*(dn r*zl s)) by ring. refine (Z.le_trans _ (dn r'*(nu r*(m-keep k X))) _ _ _);[apply Z.mul_le_mono_nonneg_l;lia|].
 replace (dn r'*(nu r*(m-keep k X))) with (nu r*dn r'*(m-keep k X)) by ring. replace (dn r*(nu r'*(m-keep k X))) with (nu r'*dn r*(m-keep k X)) by ring.
 apply Z.mul_le_mono_nonneg_r;[lia|exact (nu_mono r r' R)].
Qed.
(* the change of row, any reserve *)
Lemma lift_old r a w : 1<=r<=536870912 -> (a+34<=w)%nat -> r*(r+1)*(256*p4 a)<=2*p4 w.
Proof.
 intros R H. replace w with (a+(34+(w-(a+34))))%nat by lia. rewrite !p4_eq,!Nat2Z.inj_add,!Z.pow_add_r by lia. change (4^Z.of_nat 34) with 295147905179352825856.
 assert (A:0<4^Z.of_nat a) by (apply Z.pow_pos_nonneg;lia). assert (B:1<=4^Z.of_nat (w-(a+34))) by (apply (Z.pow_le_mono_r 4 0);lia).
 set (A0:=4^Z.of_nat a) in *. set (B0:=4^Z.of_nat (w-(a+34))) in *. clearbody A0 B0.
 assert (C:r*(r+1)<=536870912*536870913) by (apply Z.mul_le_mono_nonneg;lia).
 assert (D:r*(r+1)*(256*A0)<=536870912*536870913*(256*A0)) by (apply Z.mul_le_mono_nonneg_r;lia).
 assert (E:A0*1<=A0*B0) by (apply Z.mul_le_mono_nonneg_l;lia). lia.
Qed.
Theorem liftF_any r X a k h q b s : 1<=r -> 0<=X -> (a+35+Z.to_nat (r-536870912)<=q)%nat -> marginF r X k h q b s -> marginF (r+1) (p4 a) k h q b s.
Proof.
 intros R X0 L H. destruct (Z.le_gt_cases (r+1) 536870912) as [G|G].
 - apply marginF_low;[exact G|]. apply marginF_low in H;[|lia].
   apply (lift_reserve r X (p4 a) k h q b s R X0);[rewrite p4_eq;apply Z.pow_nonneg;lia|exact (lift_old r a q ltac:(lia) ltac:(lia))|exact H].
 - destruct H as (F & m & M & B). split;[exact F|]. exists m. split;[exact M|]. destruct (zl_pos _ _ F) as (Z1 & Z2). cbn [qK] in Z1,Z2. assert (Z3:0<zl s) by lia.
   assert (R1:536870912<=r) by lia. pose proof (cut_cap r _ _ R Z3 B) as Cp. pose proof (keep_nn k X X0) as K0.
   rewrite nu_next,dn_next by exact R1. rewrite nu_high in * by exact R1. set (j:=Z.to_nat (r-536870912)) in *.
   assert (ED:dn r=2^Z.of_nat j) by (unfold dn,j;f_equal;lia). pose proof (dn_pos r) as D1.
   assert (DJ:dn r<=p4 j) by (rewrite ED,p4_eq;apply Z.pow_le_mono_l;lia).
   assert (Q:1180591620717411303424*(p4 a*p4 j)<=p4 q).
   { rewrite !p4_eq. change 1180591620717411303424 with (4^35). rewrite <-!Z.pow_add_r by lia. apply Z.pow_le_mono_r;lia. }
   assert (A0:0<p4 a) by (rewrite p4_eq;apply Z.pow_pos_nonneg;lia).
   assert (Q2:p4 a*dn r<=p4 a*p4 j) by (apply Z.mul_le_mono_nonneg_l;lia).
   assert (KU:keep k (p4 a)<=256*p4 a) by (unfold keep;destruct (isV k);lia).
   set (D:=dn r) in *. set (Y:=p4 a) in *. set (T:=p4 q) in *. set (z:=zl s) in *. set (u:=keep k X) in *. set (v:=keep k Y) in *.
   assert (M0:T<=536870912*(m-u)) by lia. clearbody D Y T z u v.
   assert (S1:(2*(536870913*D-1)+1)*(256*Y)<=m) by nia.
   assert (S2:(2*(536870913*D-1)+1)*v<=(2*(536870913*D-1)+1)*(256*Y)) by (apply Z.mul_le_mono_nonneg_l;lia).
   assert (S3:0<=(2*(536870913*D-1))*u) by (apply Z.mul_nonneg_nonneg;lia). lia.
Qed.
Theorem liftF_reserve r X Y k h q b s : 1<=r<536870912 -> 0<=X -> 0<=Y -> r*(r+1)*(256*Y)<=2*p4 q -> marginF r X k h q b s -> marginF (r+1) Y k h q b s.
Proof. intros R X0 Y0 L H. apply marginF_low;[lia|]. apply marginF_low in H;[|lia]. exact (lift_reserve r X Y k h q b s ltac:(lia) X0 Y0 L H). Qed.
Lemma boundsF r X k h q b s : 1<=r -> 64<=X -> (64<=q)%nat -> marginF r X k h q b s -> exists m,Mg s m /\ BQ q<=m /\ dn r*zl s<=nu r*(m-keep k X).
Proof.
 intros R A Q (F & m & M & B). exists m. split;[exact M|]. split;[|exact B]. destruct (zl_pos _ _ F) as (Z1 & Z2). cbn [qK] in Z1,Z2. assert (Z3:0<zl s) by lia.
 pose proof (cut_cap r _ _ R Z3 B) as Cp. pose proof (keep_nn k X ltac:(lia)) as K0. pose proof (BQ_UU q Q) as V. unfold UU in V. change (2^32) with 4294967296 in V. pose proof (BQ_nn q). lia.
Qed.
Lemma boundsX r X k h q b s : 1<=r -> 64<=X -> BQ q<=X -> marginF r X k h q b s -> exists m,Mg s m /\ BQ q<=m /\ dn r*zl s<=nu r*(m-keep k X).
Proof.
 intros R A Q (F & m & M & B). exists m. split;[exact M|]. split;[|exact B]. destruct (zl_pos _ _ F) as (Z1 & Z2). assert (Z3:0<zl s) by lia.
 pose proof (cut_pos r _ _ R Z3 B) as Cp. unfold keep in Cp. destruct (isV k);lia.
Qed.
(* closing tactic of a step at the same reserve: the length law T and the old margin D give the new one *)
Ltac resx a b :=
 match goal with D:dn ?r*?z<=nu ?r*?M |- dn ?r*?z'<=nu ?r*?M' => refine (lin a b r z z' M M' _ _ _ _ _ D);[lia|lia|lia|lia|first [lia|Z.to_euclidean_division_equations;lia]] end.
Ltac resc := first [resx 1 1|resx 1 2|resx 1 4|resx 1 8|resx 2 1|resx 1 16|resx 1 32|resx 1 64|resx 1 128].
Lemma marker_marginF r X z t m g : 1<=r -> 64<=X -> g<=64*X -> 2*t=8*z -> dn r*z<=nu r*(m-32*X) -> dn r*t<=nu r*(4*m-g-28-32*X).
Proof. intros R A G E B. refine (lin 2 8 r z t _ _ R _ _ E _ B);lia. Qed.
Lemma end_marginF r X z t m g c u : 1<=r -> 64<=X -> g<=64*X -> u<=256*X -> 32<=c -> 2*t=2*c*z -> dn r*z<=nu r*(m-32*X) -> dn r*t<=nu r*(c*m-g-256-u).
Proof. intros R A G U C E B. refine (lin 1 c r z t _ _ R _ _ _ _ B);nia. Qed.
(* the premise of one change of row: Y = 4^a with a + 35 + (r - K) cells of room, or (small reserves) a product inequality *)
Definition liftR (r Y:Z) (w:nat) : Prop := (exists a,Y=p4 a /\ (a+35+Z.to_nat (r-536870912)<=w)%nat) \/ (r<536870912 /\ 0<=Y /\ r*(r+1)*(256*Y)<=2*p4 w).
Theorem liftF_R r X Y k h q b s : 1<=r -> 0<=X -> 0<=Y -> liftR r Y q -> marginF r X k h q b s -> marginF (r+1) Y k h q b s.
Proof.
 intros R X0 Y0 [(a & -> & L)|(S & _ & L)] F;[exact (liftF_any r X a k h q b s R X0 L F)|exact (liftF_reserve r X Y k h q b s ltac:(lia) X0 Y0 L F)].
Qed.
Lemma liftR_ok r a w : 1<=r -> (a+34+Z.to_nat (r-536870911)<=w)%nat -> liftR r (p4 a) w.
Proof.
 intros R L. destruct (Z.lt_ge_cases r 536870912) as [S|S];[right|left;exists a;split;[reflexivity|lia]].
 split;[exact S|]. split;[rewrite p4_eq;apply Z.pow_nonneg;lia|apply lift_old;lia].
Qed.
End lin3xs6_rel.

Module lin3e707_token.
Import lin3e105_skel lin3e111_int lin3e0_fastphi lin3e35_kap lin3e35_hcr lin3e35_cst lin3e37_lean lin3e83_law lin3e92_crossz lin3e92_inv lin3e134_tok
 lin3e134_inst lin3e93_sweep.
Definition broad k g := p4 (P0K k) <= Z.of_N g <= 64*p4 (PK k).
Definition mark k i j := Z.to_N (tokJ k i j-2).
Lemma large_scale k : (3<=k)%nat ->
 (211<=P0K k)%nat /\ 64<=p4 (P0K k) <= p4 (PK k).
Proof.
 intro K. pose proof (p_big k K) as A. unfold pK in A.
 split;[lia|]. rewrite !p4_eq. change 64 with (4^3).
 split; apply Z.pow_le_mono_r;unfold PK;lia.
Qed.
Lemma last_gap k : (3<=k)%nat ->
 broad k (L6K k) /\ rN (L6K k)=2%nat.
Proof.
 intro K. split;[|apply six_res]. unfold broad. rewrite N2Z.inj_mul,LpF_eq.
 change (Z.of_N 6) with 6. pose proof (large_scale k K) as (_ & A & B).
 pose proof (pow4_L (PK k)) as E. rewrite <-p4_eq,p4S' in E. lia.
Qed.
Theorem mark_price k i j : (3<=k)%nat -> (2<=j)%nat -> expOK i j ->
 capK k<=tokJ k i j ->
 broad k (mark k i j) /\ rN (mark k i j)=1%nat.
Proof.
 intros K J E T.
 pose proof (tok_ub k K i j J E) as U.
 rewrite <- (KRv_eq k K),KR_K in U by exact K.
 rewrite capK_L in T by exact K.
 pose proof (pow4_L (PK k)) as D. rewrite <-p4_eq,p4S' in D.
 pose proof (large_scale k K) as (_ & A & B).
 unfold mark,broad. split.
 - rewrite Z2N.id by lia. lia.
 - pose proof (gap_m4a k i j J E). unfold rN.
   apply Nat2Z.inj. rewrite N_nat_Z,N2Z.inj_mod,Z2N.id by lia. exact H.
Qed.
End lin3e707_token.

Module lin3e707_cost.
Import lin3e111_marg lin3e123_tg lin3e93_sweep.
Lemma half_square p :
 let x:=(p/2)%nat in
 p4 x*p4 x<=p4 p.
Proof.
 intro x. pose proof (Nat.div_mod p 2 ltac:(lia)). rewrite !p4_eq,<-Z.pow_add_r by lia.
 apply Z.pow_le_mono_r;unfold x;lia.
Qed.
Theorem small_cost p q :
 (128<=p)%nat -> (q<=(4*p+16)^2)%nat -> BQ q<=p4 p.
Proof.
 intros P Q. pose proof (Nat.div_mod p 2 ltac:(lia)). pose proof (Nat.mod_upper_bound p 2 ltac:(lia)). set (x:=(p/2)%nat).
 pose proof (pow4_grow x ltac:(unfold x;lia)) as A.
 change (2^43) with 8796093022208 in A.
 pose proof (half_square p) as D. fold x in D.
 pose proof (BQ_poly q) as F.
 assert (L:Z.of_nat q+2<=100*(Z.of_nat x+2)^2).
 { assert (T:(4*p+16+1<=10*(x+2))%nat) by (unfold x;lia).
   rewrite Nat.pow_2_r in Q. apply Nat2Z.inj_le in Q. rewrite Nat2Z.inj_mul in Q.
   assert (S1:(Z.of_nat (4*p+16)+1)^2<=(10*(Z.of_nat x+2))^2)
    by (apply Z.pow_le_mono_l;lia).
   clear A D F. set (z:=Z.of_nat (4*p+16)) in *. nia. }
 assert (B:(Z.of_nat q+2)^4<=(100*(Z.of_nat x+2)^2)^4)
   by (apply Z.pow_le_mono_l;lia).
 assert (C:0<=(Z.of_nat x+2)^4) by (apply Z.pow_nonneg;lia).
 assert (Sq:(8796093022208*(Z.of_nat x+2)^4)*(8796093022208*(Z.of_nat x+2)^4)<=
   2*p4 x*(2*p4 x)) by (apply Z.mul_le_mono_nonneg;lia).
 replace ((100*(Z.of_nat x+2)^2)^4) with
   (100000000*((Z.of_nat x+2)^4*(Z.of_nat x+2)^4)) in B by ring.
 replace (2*p4 x*(2*p4 x)) with (4*(p4 x*p4 x)) in Sq by ring.
 rewrite Z.mul_shuffle0 in Sq. lia.
Qed.
End lin3e707_cost.

Module lin3e707_train.
Import lin3e105_skel lin3e111_int lin3e123_tg lin3e0_fastphi lin3e35_kap lin3e35_hcr lin3e707_guard lin3e707_cost lin3e17_val lin3e707_token
 lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition ceiling k := (4*P0K k+16)^2.
Definition snug k := safeFold (p4 (PK k)).
Lemma broad_read k j h q b s g :
 3<=k -> 64<=q<=ceiling k -> j<>KV -> snug k j h q b s ->
 broad k g -> exists d,vmk s g=Some d /\ snug k j h (S q) (rN g) d.
Proof.
 intros K (Q & U) J F (L & H).
 destruct (large_scale k K) as (A & B & C).
 apply safe_marker with (b:=b);try assumption;try lia.
 pose proof (small_cost (P0K k) q ltac:(lia) U).
 unfold mkGc. destruct j,b as [|[|[|[|[|b]]]]];lia.
Qed.
Theorem broad_train k j h gs g :
 3<=k -> j<>KV -> Forall (broad k) gs -> broad k g ->
 forall q b s,64<=q -> q+length gs+1<=ceiling k ->
 snug k j h q b s ->
 exists d,vtrain s (gs++[g])=Some d /\ snug k j h (q+length gs+1) (rN g) d.
Proof.
 intros K J L G. induction L as [|x xs X L IH];intros q b s Q U F;cbn [length] in *.
 - destruct (broad_read k j h q b s _ K ltac:(lia) J F G) as (d & E & D).
   exists d. cbn [app vtrain]. rewrite E. replace (q+0+1) with (S q) by lia. auto.
 - destruct (broad_read k j h q b s _ K ltac:(lia) J F X) as (d & E & D).
   cbn [app vtrain]. rewrite E.
   replace (q+S (length xs)+1) with (S q+length xs+1) by lia.
   exact (IH (S q) _ _ ltac:(lia) ltac:(lia) D).
Qed.
Lemma six_bound p P : p<=P ->
 (4<=Z.of_N (6*LpF p)<=64*p4 P)%Z.
Proof.
 intro H. rewrite N2Z.inj_mul,LpF_eq. change (Z.of_N 6) with 6%Z.
 pose proof (pow4_L p) as E. rewrite <-p4_eq,p4S' in E.
 assert (M:(1<=p4 p<=p4 P)%Z).
 { rewrite !p4_eq. split;[change 1%Z with (4^0)%Z|];apply Z.pow_le_mono_r;lia. }
 lia.
Qed.
End lin3e707_train.

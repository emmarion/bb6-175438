From L3 Require lin3e0_fastphi.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e35_kap.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e9_unit lin3e83_law lin3e35_wok lin3e92_crossz.
From Coq Require Import Znumtheory Zpow_facts.
From L3 Require Import lin3e17_law lin3e37_lean lin3e92_inv lin3e108_l1s lin3e108_l1b lin3e134_tok lin3e134_era lin3e134_pat.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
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
      assert (X4 : 0 <= expZ (i + 2) (m + 4)) by (unfold expZ; lia).
      pose proof (Yq_j1 ka Hk (i + 2) (m + 3) ltac:(lia) ltac:(unfold expZ in *; lia)) as EJ. replace (S (m + 3)) with (m + 4)%nat in EJ by lia.
      assert (F4 : tokJ ka (i + 2) (m + 4) <= 14) by (apply (full_Y ka Hk (i + 2) (m + 4) ltac:(lia) X4); lia).
      assert (0 <= (14 - tokJ ka (i + 2) (m + 4)) / 3) by (apply Z.div_pos; lia).
      rewrite Z2N.id by lia. lia.
    + destruct HR as [HR|[HR|(K' & HR & HK2 & HG)]]; [lia|discriminate|].
      injection HR as HR. rewrite <- HR in HK2. clear HR K'.
      assert (En : S m = n) by lia. rewrite En, lean_last by exact Hk.
      pose proof (lin3e17_law.LpN_Z K) as EL. pose proof (lin3e17_law.LpN_Z (PK ka)) as ELP.
      rewrite lin3e0_fastphi.LpF_eq in HG.
      assert (EPK : Z.of_nat (S (PK ka)) = Z.of_nat (S K) + (2 * p + 2 - Z.of_nat K)) by (unfold PK, pK; lia).
      rewrite EPK, Z.pow_add_r in ELP by lia.
      assert (M : 16 <= 4 ^ (2 * p + 2 - Z.of_nat K)) by (change 16 with (4 ^ 2); apply Z.pow_le_mono_r; lia).
      set (w := 4 ^ Z.of_nat (S K)) in *. set (W := 4 ^ (2 * p + 2 - Z.of_nat K)) in *.
      assert (Hw : 1 <= w) by (unfold w; pose proof (Z.pow_pos_nonneg 4 (Z.of_nat (S K)) ltac:(lia) ltac:(lia)); lia).
      assert (MW : 16 * w <= w * W) by nia.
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
